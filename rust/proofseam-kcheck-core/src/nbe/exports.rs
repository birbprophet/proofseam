mod record;

use alloc::vec::Vec;
use core::ops::Range;

use self::record::{Origin, Sheet, length, read, write};
use super::table::{hash1, index, pair, split, try_vec};
use super::term::{Base, FORGOTTEN, Measured, Meta, Node, SCRATCH, Term, TermId};

const START: usize = 1 << 10;
const NOWHERE: u32 = u32::MAX;

#[cold]
#[inline(never)]
fn reserve_one<T>(buf: &mut Vec<T>) -> Option<()> {
    buf.try_reserve(1).ok()
}

#[inline]
fn try_push<T>(buf: &mut Vec<T>, value: T) -> Option<()> {
    if buf.len() == buf.capacity() {
        reserve_one(buf)?;
    }
    buf.push(value);
    Some(())
}

#[cold]
#[inline(never)]
fn reserve_more(buf: &mut Vec<u8>, extra: usize) -> Option<()> {
    buf.try_reserve(extra).ok()
}

#[inline]
fn try_extend_slice(buf: &mut Vec<u8>, slice: &[u8]) -> Option<()> {
    if buf.capacity().wrapping_sub(buf.len()) < slice.len() {
        reserve_more(buf, slice.len())?;
    }
    buf.extend_from_slice(slice);
    Some(())
}

#[derive(Clone, Copy, Debug)]
struct Span {
    live: u64,
    at: usize,
    half: u32,
    term: u32,
}

#[derive(Clone, Copy, Debug)]
struct Window {
    ids: (u32, u32),
    first: u32,
}

#[derive(Clone, Copy, Debug)]
struct Waiting {
    id: u32,
    node: Node,
    params: u32,
    window: Window,
}

#[derive(Clone, Copy, Debug)]
pub struct Lane {
    from: u32,
    shift: u32,
}

impl Lane {
    #[inline]
    pub fn near(self, id: u32) -> Option<TermId> {
        (id >= self.from).then(|| TermId(id.wrapping_add(self.shift)))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Place {
    Live(TermId),
    Cold(u32),
}

#[derive(Clone, Debug, Default)]
struct Forward {
    slots: Vec<u64>,
    len: usize,
}

impl Forward {
    #[inline]
    fn get(&self, id: u32) -> Option<TermId> {
        let mask = self.slots.len().checked_sub(1)?;
        let mut at = index(hash1(u64::from(id))) & mask;
        loop {
            let (stored, term) = split(*self.slots.get(at)?);
            if term == 0 {
                return None;
            }
            if stored == id {
                return Some(TermId(term.wrapping_sub(1)));
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    fn set(&mut self, id: u32, term: TermId) -> Option<()> {
        let room = self.slots.len().wrapping_shr(2).wrapping_mul(3);
        if self.len >= room {
            let size = self.slots.len().saturating_mul(2).max(START);
            let old = core::mem::replace(&mut self.slots, try_vec(size, 0)?);
            self.len = 0;
            for (id, term) in old.into_iter().map(split) {
                if term != 0 {
                    self.put(id, term);
                }
            }
        }
        self.put(id, term.0.wrapping_add(1));
        Some(())
    }

    fn put(&mut self, id: u32, term: u32) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(u64::from(id))) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            let (stored, known) = split(*slot);
            if known == 0 || stored == id {
                self.len = self.len.wrapping_add(usize::from(known == 0));
                *slot = pair(id, term);
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Exports {
    settled: u32,
    first: u32,
    count: u32,
    opened: u32,
    gap: Range<u32>,
    mapped: Option<Vec<TermId>>,
    spans: Vec<Span>,
    windows: Vec<Window>,
    bytes: Vec<u8>,
    forward: Forward,
    waiting: Vec<Waiting>,
}

#[derive(Debug)]
pub struct Marks {
    first: usize,
    bits: Vec<u64>,
}

impl Marks {
    #[inline]
    pub fn keep(&mut self, term: TermId) {
        if let Some(at) = index(term.0).checked_sub(self.first)
            && let Some(word) = self.bits.get_mut(at.wrapping_shr(6))
        {
            *word |= 1_u64.wrapping_shl(u32::try_from(at & 63).unwrap_or(0));
        }
    }

    fn close(&mut self, terms: &[Term]) {
        for at in (0..self.bits.len()).rev() {
            let first = at.wrapping_shl(6);
            let mut left = u64::MAX;
            while let Some(found) = self.bits.get(at).map(|word| word & left)
                && found != 0
            {
                let bit = 63_u32.wrapping_sub(found.leading_zeros());
                left = 1_u64.wrapping_shl(bit).wrapping_sub(1);
                let own = self.first.wrapping_add(first).wrapping_add(index(bit));
                if let Some(term) = terms.get(own) {
                    let _ = term.node.map(|child| {
                        self.keep(child);
                        child
                    });
                }
            }
        }
    }
}

#[derive(Debug)]
pub struct Moves {
    first: usize,
    places: Vec<u32>,
}

impl Moves {
    #[inline]
    fn child(&self, term: TermId) -> TermId {
        let at = index(term.0).wrapping_sub(self.first);
        TermId(self.places.get(at).copied().unwrap_or(term.0))
    }

    #[inline]
    fn put(&mut self, at: u32, term: u32) {
        if let Some(place) = self.places.get_mut(index(at)) {
            *place = term;
        }
    }

    pub fn of(&self, term: TermId) -> Option<TermId> {
        let own = index(term.0).wrapping_sub(self.first) < self.places.len();
        let known = own || index(term.0) < self.first;
        Some(self.child(term)).filter(|at| known && at.is_base())
    }
}

impl Exports {
    #[must_use]
    pub fn new(terms: u32) -> Self {
        Self {
            count: terms,
            ..Self::default()
        }
    }

    #[must_use]
    pub const fn len(&self) -> u32 {
        self.settled.saturating_add(self.count)
    }

    #[must_use]
    #[inline]
    pub const fn lane(&self) -> Lane {
        let from = if self.mapped.is_some() {
            NOWHERE
        } else {
            self.settled
        };
        let shift = self.first.wrapping_sub(self.settled);
        Lane { from, shift }
    }

    #[inline]
    pub fn push(&mut self, term: TermId) -> Option<()> {
        if let Some(mapped) = &mut self.mapped {
            try_push(mapped, term)?;
        }
        self.count = self.count.wrapping_add(1);
        Some(())
    }

    pub fn alias(&mut self, term: TermId) -> Option<()> {
        self.map()?;
        self.push(term)
    }

    fn map(&mut self) -> Option<()> {
        if self.mapped.is_some() {
            return Some(());
        }
        let count = index(self.count);
        let mut mapped = Vec::new();
        mapped.try_reserve_exact(count).ok()?;
        for own in self.first..self.first.saturating_add(self.count) {
            mapped.push(TermId(own));
        }
        self.mapped = Some(mapped);
        Some(())
    }

    #[inline]
    fn place(&self, id: u32) -> Option<Place> {
        if id >= self.settled {
            return self.recent(id.wrapping_sub(self.settled));
        }
        let span = self.spans.get(index(id.wrapping_shr(6)))?;
        let own = 1_u64.wrapping_shl(id);
        if span.live & own == 0 {
            return Some(Place::Cold(id));
        }
        let live = (span.live & own.wrapping_sub(1)).count_ones();
        Some(Place::Live(TermId(span.term.wrapping_add(live))))
    }

    fn recent(&self, own: u32) -> Option<Place> {
        if own >= self.count {
            return None;
        }
        Some(Place::Live(match &self.mapped {
            None => TermId(self.first.wrapping_add(own)),
            Some(mapped) => *mapped.get(index(own))?,
        }))
    }

    #[must_use]
    pub fn get(&self, id: u32) -> Option<TermId> {
        match self.place(id)? {
            Place::Live(term) => Some(term),
            Place::Cold(id) => self.forward.get(id),
        }
    }

    #[inline]
    pub fn thaw(&mut self, base: &mut Base, meta: &mut Meta<'_>, id: u32) -> Option<TermId> {
        match self.place(id)? {
            Place::Live(term) => Some(term),
            Place::Cold(id) => self.revive(base, meta, id),
        }
    }

    fn read(&self, id: u32) -> Option<Waiting> {
        let span = self.spans.get(index(id.wrapping_shr(6)))?;
        let mut dead = !span.live & 1_u64.wrapping_shl(id).wrapping_sub(1);
        let mut at = span.at;
        if id & 32 != 0 {
            at = at.checked_add(index(span.half))?;
            dead = dead.wrapping_shr(32);
        }
        for _ in 0..dead.count_ones() {
            at = at.checked_add(length(*self.bytes.get(at)?))?;
        }
        let after = self.windows.partition_point(|window| window.ids.1 <= id);
        let &window = self.windows.get(after)?;
        let own = id.checked_sub(window.ids.0)?.checked_add(window.first)?;
        let first = window.first;
        let (node, params) = read(&self.bytes, at, Origin { own, first })?;
        Some(Waiting {
            id,
            node,
            params,
            window,
        })
    }

    #[inline(never)]
    fn revive(&mut self, base: &mut Base, meta: &mut Meta<'_>, id: u32) -> Option<TermId> {
        if let Some(known) = self.forward.get(id) {
            return Some(known);
        }
        let mut waiting = core::mem::take(&mut self.waiting);
        waiting.clear();
        try_push(&mut waiting, self.read(id)?)?;
        let mut found = None;
        while let Some(&next) = waiting.last() {
            let (window, mut missing) = (next.window, None);
            let node = next.node.map(|child| {
                let Some(at) = child.0.checked_sub(window.first) else {
                    return child;
                };
                let id = window.ids.0.wrapping_add(at);
                self.get(id).unwrap_or_else(|| {
                    missing = Some(id);
                    child
                })
            });
            if let Some(id) = missing {
                try_push(&mut waiting, self.read(id)?)?;
                continue;
            }
            waiting.pop();
            let made = match node {
                Node::Sort(_) | Node::Const { .. } => Meta::leaf(node, next.params),
                _ => meta.shape(node, |id| base.measured(id.0)).ok()?,
            };
            let at = self.keep(base, &made.referred())?;
            self.forward.set(next.id, at)?;
            found = Some(at);
        }
        self.waiting = waiting;
        found
    }

    fn keep(&mut self, base: &mut Base, made: &Measured) -> Option<TermId> {
        if let Some(at) = self.gap.next() {
            base.fill(at, made)?;
            return Some(TermId(at));
        }
        self.map()?;
        let len = base.len();
        if len >= index(FORGOTTEN.0) {
            return None;
        }
        let at = u32::try_from(len).ok()?;
        base.push(made)?;
        Some(TermId(at))
    }

    #[inline]
    pub fn gather(&self, base: &Base, ahead: &[[u32; 2]]) {
        let mut seen = 0;
        for &id in ahead.as_flattened() {
            if let Some(Place::Live(term)) = self.place(id & !SCRATCH) {
                seen |= base.peek(term.0);
            }
        }
        core::hint::black_box(seen);
    }

    #[must_use]
    pub const fn linear(&self) -> bool {
        self.mapped.is_none()
    }

    #[must_use]
    pub const fn crowded(&self) -> bool {
        let whole = self.gap.end.wrapping_sub(self.opened);
        let left = self.gap.end.wrapping_sub(self.gap.start);
        left < whole.wrapping_shr(2)
    }

    #[must_use]
    pub fn marks(&self) -> Option<Marks> {
        let words = index(self.count.wrapping_shr(6));
        if !self.linear() || words == 0 {
            return None;
        }
        Some(Marks {
            first: index(self.first),
            bits: try_vec(words.wrapping_add(1), 0)?,
        })
    }

    pub fn reclaim(&mut self, base: &mut Base, mut marks: Marks) -> Option<Moves> {
        let (first, count) = (self.first, self.count);
        let whole = count & !63;
        let mut rest = Vec::new();
        rest.try_reserve_exact(index(count.wrapping_sub(whole)))
            .ok()?;
        for own in whole..count {
            let term = first.checked_add(own)?;
            marks.keep(TermId(term));
            rest.push(base.measured(term)?);
        }
        marks.close(base.all());
        let mut moves = Moves {
            first: index(first),
            places: try_vec(index(count), NOWHERE)?,
        };
        let far = base.detach(index(self.opened))?;
        let mut sheet = Sheet::new();
        let (mut next, mut own, mut known) = (self.gap.start, first, true);
        for &live in marks.bits.iter().take(index(whole.wrapping_shr(6))) {
            let (at, term) = (self.bytes.len(), next);
            let mut half = 0;
            sheet.clear();
            for bit in 0..64 {
                if bit == 32 {
                    half = sheet.len();
                }
                let &found = base.get(own)?;
                if live.wrapping_shr(bit) & 1 == 0 {
                    let from = Origin { own, first };
                    write(&mut sheet, &found, from);
                } else {
                    let node = found.node.map(|child| {
                        let child = moves.child(child);
                        known &= child.0 != NOWHERE;
                        child
                    });
                    moves.put(own.wrapping_sub(first), next);
                    base.set(next, found.with(node))?;
                    if found.uses_far() {
                        let near = far.binary_search_by_key(&own, |&(at, _)| at).ok()?;
                        base.mark(index(next), far.get(near)?.1)?;
                    }
                    next = next.wrapping_add(1);
                }
                own = own.wrapping_add(1);
            }
            try_extend_slice(&mut self.bytes, sheet.written()?)?;
            try_push(
                &mut self.spans,
                Span {
                    live,
                    at,
                    half: u32::try_from(half).ok()?,
                    term,
                },
            )?;
        }
        let room = FORGOTTEN.0.checked_sub(next)?.wrapping_shr(1);
        let wide = self.gap.end.wrapping_sub(self.opened);
        let end = next.checked_add(count.wrapping_shr(3).max(wide).min(room))?;
        base.reopen(index(next), index(end))?;
        for (own, made) in (whole..).zip(rest) {
            moves.put(own, u32::try_from(base.len()).ok()?);
            base.push(&made.over(|child| {
                let child = moves.child(child);
                known &= child.0 != NOWHERE;
                child
            }))?;
        }
        let until = self.settled.checked_add(whole)?;
        try_push(
            &mut self.windows,
            Window {
                ids: (self.settled, until),
                first,
            },
        )?;
        (self.settled, self.first, self.count) = (until, end, count.wrapping_sub(whole));
        (self.opened, self.gap) = (next, next..end);
        known.then_some(moves)
    }
}

#[cfg(test)]
mod exports_test;
