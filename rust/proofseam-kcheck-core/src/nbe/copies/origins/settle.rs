use alloc::vec::Vec;
use core::ops::Range;

use super::super::super::table::{pair, try_vec};
use super::super::super::term::{ASIDE, Base, FRESH, Node, PENDING, SETTLED, Term, TermId, USED};
use super::super::PROJECTIONS;
use super::renaming::{Bits, Renaming, place_of};
use super::slots::{KEY_SHIFT, holds, known_of};
use super::{Origins, reserve};

const FULL: usize = 1 << 11;
const ROOM: usize = FULL + (1 << 8);
const RANKED: usize = ROOM + 2;
const MOST_PROBES: u32 = 256;
const MOST_TRIES: u32 = 32;
const MOST_SPINE: usize = 64;
const MOST_GREETED: u32 = 4;
const OPEN: u64 = 1;
const LAMBDA: u64 = 2;
const PI: u64 = 3;
const PROJECTED: u32 = 1 << 31;
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
const FINISHER: u64 = 0xd6e8_feb8_6659_fd93;

#[derive(Clone, Copy, Debug, Default)]
struct Item {
    key: u64,
    at: u32,
    id: u32,
    known: u32,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Queue {
    ids: Vec<(u32, u32)>,
    order: Vec<u32>,
    ends: Vec<u32>,
    items: Vec<Item>,
    hits: Vec<u32>,
    fresh: Vec<u32>,
    late: Vec<u32>,
    shut: bool,
}

impl Queue {
    pub(super) fn shut() -> Self {
        Self {
            shut: true,
            ..Self::default()
        }
    }

    #[inline]
    pub(super) const fn is_empty(&self) -> bool {
        self.ids.is_empty()
    }

    #[inline]
    pub(super) const fn full(&self) -> bool {
        self.ids.len() >= FULL
    }

    #[inline]
    pub(super) fn push(&mut self, id: u32, rank: u32) -> bool {
        if self.ids.len() == self.ids.capacity() && !self.open() {
            return false;
        }
        self.ids.push((id, rank));
        true
    }

    #[cold]
    #[inline(never)]
    fn open(&mut self) -> bool {
        if self.shut || !self.ids.is_empty() || self.ids.try_reserve_exact(ROOM).is_err() {
            return false;
        }
        let whole = self.items.try_reserve_exact(ROOM).is_ok()
            && self.fresh.try_reserve_exact(MOST_SPINE + 2).is_ok();
        let made = (try_vec(ROOM, 0), try_vec(RANKED, 0), try_vec(ROOM, 0));
        let (true, (Some(order), Some(ends), Some(hits))) = (whole, made) else {
            return false;
        };
        (self.order, self.ends, self.hits) = (order, ends, hits);
        true
    }

    #[inline]
    fn sort(&mut self) -> Option<usize> {
        let most = RANKED.wrapping_sub(2);
        let mut deepest = 0;
        for &(_, rank) in &self.ids {
            let rank = super::index(rank).min(most);
            deepest = deepest.max(rank);
            let count = self.ends.get_mut(rank.wrapping_add(1))?;
            *count = count.wrapping_add(1);
        }
        let mut total = 0_u32;
        for end in self.ends.get_mut(..=deepest.wrapping_add(1))? {
            total = total.wrapping_add(*end);
            *end = total;
        }
        for &(id, rank) in &self.ids {
            let end = self.ends.get_mut(super::index(rank).min(most))?;
            *self.order.get_mut(super::index(*end))? = id;
            *end = end.wrapping_add(1);
        }
        Some(deepest)
    }
}

#[inline]
const fn mix(state: u64, value: u64) -> u64 {
    (state.rotate_left(29) ^ value).wrapping_mul(MULTIPLIER)
}

#[inline]
const fn key_of(state: u64, head: u64) -> u64 {
    let mixed = (state.rotate_left(29) ^ head).wrapping_mul(FINISHER);
    (mixed ^ mixed.wrapping_shr(32)).wrapping_shr(KEY_SHIFT)
}

#[inline]
fn spine(
    base: &Base,
    term: &Term,
    mut each: impl FnMut(TermId, &Term, u32) -> Option<()>,
) -> Option<u64> {
    let mut each = |at: TermId, binds: u32| each(at, base.get(at.0)?, binds);
    let mut cur = term;
    for _ in 0..MOST_SPINE {
        let (f, x) = match cur.node() {
            Node::App(f, x, _) => (f, x),
            Node::Lam(ty, body, _) => {
                each(body, 1)?;
                each(ty, 0)?;
                return Some(LAMBDA);
            }
            Node::Pi(ty, body, _) => {
                each(body, 1)?;
                each(ty, 0)?;
                return Some(PI);
            }
            Node::Proj { name, idx, value } if idx < PROJECTIONS => {
                each(value, 0)?;
                return Some(pair(name.0, idx | PROJECTED));
            }
            _ => return None,
        };
        each(x, 0)?;
        let head = base.get(f.0)?;
        if head.closed() {
            return Some(pair(f.0, 0));
        }
        if !matches!(head.node(), Node::App(..)) {
            each(f, 0)?;
            return Some(OPEN);
        }
        cur = head;
    }
    None
}

#[inline]
fn walk(
    base: &Base,
    own: &Term,
    other: &Term,
    same: impl Fn((TermId, &Term), (TermId, &Term), u32) -> Option<bool>,
) -> Option<bool> {
    let agree = |a: TermId, b: TermId, binds: u32| {
        let left = base.get(a.0)?;
        if a == b && left.closed() {
            return Some(true);
        }
        same((a, left), (b, base.get(b.0)?), binds)
    };
    let (mut left, mut right) = (own, other);
    for _ in 0..MOST_SPINE {
        let (f, g) = match (left.node(), right.node()) {
            (Node::App(f, x, _), Node::App(g, y, _)) => {
                if !agree(x, y, 0)? {
                    return Some(false);
                }
                (f, g)
            }
            (Node::Lam(ty, body, _), Node::Lam(other, inner, _))
            | (Node::Pi(ty, body, _), Node::Pi(other, inner, _)) => {
                return Some(agree(body, inner, 1)? && agree(ty, other, 0)?);
            }
            (
                Node::Proj { name, idx, value },
                Node::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) => return Some((name, idx) == (other, at) && agree(value, inner, 0)?),
            _ => return Some(false),
        };
        left = base.get(f.0)?;
        if f == g {
            return Some(left.closed() || same((f, left), (f, left), 0)?);
        }
        right = base.get(g.0)?;
        if left.closed() || right.closed() {
            return Some(false);
        }
        match (left.node(), right.node()) {
            (Node::App(..), Node::App(..)) => {}
            (Node::App(..), _) | (_, Node::App(..)) => return Some(false),
            _ => return agree(f, g, 0),
        }
    }
    Some(false)
}

#[inline]
fn greet(base: &Base, hits: &[u32]) {
    let mut seen = 0;
    for &id in hits {
        seen |= base.get(id).map_or(0, |term| term.mask);
    }
    core::hint::black_box(seen);
    for &id in hits {
        let mut cur = id;
        for _ in 0..MOST_GREETED {
            let Some(Node::App(next, last, _) | Node::Lam(next, last, _) | Node::Pi(next, last, _)) =
                base.get(cur).map(Term::node)
            else {
                break;
            };
            seen |= base.get(last.0).map_or(0, |term| term.mask);
            cur = next.0;
        }
    }
    core::hint::black_box(seen);
}

impl Origins {
    #[inline(never)]
    pub(in crate::nbe) fn settle(&mut self, base: &mut Base) {
        if self.broken || self.queue.is_empty() {
            return;
        }
        self.sealed = false;
        let mut queue = core::mem::take(&mut self.queue);
        if self.rounds(&mut queue, base).is_none() {
            self.give_up();
            return;
        }
        queue.ids.clear();
        self.queue = queue;
    }

    #[inline]
    fn rounds(&mut self, queue: &mut Queue, base: &mut Base) -> Option<()> {
        let deepest = queue.sort()?;
        let mut from = 0;
        for rank in 0..=deepest.wrapping_add(1) {
            let to = super::index(core::mem::take(queue.ends.get_mut(rank)?));
            if from != to {
                self.round(base, queue, from..to)?;
            }
            from = to;
        }
        Some(())
    }

    #[inline]
    fn round(&mut self, base: &mut Base, queue: &mut Queue, ids: Range<usize>) -> Option<()> {
        queue.items.clear();
        for &id in queue.order.get(ids)? {
            let key = self.key(base, id, &mut queue.fresh);
            if !queue.fresh.is_empty() && Self::defer(base, id, &queue.fresh, &mut queue.late)? {
                self.assign(base, id, FRESH);
                continue;
            }
            match key {
                Some(key) if queue.items.len() < queue.items.capacity() => queue.items.push(Item {
                    key,
                    at: 0,
                    id,
                    known: id,
                }),
                _ => self.assign(base, id, FRESH),
            }
        }
        let wanted = queue.items.len().saturating_add(queue.late.len());
        if !self.slots.spare(wanted) {
            return None;
        }
        if !queue.late.is_empty() {
            self.admit(base, queue);
        }
        let mut seen = 0;
        for item in &mut queue.items {
            item.at = self.slots.home(item.key);
            seen |= self.slots.touch(item.at);
        }
        core::hint::black_box(seen);
        let found = self.probe(&mut queue.items, &mut queue.hits);
        greet(base, queue.hits.get(..found)?);
        for item in &queue.items {
            let Some(first) = self.place(base, item) else {
                self.assign(base, item.id, FRESH);
                continue;
            };
            base.mark_copied(first);
            base.mark_copied(item.id);
            self.assign(base, item.id, first);
            Self::release(base, first, &mut queue.late)?;
        }
        Some(())
    }

    #[inline]
    fn key(&self, base: &Base, id: u32, fresh: &mut Vec<u32>) -> Option<u64> {
        fresh.clear();
        let term = base.get(id)?;
        if term.uses_far() {
            self.far_key(base, id, term, fresh)
        } else {
            self.near_key(base, term, fresh)
        }
    }

    #[inline(never)]
    fn admit(&mut self, base: &Base, queue: &mut Queue) {
        for id in queue.late.drain(..) {
            let Some(key) = self.key(base, id, &mut queue.fresh) else {
                continue;
            };
            let mut at = self.slots.home(key);
            for _ in 0..MOST_PROBES {
                if self.slots.touch(at) == 0 {
                    self.slots.fill(at, key, id);
                    break;
                }
                at = self.slots.after(at);
            }
        }
    }

    #[inline]
    fn release(base: &mut Base, id: u32, late: &mut Vec<u32>) -> Option<bool> {
        let state = base.get(id)?.waiting();
        if !(SETTLED..USED).contains(&state) {
            return Some(false);
        }
        base.assign(id, USED);
        if state == FRESH {
            return Some(true);
        }
        if late.len() == late.capacity() && !reserve(late) {
            return None;
        }
        late.push(state ^ SETTLED);
        Some(false)
    }

    #[inline]
    fn defer(base: &mut Base, id: u32, fresh: &[u32], late: &mut Vec<u32>) -> Option<bool> {
        let mut free = None;
        for &child in fresh {
            if Self::release(base, child, late)? && free.is_none() {
                free = Some(child);
            }
        }
        let Some(child) = free.filter(|_| id < FRESH ^ SETTLED) else {
            return Some(false);
        };
        base.assign(child, SETTLED | id);
        Some(true)
    }

    #[inline]
    fn assign(&mut self, base: &mut Base, id: u32, state: u32) {
        if base.assign(id, state) {
            self.assign_aside(id, if state == FRESH { id } else { state });
        }
    }

    #[cold]
    #[inline(never)]
    fn assign_aside(&mut self, id: u32, first: u32) {
        if let Some(own) = self.aside(id).and_then(|at| self.singles.get_mut(at)) {
            own.1 = first;
        }
    }

    #[inline]
    fn origin(&self, at: TermId, term: &Term) -> u32 {
        let state = term.state(at.0);
        if state & PENDING == 0 {
            state
        } else if state == ASIDE {
            self.single(at.0)
        } else {
            at.0
        }
    }

    #[inline]
    fn meet(&self, at: TermId, term: &Term, fresh: &mut Vec<u32>) -> u32 {
        let state = term.state(at.0);
        if state & PENDING == 0 {
            return state;
        }
        if state == ASIDE {
            return self.single(at.0);
        }
        if (SETTLED..USED).contains(&state) && fresh.len() < fresh.capacity() {
            fresh.push(at.0);
        }
        at.0
    }

    #[inline]
    fn near_key(&self, base: &Base, term: &Term, fresh: &mut Vec<u32>) -> Option<u64> {
        let all = term.mask;
        let mut state = u64::from(all.count());
        let head = spine(base, term, |at, term, binds| {
            if binds != 0 && term.uses_far() {
                return None;
            }
            let place = place_of(all, term.mask.wrapping_shr(binds));
            state = mix(state, pair(self.meet(at, term, fresh), place));
            Some(())
        });
        Some(key_of(state, head?))
    }

    #[inline(never)]
    fn far_key(&self, base: &Base, id: u32, term: &Term, fresh: &mut Vec<u32>) -> Option<u64> {
        let all = self.uses(base, TermId(id), term)?;
        let mut state = u64::from(all.count());
        let head = spine(base, term, |at, term, binds| {
            let place = place_of(all, self.uses(base, at, term)?.wrapping_shr(binds));
            state = mix(state, pair(self.meet(at, term, fresh), place));
            Some(())
        });
        Some(key_of(state, head?))
    }

    #[inline]
    fn probe(&self, items: &mut [Item], hits: &mut [u32]) -> usize {
        let mut found = 0_usize;
        for item in items {
            let (mut at, key) = (item.at, item.key);
            for _ in 0..MOST_PROBES {
                let slot = self.slots.touch(at);
                if slot == 0 {
                    break;
                }
                if holds(slot, key) {
                    item.known = known_of(slot);
                    break;
                }
                at = self.slots.after(at);
            }
            item.at = at;
            if let Some(hit) = hits.get_mut(found) {
                *hit = item.known;
            }
            found = found.wrapping_add(usize::from(item.known != item.id));
        }
        found
    }

    #[inline]
    fn place(&mut self, base: &Base, item: &Item) -> Option<u32> {
        let mut at = item.at;
        if item.known == item.id {
            if self.slots.touch(at) == 0 {
                self.slots.fill(at, item.key, item.id);
                return None;
            }
        } else if self.alike(base, item.id, item.known) == Some(true) {
            return Some(item.known);
        } else {
            at = self.slots.after(at);
        }
        self.seek(base, item, at)
    }

    #[inline(never)]
    fn seek(&mut self, base: &Base, item: &Item, mut at: u32) -> Option<u32> {
        let mut tries = MOST_TRIES;
        for _ in 0..MOST_PROBES {
            let slot = self.slots.touch(at);
            if slot == 0 {
                self.slots.fill(at, item.key, item.id);
                return None;
            }
            if holds(slot, item.key) {
                let known = known_of(slot);
                if self.alike(base, item.id, known) == Some(true) {
                    return Some(known);
                }
                tries = tries.checked_sub(1)?;
            }
            at = self.slots.after(at);
        }
        None
    }

    #[inline(never)]
    fn alike(&self, base: &Base, id: u32, known: u32) -> Option<bool> {
        let (own, other) = (base.get(id)?, base.get(known)?);
        if own.uses_far() || other.uses_far() {
            return self.far_alike(base, (id, own), (known, other));
        }
        self.near_alike(base, own, other)
    }

    #[inline]
    fn near_alike(&self, base: &Base, own: &Term, other: &Term) -> Option<bool> {
        let renaming = Renaming::new(own.mask, other.mask);
        let agree = |at: TermId, to: TermId, binds: u32| {
            let left = base.get(at.0)?;
            if at == to {
                let mask = left.mask.wrapping_shr(binds);
                return Some(mask == 0 || renaming.carries(mask, mask));
            }
            let right = base.get(to.0)?;
            let masks = (
                left.mask.wrapping_shr(binds),
                right.mask.wrapping_shr(binds),
            );
            Some(
                self.origin(at, left) == self.origin(to, right)
                    && renaming.carries(masks.0, masks.1),
            )
        };
        let (mut left, mut right) = (own, other);
        for _ in 0..MOST_SPINE {
            let (f, g) = match (left.node(), right.node()) {
                (Node::App(f, x, _), Node::App(g, y, _)) => {
                    if !agree(x, y, 0)? {
                        return Some(false);
                    }
                    (f, g)
                }
                (Node::Lam(ty, body, _), Node::Lam(other, inner, _))
                | (Node::Pi(ty, body, _), Node::Pi(other, inner, _)) => {
                    return Some(agree(body, inner, 1)? && agree(ty, other, 0)?);
                }
                _ => return walk(base, left, right, |(at, _), (to, _), _| agree(at, to, 0)),
            };
            if f == g {
                return agree(f, g, 0);
            }
            (left, right) = (base.get(f.0)?, base.get(g.0)?);
            if left.closed() || right.closed() {
                return Some(false);
            }
            match (left.node(), right.node()) {
                (Node::App(..), Node::App(..)) => {}
                (Node::App(..), _) | (_, Node::App(..)) => return Some(false),
                _ => return agree(f, g, 0),
            }
        }
        Some(false)
    }

    #[inline(never)]
    fn far_alike(
        &self,
        base: &Base,
        (id, own): (u32, &Term),
        (known, other): (u32, &Term),
    ) -> Option<bool> {
        let renaming = Renaming::new(
            self.uses(base, TermId(id), own)?,
            self.uses(base, TermId(known), other)?,
        );
        walk(base, own, other, |(at, a), (to, b), binds| {
            if self.origin(at, a) != self.origin(to, b) {
                return Some(false);
            }
            let left = self.uses(base, at, a)?.wrapping_shr(binds);
            let right = self.uses(base, to, b)?.wrapping_shr(binds);
            Some(renaming.carries(left, right))
        })
    }
}
