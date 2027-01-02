pub(super) mod origins;

use alloc::vec::Vec;
use core::ops::Range;

use super::table::{FarMap, Kept, OutlineTable, hash1, index, pair, ranks, try_shrink_to, try_vec};
use super::term::{Node, Term, TermId};

const FAR: u32 = 1 << 31;
pub(super) const LAMBDA: u64 = 1 << 63;
pub(super) const PI: u64 = 1 << 31;
pub(super) const VARIABLE: u32 = COPIED - 1;
const PROJECTIONS: u32 = 1 << 30;
const COPIED: u32 = 1 << 31;
const DEPTH: u32 = 1 << 6;
const SPREAD_LIMIT: u32 = u128::BITS;
const SPREAD_VISITS: u32 = 1 << 8;
const SPREAD_SLOTS: usize = 1 << 12;
const MOST_RANKED: u32 = 31;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Spread {
    pub at: u32,
    pub mask: u128,
}

#[derive(Clone, Copy, Debug)]
struct Near {
    mask: u32,
    first: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Copies {
    enabled: bool,
    start: usize,
    near: Vec<Near>,
    far: FarMap,
    slots: OutlineTable,
    exact: bool,
    marks: Vec<(u64, u32)>,
    spreads: Vec<u128>,
    distant: Vec<(u32, u128)>,
}

#[inline]
const fn skippable(term: &Term) -> bool {
    term.closed()
        || term.mask & FAR != 0
        || matches!(term.node(), Node::Let(..))
        || matches!(term.node(), Node::Proj { idx, .. } if idx >= PROJECTIONS)
}

impl Copies {
    pub fn fit(&mut self, _terms: usize) {
        (self.enabled, self.start, self.exact) = (false, 0, false);
        self.spreads.clear();
        self.marks.clear();
        self.near.clear();
        try_shrink_to(&mut self.near, 1 << 17);
        self.far.empty();
        self.slots.clear();
    }

    #[inline]
    fn close(&self, term: TermId) -> Option<u32> {
        let at = index(term.0).wrapping_sub(self.start);
        self.near.get(at).map(|own| own.first)
    }

    #[must_use]
    #[inline(never)]
    pub fn spread(&self, term: TermId) -> Option<Spread> {
        let at = self.spread_of(index(term.0).wrapping_sub(self.start))?;
        let &mask = self.spreads.get(index(at)).filter(|&&mask| mask != 0)?;
        Some(Spread { at, mask })
    }

    #[inline]
    fn spread_of(&self, own: usize) -> Option<u32> {
        let &(marks, start) = self.marks.get(own.wrapping_shr(6))?;
        let bit = 1_u64.wrapping_shl(u32::try_from(own & 63).unwrap_or(0));
        let before = (marks & bit.wrapping_sub(1)).count_ones();
        (marks & bit != 0).then(|| start.wrapping_add(before))
    }

    #[must_use]
    #[inline]
    pub fn spread_at(&self, at: u32) -> u128 {
        self.spreads.get(index(at)).copied().unwrap_or(0)
    }

    #[must_use]
    #[inline]
    pub fn copied(&self, term: TermId) -> bool {
        self.close(term).is_some_and(|first| first & COPIED != 0)
    }

    #[inline]
    pub fn first_known(&mut self, terms: &[Term], term: TermId, info: &Term) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = entry & !COPIED;
            return TermId(if first == VARIABLE { term.0 } else { first });
        }
        if let Some(first) = self.far.get(term.0) {
            return TermId(first);
        }
        if !self.enabled || skippable(info) || index(term.0) >= terms.len() {
            return term;
        }
        TermId(self.enter(terms, term.0, info))
    }

    #[inline(never)]
    fn enter(&mut self, terms: &[Term], id: u32, info: &Term) -> u32 {
        if index(id) < self.start {
            self.distant::<false>(terms, id, info, DEPTH)
        } else {
            self.distant::<true>(terms, id, info, DEPTH)
        }
    }

    fn distant<const NEAR: bool>(
        &mut self,
        terms: &[Term],
        id: u32,
        info: &Term,
        depth: u32,
    ) -> u32 {
        let Some(depth) = depth.checked_sub(1) else {
            return self.far.get(id).unwrap_or(id);
        };
        let at = match self.far.claim(id) {
            Ok(first) => return first,
            Err(at) => at,
        };
        let Some(parts) = Parts::of(info) else {
            return id;
        };
        let other = if parts.single { parts.lhs } else { parts.rhs };
        let (Some(lhs), Some(rhs)) = (terms.get(index(parts.lhs.0)), terms.get(index(other.0)))
        else {
            return id;
        };
        let first = self.distant_child::<NEAR>(terms, parts.lhs, lhs, depth);
        let second = if parts.single {
            0
        } else {
            self.distant_child::<NEAR>(terms, parts.rhs, rhs, depth)
        };
        let (head, tail) = parts.outline(info.mask, (first, lhs.mask), (second, rhs.mask));
        let Some(first) = self.slots.probe(id, head, tail) else {
            return id;
        };
        self.far.settle(at, id, first);
        first
    }

    #[inline]
    fn distant_child<const NEAR: bool>(
        &mut self,
        terms: &[Term],
        at: TermId,
        term: &Term,
        depth: u32,
    ) -> u32 {
        if NEAR && let Some(entry) = self.close(at) {
            return entry & !COPIED;
        }
        if matches!(term.node(), Node::BVar(_)) {
            VARIABLE
        } else if skippable(term) {
            at.0
        } else if let Some(first) = self.far.get(at.0) {
            first
        } else {
            self.distant::<NEAR>(terms, at.0, term, depth)
        }
    }

    #[inline(never)]
    fn far_child(&mut self, terms: &[Term], at: TermId) -> Near {
        let Some(term) = terms.get(index(at.0)) else {
            return Near {
                mask: FAR,
                first: at.0,
            };
        };
        Near {
            mask: term.mask,
            first: self.distant_child::<false>(terms, at, term, DEPTH),
        }
    }

    #[inline]
    fn child(&mut self, terms: &[Term], near: &[Near], start: u32, at: TermId) -> Near {
        if let Some(own) = near.get(index(at.0.wrapping_sub(start))) {
            return Near {
                mask: own.mask,
                first: own.first & !COPIED,
            };
        }
        self.far_child(terms, at)
    }

    pub fn note(&mut self, terms: &[Term], range: Range<usize>, kept: Kept, exact: bool) {
        (self.enabled, self.start) = (true, range.start);
        self.exact = exact && kept == Kept::Every && self.seed(range.len());
        self.near.clear();
        self.far.clear();
        self.slots.reset(range.len(), kept);
        let own = terms.get(range).unwrap_or_default();
        self.near.reserve(own.len());
        match kept {
            Kept::Every if self.exact => self.note_kept::<true, true>(terms, own),
            Kept::Every => self.note_kept::<true, false>(terms, own),
            Kept::Latest => self.note_kept::<false, false>(terms, own),
        }
    }

    #[inline(never)]
    fn note_kept<const EVERY: bool, const EXACT: bool>(&mut self, terms: &[Term], own: &[Term]) {
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        let mut near = core::mem::take(&mut self.near);
        let mut next = start;
        for term in own {
            let (id, mask) = (next, term.mask);
            next = next.wrapping_add(1);
            let (lhs, rhs, binds, tag) = match term.node() {
                Node::BVar(idx) => {
                    if EXACT && mask & FAR != 0 {
                        let _ = self.keep_spread(id, lone(idx));
                    }
                    near.push(Near {
                        mask,
                        first: VARIABLE,
                    });
                    continue;
                }
                _ if term.closed() || mask & FAR != 0 => {
                    let first = if EXACT && mask != 0 {
                        self.note_far(terms, &mut near, start, id, term)
                    } else {
                        id
                    };
                    near.push(Near { mask, first });
                    continue;
                }
                Node::App(f, x, _) => (f, x, 0, 0),
                Node::Lam(ty, body, _) => (ty, body, 1, LAMBDA),
                Node::Pi(ty, body, _) => (ty, body, 1, PI),
                _ => {
                    let first = self.note_single::<EVERY>(terms, &mut near, start, id, term);
                    near.push(Near { mask, first });
                    continue;
                }
            };
            let left = self.child(terms, &near, start, lhs);
            let right = self.child(terms, &near, start, rhs);
            if EXACT && binds != 0 && right.mask & FAR != 0 {
                near.push(Near { mask, first: id });
                continue;
            }
            let marks = ranks(mask, left.mask, right.mask.wrapping_shr(binds));
            let head = pair(left.first, right.first);
            let known = self.slots.probe_kept::<EVERY>(id, head, marks | tag);
            let first = known.map_or(id, |first| mark(&mut near, start, first));
            near.push(Near { mask, first });
        }
        self.near = near;
    }

    #[inline(never)]
    fn note_single<const EVERY: bool>(
        &mut self,
        terms: &[Term],
        near: &mut [Near],
        start: u32,
        id: u32,
        term: &Term,
    ) -> u32 {
        let Some(parts) = Parts::of(term).filter(|_| !skippable(term)) else {
            return id;
        };
        let value = self.child(terms, near, start, parts.lhs);
        let (head, tail) = parts.outline(term.mask, (value.first, value.mask), (0, 0));
        let known = self.slots.probe_kept::<EVERY>(id, head, tail);
        known.map_or(id, |first| mark(near, start, first))
    }

    fn seed(&mut self, len: usize) -> bool {
        self.spreads.clear();
        if self.distant.is_empty() {
            let Some(slots) = try_vec(SPREAD_SLOTS, (0, 0)) else {
                return false;
            };
            self.distant = slots;
        } else {
            self.distant.fill((0, 0));
        }
        self.marks.clear();
        let blocks = len.wrapping_shr(6).saturating_add(1);
        if self.marks.try_reserve(blocks).is_err() || self.spreads.try_reserve(blocks).is_err() {
            return false;
        }
        self.marks.resize(blocks, (0, 0));
        self.spreads.push(0);
        true
    }

    #[inline]
    fn keep_spread(&mut self, id: u32, mask: u128) -> bool {
        let own = index(id).wrapping_sub(self.start);
        let Ok(at) = u32::try_from(self.spreads.len()) else {
            return false;
        };
        if self.spreads.len() == self.spreads.capacity() && !reserve_spreads(&mut self.spreads) {
            return false;
        }
        let Some((marks, start)) = self.marks.get_mut(own.wrapping_shr(6)) else {
            return false;
        };
        if *marks == 0 {
            *start = at;
        }
        *marks |= 1_u64.wrapping_shl(u32::try_from(own & 63).unwrap_or(0));
        self.spreads.push(mask);
        true
    }

    #[inline]
    fn side(&mut self, terms: &[Term], near: &[Near], start: u32, at: TermId) -> Side {
        let own = index(at.0.wrapping_sub(start));
        if let Some(known) = near.get(own) {
            let mask = if known.mask & FAR == 0 {
                Some(u128::from(known.mask))
            } else {
                self.spread_of(own).map(|at| self.spread_at(at))
            };
            return Side {
                mask: mask.filter(|&mask| mask != 0 || known.mask == 0),
                first: known.first & !COPIED,
            };
        }
        self.far_side(terms, at)
    }

    #[inline(never)]
    fn far_side(&mut self, terms: &[Term], at: TermId) -> Side {
        let Some(term) = terms.get(index(at.0)) else {
            return Side {
                mask: None,
                first: at.0,
            };
        };
        if !term.uses_far() {
            return Side {
                mask: Some(u128::from(term.mask)),
                first: self.distant_child::<false>(terms, at, term, DEPTH),
            };
        }
        let mut visits = SPREAD_VISITS;
        let mask = self.distant_spread(terms, at, term, &mut visits);
        let bound = matches!(term.node(), Node::BVar(_));
        Side {
            mask: Some(mask).filter(|&mask| mask != 0),
            first: if bound { VARIABLE } else { at.0 },
        }
    }

    #[inline(never)]
    fn note_far(
        &mut self,
        terms: &[Term],
        near: &mut [Near],
        start: u32,
        id: u32,
        term: &Term,
    ) -> u32 {
        let (all, outline) = self.far_outline(terms, near, start, term);
        let kept = self.keep_spread(id, all.unwrap_or(0));
        let Some((head, tail)) = outline.filter(|_| kept) else {
            return id;
        };
        let known = self.slots.probe_kept::<true>(id, head, tail);
        known.map_or(id, |first| mark(near, start, first))
    }

    #[inline]
    fn far_outline(
        &mut self,
        terms: &[Term],
        near: &[Near],
        start: u32,
        term: &Term,
    ) -> (Option<u128>, Option<(u64, u64)>) {
        if let Node::Let(ty, value, body) = term.node() {
            let [ty, value, body] = [ty, value, body].map(|at| self.side(terms, near, start, at));
            let all = ty.mask.zip(value.mask).zip(body.mask);
            let all = all.map(|((ty, value), body)| ty | value | body.wrapping_shr(1));
            return (all, None);
        }
        let Some(parts) = Parts::of(term) else {
            let Node::Proj { value, .. } = term.node() else {
                return (None, None);
            };
            return (self.side(terms, near, start, value).mask, None);
        };
        let left = self.side(terms, near, start, parts.lhs);
        if parts.single {
            let outline = parts.outline(0, (left.first, 0), (0, 0));
            return (left.mask, left.mask.map(|_| outline));
        }
        let right = self.side(terms, near, start, parts.rhs);
        let Some((own, other)) = left.mask.zip(right.mask) else {
            return (None, None);
        };
        let other = other.wrapping_shr(parts.binds);
        let all = own | other;
        if all.count_ones() > MOST_RANKED {
            return (Some(all), None);
        }
        let head = pair(left.first, right.first);
        (
            Some(all),
            Some((head, spread_ranks(all, own, other) | parts.tag)),
        )
    }

    fn distant_spread(
        &mut self,
        terms: &[Term],
        at: TermId,
        term: &Term,
        visits: &mut u32,
    ) -> u128 {
        if let Node::BVar(idx) = term.node() {
            return lone(idx);
        }
        let slot = index(hash1(u64::from(at.0))) & SPREAD_SLOTS.wrapping_sub(1);
        if let Some(&(own, known)) = self.distant.get(slot)
            && own == at.0
            && known != 0
        {
            return known;
        }
        let Some(left) = visits.checked_sub(1) else {
            return 0;
        };
        *visits = left;
        let sides = match term.node() {
            Node::App(f, x, _) => [(f, 0), (x, 0), (x, 0)],
            Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => [(ty, 0), (body, 1), (body, 1)],
            Node::Let(ty, value, body) => [(ty, 0), (value, 0), (body, 1)],
            Node::Proj { value, .. } => [(value, 0); 3],
            _ => return 0,
        };
        let mut all = 0;
        let mut last = None;
        for (side, binds) in sides {
            if last.replace((side, binds)) == Some((side, binds)) {
                continue;
            }
            let Some(info) = terms.get(index(side.0)) else {
                return 0;
            };
            let mask = if info.uses_far() {
                match self.distant_spread(terms, side, info, visits) {
                    0 => return 0,
                    mask => mask,
                }
            } else {
                u128::from(info.mask)
            };
            all |= mask.wrapping_shr(binds);
        }
        if let Some(slot) = self.distant.get_mut(slot) {
            *slot = (at.0, all);
        }
        all
    }
}

#[derive(Clone, Copy, Debug)]
struct Side {
    mask: Option<u128>,
    first: u32,
}

#[inline]
const fn lone(idx: u32) -> u128 {
    if idx < SPREAD_LIMIT {
        1_u128.wrapping_shl(idx)
    } else {
        0
    }
}

#[cold]
#[inline(never)]
fn reserve_spreads(spreads: &mut Vec<u128>) -> bool {
    #[cfg(test)]
    if spread_probe::refused() {
        return false;
    }
    spreads.try_reserve_exact(spreads.len().max(1)).is_ok()
}

#[inline]
fn spread_ranks(all: u128, left: u128, right: u128) -> u64 {
    if (left == 0 || left == all) && (right == 0 || right == all) {
        let whole = u32::MAX
            .checked_shr(u32::BITS.saturating_sub(all.count_ones()))
            .unwrap_or(0);
        return pair(
            if left == 0 { 0 } else { whole },
            if right == 0 { 0 } else { whole },
        );
    }
    let halves = |mask: u128| {
        let low = u64::try_from(mask & u128::from(u64::MAX)).unwrap_or(0);
        let high = u64::try_from(mask.wrapping_shr(u64::BITS)).unwrap_or(0);
        [low, high]
    };
    let ([low, high], [left_low, left_high], [right_low, right_high]) =
        (halves(all), halves(left), halves(right));
    let (mut marks, mut rank) = (0, 0);
    for (mut all, left, right) in [(low, left_low, right_low), (high, left_high, right_high)] {
        while all != 0 {
            let at = all.trailing_zeros();
            let both = (left.wrapping_shr(at) & 1).wrapping_shl(32) | right.wrapping_shr(at) & 1;
            marks |= both.wrapping_shl(rank);
            rank = rank.wrapping_add(1);
            all &= all.wrapping_sub(1);
        }
    }
    marks
}

#[inline]
fn mark(near: &mut [Near], start: u32, first: u32) -> u32 {
    if let Some(own) = near.get_mut(index(first.wrapping_sub(start))) {
        own.first |= COPIED;
    }
    first | COPIED
}

#[derive(Clone, Copy)]
struct Parts {
    lhs: TermId,
    rhs: TermId,
    binds: u32,
    single: bool,
    tag: u64,
}

impl Parts {
    #[inline]
    fn of(term: &Term) -> Option<Self> {
        let (lhs, rhs, binds, tag) = match term.node() {
            Node::App(f, x, _) => (f, x, 0, 0),
            Node::Lam(ty, body, _) => (ty, body, 1, LAMBDA),
            Node::Pi(ty, body, _) => (ty, body, 1, PI),
            Node::Proj { name, idx, value } if idx < PROJECTIONS => {
                return Some(Self {
                    lhs: value,
                    rhs: TermId(name.0),
                    binds: 0,
                    single: true,
                    tag: LAMBDA | PI | u64::from(idx),
                });
            }
            _ => return None,
        };
        Some(Self {
            lhs,
            rhs,
            binds,
            single: false,
            tag,
        })
    }

    #[inline]
    fn outline(self, mask: u32, left: (u32, u32), right: (u32, u32)) -> (u64, u64) {
        if self.single {
            return (pair(left.0, self.rhs.0), self.tag);
        }
        let marks = ranks(mask, left.1, right.1.wrapping_shr(self.binds));
        (pair(left.0, right.0), marks | self.tag)
    }
}

#[cfg(test)]
mod spread_probe {
    extern crate std;

    use core::cell::Cell;

    std::thread_local! {
        static REFUSE: Cell<u32> = const { Cell::new(0) };
    }

    pub(super) fn refuse_at(turn: u32) {
        REFUSE.with(|cell| cell.set(turn));
    }

    pub(super) fn refused() -> bool {
        REFUSE.with(|cell| {
            let left = cell.get();
            cell.set(left.saturating_sub(1));
            left == 1
        })
    }
}

#[cfg(test)]
mod copies_test;
#[cfg(test)]
mod spread_closure_test;
#[cfg(test)]
mod step_cliff_test;
