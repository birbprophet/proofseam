use alloc::vec::Vec;
use core::ops::Range;

use super::table::{Paged, hash2, index, pair, split};
use super::term::{Held, Node, Term, TermId};

const FAR: u32 = 1 << 31;
const LAMBDA: u64 = 1 << 63;
const PI: u64 = 1 << 31;
const VARIABLE: u32 = COPIED - 1;
const PROJECTIONS: u32 = 1 << 30;
const COPIED: u32 = 1 << 31;
const DEPTH: u32 = 1 << 6;
const UNKNOWN: (u64, u64) = (u64::MAX, u64::MAX);

#[derive(Clone, Debug, Default)]
pub struct Copies {
    enabled: bool,
    start: usize,
    near: Vec<u64>,
    outlines: Vec<(u64, u64)>,
    far: Paged,
    slots: Vec<u64>,
}

#[inline]
fn ranks(all: u32, left: u32, right: u32) -> u64 {
    if (left == 0 || left == all) && (right == 0 || right == all) {
        let every = 1_u32.wrapping_shl(all.count_ones()).wrapping_sub(1);
        let whole = |own: u32| if own == 0 { 0 } else { every };
        return pair(whole(left), whole(right));
    }
    let start = all.trailing_zeros();
    let run = all.wrapping_shr(start);
    if run & run.wrapping_add(1) == 0 {
        return pair(left.wrapping_shr(start), right.wrapping_shr(start));
    }
    let (mut left, mut right) = (left.wrapping_shr(start), right.wrapping_shr(start));
    let mut run = run;
    loop {
        let gap = run.trailing_ones();
        let above = run.wrapping_shr(gap);
        if above == 0 {
            return pair(left, right);
        }
        let width = above.trailing_zeros();
        let low = 1_u32.wrapping_shl(gap).wrapping_sub(1);
        run = run & low | run.wrapping_shr(width) & !low;
        left = left & low | left.wrapping_shr(width) & !low;
        right = right & low | right.wrapping_shr(width) & !low;
    }
}

impl Copies {
    pub fn fit(&mut self, terms: usize) {
        self.enabled = false;
        self.start = 0;
        self.near.clear();
        self.outlines.clear();
        self.far.fit(terms);
    }

    #[inline]
    fn close(&self, term: TermId) -> Option<u64> {
        let at = index(term.0).wrapping_sub(self.start);
        self.near.get(at).copied()
    }

    #[must_use]
    #[inline]
    pub fn copied(&self, term: TermId) -> bool {
        self.close(term)
            .is_some_and(|entry| entry & u64::from(COPIED) != 0)
    }

    #[must_use]
    #[inline]
    pub fn older(&self, term: TermId) -> bool {
        self.enabled && self.close(term).is_none()
    }

    #[inline]
    pub fn first(&mut self, terms: &Held<'_>, term: TermId) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = split(entry).1 & !COPIED;
            return if first == VARIABLE {
                term
            } else {
                TermId(first)
            };
        }
        TermId(self.distant(terms, term, DEPTH))
    }

    #[inline(never)]
    fn distant(&mut self, terms: &Held<'_>, term: TermId, depth: u32) -> u32 {
        let known = self.far.get(index(term.0));
        if let Some(known) = known.and_then(|known| known.checked_sub(1)) {
            return known;
        }
        let Some(info) = terms.get(index(term.0)) else {
            return term.0;
        };
        if !self.enabled || depth == 0 || info.closed() || info.mask & FAR != 0 {
            return term.0;
        }
        let first = self.find(terms, term.0, info, depth.wrapping_sub(1));
        let first = first.unwrap_or(term.0);
        self.far.set(index(term.0), first.wrapping_add(1));
        first
    }

    #[inline]
    fn child(&mut self, terms: &Held<'_>, at: TermId, depth: u32) -> Option<(u32, u32)> {
        if let Some(entry) = self.close(at) {
            let (mask, first) = split(entry);
            return Some((first & !COPIED, mask));
        }
        let term = terms.get(index(at.0))?;
        if term.closed() {
            return Some((at.0, 0));
        }
        let first = if matches!(term.node, Node::BVar(_)) {
            VARIABLE
        } else {
            self.distant(terms, at, depth)
        };
        Some((first, term.mask))
    }

    #[inline]
    fn outline(&mut self, terms: &Held<'_>, term: &Term, depth: u32) -> Option<(u64, u64)> {
        let (a, b, binds, tag) = match term.node {
            Node::App(f, x) => (f, x, 0, 0),
            Node::Lam(ty, body) => (ty, body, 1, LAMBDA),
            Node::Pi(ty, body) => (ty, body, 1, PI),
            Node::Proj { name, idx, value } if idx < PROJECTIONS => {
                let (first, _) = self.child(terms, value, depth)?;
                return Some((pair(first, name.0), LAMBDA | PI | u64::from(idx)));
            }
            _ => return None,
        };
        let (first, left) = self.child(terms, a, depth)?;
        let (second, right) = self.child(terms, b, depth)?;
        let marks = ranks(term.mask, left, right.wrapping_shr(binds));
        Some((pair(first, second), marks | tag))
    }

    pub fn note(&mut self, terms: &Held<'_>, range: Range<usize>) {
        self.enabled = true;
        self.near.clear();
        self.outlines.clear();
        self.far.clear();
        self.slots.clear();
        self.start = range.start;
        let size = range.len().saturating_mul(2).next_power_of_two();
        self.slots.resize(size, 0);
        self.near.reserve(range.len());
        self.outlines.reserve(range.len());
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        for (id, term) in (start..).zip(terms.range(range)) {
            let entry = match term.node {
                Node::BVar(_) => VARIABLE,
                _ if term.closed() || term.mask & FAR != 0 => id,
                _ => match self.find(terms, id, term, DEPTH) {
                    None => id,
                    Some(first) => {
                        let at = index(first).wrapping_sub(self.start);
                        if let Some(entry) = self.near.get_mut(at) {
                            *entry |= u64::from(COPIED);
                        }
                        first | COPIED
                    }
                },
            };
            self.near.push(pair(term.mask, entry));
            if self.outlines.len() < self.near.len() {
                self.outlines.push(UNKNOWN);
            }
        }
    }

    #[inline]
    fn outline_of(&mut self, terms: &Held<'_>, id: u32) -> Option<(u64, u64)> {
        let at = index(id).wrapping_sub(self.start);
        match self.outlines.get(at) {
            Some(&outline) if outline != UNKNOWN => Some(outline),
            _ => self.outline(terms, terms.get(index(id))?, 0),
        }
    }

    fn find(&mut self, terms: &Held<'_>, id: u32, term: &Term, depth: u32) -> Option<u32> {
        let outline = self.outline(terms, term, depth)?;
        let hash = hash2(outline.0, outline.1);
        let slot = index(hash) & self.slots.len().wrapping_sub(1);
        let (tag, known) = split(*self.slots.get(slot)?);
        if tag == hash
            && known != 0
            && known != id
            && self.outline_of(terms, known) == Some(outline)
        {
            return Some(known);
        }
        *self.slots.get_mut(slot)? = pair(hash, id);
        if index(id).wrapping_sub(self.start) == self.outlines.len() {
            self.outlines.push(outline);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::ranks;
    use crate::nbe::table::pair;

    fn squeezed(all: u32, own: u32) -> u32 {
        let used = (0..31).filter(|at| all >> at & 1 != 0);
        let marked = used.enumerate().filter(|(_, at)| own >> at & 1 != 0);
        marked.fold(0, |found, (rank, _)| found | 1 << rank)
    }

    #[test]
    fn ranks_drop_exactly_the_unused_variables() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state >> 33).unwrap_or(0)
        };
        let (mut whole, mut mixed) = (0, 0);
        for _ in 0..100_000 {
            let all = (next() & next() & if next() & 1 == 0 { 0xff } else { u32::MAX }).max(1);
            let part = next();
            let (left, right) = match next() & 7 {
                0 => (all, 0),
                1 => (0, all),
                2 => (all, all),
                3 => (all, all & part),
                4 => (all & part, all),
                _ => (all & part, all & (!part | next())),
            };
            let simple = [left, right].iter().all(|&own| own == 0 || own == all);
            *if simple { &mut whole } else { &mut mixed } += 1;
            let wanted = pair(squeezed(all, left), squeezed(all, right));
            assert_eq!(
                ranks(all, left, right),
                wanted,
                "{all:b} {left:b} {right:b}"
            );
        }
        assert!(whole > 10_000 && mixed > 10_000, "{whole} {mixed}");
    }
}
