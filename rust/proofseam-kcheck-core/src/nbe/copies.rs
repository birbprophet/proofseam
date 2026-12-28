use alloc::vec::Vec;
use core::ops::Range;

use super::table::{FarMap, Kept, OutlineTable, index, pair, ranks, split};
use super::term::{Node, Term, TermId};

const FAR: u32 = 1 << 31;
const LAMBDA: u64 = 1 << 63;
const PI: u64 = 1 << 31;
const VARIABLE: u32 = COPIED - 1;
const PROJECTIONS: u32 = 1 << 30;
const COPIED: u32 = 1 << 31;
const CROWDED: u32 = u32::MAX;
const DEPTH: u32 = 1 << 6;

#[derive(Clone, Debug, Default)]
pub struct Copies {
    enabled: bool,
    start: usize,
    near: Vec<u64>,
    far: FarMap,
    slots: OutlineTable,
}

#[inline]
const fn skippable(term: &Term) -> bool {
    term.closed()
        || term.mask & FAR != 0
        || matches!(term.node, Node::Let(..))
        || matches!(term.node, Node::Proj { idx, .. } if idx >= PROJECTIONS)
}

impl Copies {
    pub fn fit(&mut self, _terms: usize) {
        (self.enabled, self.start) = (false, 0);
        self.near.clear();
        self.near.shrink_to(1 << 17);
        self.far.empty();
        self.slots.clear();
    }

    #[inline]
    fn close(&self, term: TermId) -> Option<u64> {
        let at = index(term.0).wrapping_sub(self.start);
        self.near.get(at).copied()
    }

    #[must_use]
    #[inline]
    pub fn copied(&self, term: TermId) -> bool {
        self.close(term).is_some_and(|e| e & u64::from(COPIED) != 0)
    }

    #[inline]
    pub fn first_known(&mut self, terms: &[Term], term: TermId, info: &Term) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = split(entry).1 & !COPIED;
            return TermId(if first == VARIABLE { term.0 } else { first });
        }
        if !self.enabled || skippable(info) || index(term.0) >= terms.len() {
            return term;
        }
        if let Some(first) = self.far.get(term.0) {
            return TermId(first);
        }
        TermId(self.enter(terms, term.0, info))
    }

    #[inline(never)]
    fn enter(&mut self, terms: &[Term], id: u32, info: &Term) -> u32 {
        let Ok(start) = u32::try_from(self.start) else {
            return id;
        };
        let mut near = core::mem::take(&mut self.near);
        let own = &mut Own {
            near: &mut near,
            start,
        };
        let first = match (self.slots.kept(), id < start) {
            (Kept::Every, true) => self.distant::<true, false>(terms, own, id, info, DEPTH),
            (Kept::Every, false) => self.distant::<true, true>(terms, own, id, info, DEPTH),
            (Kept::Latest, _) => self.distant::<false, true>(terms, own, id, info, DEPTH),
        };
        self.near = near;
        first
    }

    fn distant<const EVERY: bool, const NEAR: bool>(
        &mut self,
        terms: &[Term],
        own: &mut Own<'_>,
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
        let left = self.distant_child::<EVERY, NEAR>(terms, own, parts.lhs, lhs, depth);
        let right = if parts.single {
            VARIABLE
        } else {
            self.distant_child::<EVERY, NEAR>(terms, own, parts.rhs, rhs, depth)
        };
        let found = Made {
            id,
            parts,
            left,
            right,
        };
        let Some(first) = self.find::<EVERY, false>(terms, own, info, &found) else {
            return id;
        };
        self.far.settle(at, id, first);
        first
    }

    #[inline]
    fn distant_child<const EVERY: bool, const NEAR: bool>(
        &mut self,
        terms: &[Term],
        own: &mut Own<'_>,
        at: TermId,
        term: &Term,
        depth: u32,
    ) -> u32 {
        if NEAR && let Some(first) = own.first(at) {
            return first;
        }
        if matches!(term.node, Node::BVar(_)) {
            VARIABLE
        } else if skippable(term) {
            at.0
        } else {
            self.distant::<EVERY, NEAR>(terms, own, at.0, term, depth)
        }
    }

    #[inline]
    fn child<const EVERY: bool>(&mut self, terms: &[Term], own: &mut Own<'_>, at: TermId) -> u32 {
        if let Some(first) = own.first(at) {
            return first;
        }
        let Some(term) = terms.get(index(at.0)) else {
            return at.0;
        };
        self.distant_child::<EVERY, false>(terms, own, at, term, DEPTH)
    }

    #[inline]
    fn find<const EVERY: bool, const OWN: bool>(
        &mut self,
        terms: &[Term],
        own: &mut Own<'_>,
        term: &Term,
        made: &Made,
    ) -> Option<u32> {
        if EVERY && let Some(slot) = own.slot(made.left, made.right) {
            let (head, first) = split(*slot);
            if head == 0 {
                *slot = pair(if OWN { made.id } else { CROWDED }, first);
                if OWN {
                    return None;
                }
            } else if head != CROWDED && self.same(terms, own, term, made, head) {
                return Some(head);
            }
        }
        let (head, tail) = made.parts.outline(terms, term, made.left, made.right)?;
        self.slots.probe(made.id, head, tail)
    }

    #[inline]
    fn same(
        &mut self,
        terms: &[Term],
        own: &mut Own<'_>,
        term: &Term,
        made: &Made,
        known: u32,
    ) -> bool {
        let Some(other) = terms.get(index(known)) else {
            return false;
        };
        if other.weight() != term.weight() {
            return false;
        }
        let (Some(theirs), ours) = (Parts::of(other), made.parts) else {
            return false;
        };
        if theirs.tag != ours.tag
            || theirs.lhs != ours.lhs && self.child::<true>(terms, own, theirs.lhs) != made.left
        {
            return false;
        }
        if theirs.rhs != ours.rhs
            && (ours.single || self.child::<true>(terms, own, theirs.rhs) != made.right)
        {
            return false;
        }
        match (ours.masks(terms), theirs.masks(terms)) {
            (Some(a), Some(b)) => {
                let (x, y) = (term.mask.trailing_zeros(), other.mask.trailing_zeros());
                let near = |mine: u32, their: u32| mine.wrapping_shr(x) == their.wrapping_shr(y);
                near(term.mask, other.mask) && near(a.0, b.0) && near(a.1, b.1)
                    || ranks(term.mask, a.0, a.1) == ranks(other.mask, b.0, b.1)
            }
            _ => false,
        }
    }

    #[inline(never)]
    pub fn note(&mut self, terms: &[Term], range: Range<usize>, kept: Kept) {
        match kept {
            Kept::Every => self.note_as::<true>(terms, range),
            Kept::Latest => self.note_as::<false>(terms, range),
        }
    }

    fn note_as<const EVERY: bool>(&mut self, terms: &[Term], range: Range<usize>) {
        (self.enabled, self.start) = (true, range.start);
        self.near.clear();
        self.far.clear();
        if EVERY {
            self.slots.reset(range.len().wrapping_shr(2), Kept::Every);
        } else {
            self.slots.reset(range.len(), Kept::Latest);
        }
        let list = terms.get(range).unwrap_or_default();
        self.near.reserve(list.len());
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        let mut near = core::mem::take(&mut self.near);
        for (id, term) in (start..).zip(list) {
            let own = &mut Own {
                near: &mut near,
                start,
            };
            let entry = match Parts::of(term) {
                Some(parts) if !skippable(term) => {
                    let left = self.child::<EVERY>(terms, own, parts.lhs);
                    let right = if parts.single {
                        VARIABLE
                    } else {
                        self.child::<EVERY>(terms, own, parts.rhs)
                    };
                    let made = Made {
                        id,
                        parts,
                        left,
                        right,
                    };
                    self.find::<EVERY, true>(terms, own, term, &made)
                        .map_or(id, |first| {
                            own.copy(first);
                            first | COPIED
                        })
                }
                None if matches!(term.node, Node::BVar(_)) => VARIABLE,
                _ => id,
            };
            near.push(u64::from(entry));
        }
        self.near = near;
    }
}

struct Own<'n> {
    near: &'n mut [u64],
    start: u32,
}

impl Own<'_> {
    #[inline]
    fn first(&self, at: TermId) -> Option<u32> {
        let entry = self.near.get(index(at.0.wrapping_sub(self.start)))?;
        Some(split(*entry).1 & !COPIED)
    }

    #[inline]
    fn slot(&mut self, left: u32, right: u32) -> Option<&mut u64> {
        let left = index(left.wrapping_sub(self.start));
        let at = if left < self.near.len() {
            left
        } else {
            index(right.wrapping_sub(self.start))
        };
        self.near.get_mut(at)
    }

    #[inline]
    fn copy(&mut self, first: u32) {
        if let Some(entry) = self.near.get_mut(index(first.wrapping_sub(self.start))) {
            *entry |= u64::from(COPIED);
        }
    }
}

struct Made {
    id: u32,
    parts: Parts,
    left: u32,
    right: u32,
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
        let (lhs, rhs, binds, tag) = match term.node {
            Node::App(f, x) => (f, x, 0, 0),
            Node::Lam(ty, body) => (ty, body, 1, LAMBDA),
            Node::Pi(ty, body) => (ty, body, 1, PI),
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
    fn masks(self, terms: &[Term]) -> Option<(u32, u32)> {
        let left = terms.get(index(self.lhs.0))?.mask;
        if self.single {
            return Some((left, 0));
        }
        let right = terms.get(index(self.rhs.0))?.mask;
        Some((left, right.wrapping_shr(self.binds)))
    }

    #[inline]
    fn outline(self, terms: &[Term], term: &Term, left: u32, right: u32) -> Option<(u64, u64)> {
        if self.single {
            return Some((pair(left, self.rhs.0), self.tag));
        }
        let (one, two) = self.masks(terms)?;
        Some((pair(left, right), ranks(term.mask, one, two) | self.tag))
    }
}

#[cfg(test)]
mod copies_test;
#[cfg(test)]
mod step_cliff_test;
