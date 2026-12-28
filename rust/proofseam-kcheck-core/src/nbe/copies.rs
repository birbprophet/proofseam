use alloc::vec::Vec;
use core::ops::Range;

use super::table::{FarMap, Kept, OutlineTable, index, pair, ranks, split};
use super::term::{Base, Node, TermId};

const FAR: u32 = 1 << 31;
const LAMBDA: u64 = 1 << 63;
const PI: u64 = 1 << 31;
const VARIABLE: u32 = COPIED - 1;
const PROJECTIONS: u32 = 1 << 30;
const COPIED: u32 = 1 << 31;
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
const fn skippable(node: Node, mask: u32) -> bool {
    mask == 0
        || mask & FAR != 0
        || matches!(node, Node::Let(..))
        || matches!(node, Node::Proj { idx, .. } if idx >= PROJECTIONS)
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
    pub fn first_known(&mut self, terms: &Base, term: TermId) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = split(entry).1 & !COPIED;
            return TermId(if first == VARIABLE { term.0 } else { first });
        }
        if !self.enabled {
            return term;
        }
        if let Some(first) = self.far.get(term.0) {
            return TermId(first);
        }
        TermId(self.enter(terms, term.0))
    }

    #[inline(never)]
    fn enter(&mut self, terms: &Base, id: u32) -> u32 {
        let Some(row) = terms.row(id).filter(|&(node, mask)| !skippable(node, mask)) else {
            return id;
        };
        if index(id) < self.start {
            self.distant::<false>(terms, id, row, DEPTH)
        } else {
            self.distant::<true>(terms, id, row, DEPTH)
        }
    }

    fn distant<const NEAR: bool>(
        &mut self,
        terms: &Base,
        id: u32,
        (node, mask): (Node, u32),
        depth: u32,
    ) -> u32 {
        let Some(depth) = depth.checked_sub(1) else {
            return self.far.get(id).unwrap_or(id);
        };
        let at = match self.far.claim(id) {
            Ok(first) => return first,
            Err(at) => at,
        };
        let Some(parts) = Parts::of(node) else {
            return id;
        };
        let other = if parts.single { parts.lhs } else { parts.rhs };
        let (Some(lhs), Some(rhs)) = (terms.row(parts.lhs.0), terms.row(other.0)) else {
            return id;
        };
        let first = self.distant_child::<NEAR>(terms, parts.lhs, lhs, depth);
        let second = if parts.single {
            0
        } else {
            self.distant_child::<NEAR>(terms, parts.rhs, rhs, depth)
        };
        let (head, tail) = parts.outline(mask, (first, lhs.1), (second, rhs.1));
        let Some(first) = self.slots.probe(id, head, tail) else {
            return id;
        };
        self.far.settle(at, id, first);
        first
    }

    #[inline]
    fn distant_child<const NEAR: bool>(
        &mut self,
        terms: &Base,
        at: TermId,
        row: (Node, u32),
        depth: u32,
    ) -> u32 {
        if NEAR && let Some(entry) = self.close(at) {
            return split(entry).1 & !COPIED;
        }
        if matches!(row.0, Node::BVar(_)) {
            VARIABLE
        } else if skippable(row.0, row.1) {
            at.0
        } else {
            self.distant::<NEAR>(terms, at.0, row, depth)
        }
    }

    #[inline]
    fn child(&mut self, terms: &Base, near: &[u64], start: u32, at: TermId) -> (u32, u32) {
        if let Some(&entry) = near.get(index(at.0.wrapping_sub(start))) {
            let (mask, first) = split(entry);
            return (first & !COPIED, mask);
        }
        let Some(row) = terms.row(at.0) else {
            return (at.0, FAR);
        };
        let first = self.distant_child::<false>(terms, at, row, DEPTH);
        (first, row.1)
    }

    #[inline(never)]
    pub fn note(&mut self, terms: &Base, range: Range<usize>, kept: Kept) {
        (self.enabled, self.start) = (true, range.start);
        self.near.clear();
        self.far.clear();
        self.slots.reset(range.len(), kept);
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        self.near.reserve(range.len().min(terms.len()));
        let mut near = core::mem::take(&mut self.near);
        for (id, (node, mask)) in terms.rows(range) {
            let entry = match Parts::of(node) {
                _ if matches!(node, Node::BVar(_)) => VARIABLE,
                Some(parts) if !skippable(node, mask) => {
                    let left = self.child(terms, &near, start, parts.lhs);
                    let right = if parts.single {
                        (0, 0)
                    } else {
                        self.child(terms, &near, start, parts.rhs)
                    };
                    let (head, tail) = parts.outline(mask, left, right);
                    self.slots.probe(id, head, tail).map_or(id, |first| {
                        if let Some(e) = near.get_mut(index(first.wrapping_sub(start))) {
                            *e |= u64::from(COPIED);
                        }
                        first | COPIED
                    })
                }
                _ => id,
            };
            near.push(pair(mask, entry));
        }
        self.near = near;
    }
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
    fn of(node: Node) -> Option<Self> {
        let (lhs, rhs, binds, tag) = match node {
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
    fn outline(self, mask: u32, left: (u32, u32), right: (u32, u32)) -> (u64, u64) {
        if self.single {
            return (pair(left.0, self.rhs.0), self.tag);
        }
        let marks = ranks(mask, left.1, right.1.wrapping_shr(self.binds));
        (pair(left.0, right.0), marks | self.tag)
    }
}

#[cfg(test)]
mod copies_test;
#[cfg(test)]
mod step_cliff_test;
