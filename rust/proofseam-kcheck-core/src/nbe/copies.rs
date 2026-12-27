use alloc::vec::Vec;
use core::ops::Range;

use super::table::{FarMap, OutlineTable, index, pair, ranks, split};
use super::term::{Node, Term, TermId};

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
const fn skippable(term: &Term) -> bool {
    if term.closed() || term.mask & FAR != 0 {
        return true;
    }
    match term.node {
        Node::Let(..) => true,
        Node::Proj { idx, .. } => idx >= PROJECTIONS,
        _ => false,
    }
}

impl Copies {
    pub fn fit(&mut self, _terms: usize) {
        (self.enabled, self.start) = (false, 0);
        self.near.clear();
        self.near.shrink_to(1 << 17);
        self.far.clear();
        self.slots.clear();
    }

    #[inline]
    fn close(&self, term: TermId) -> Option<u64> {
        self.near
            .get(index(term.0).wrapping_sub(self.start))
            .copied()
    }

    #[must_use]
    #[inline]
    pub fn copied(&self, term: TermId) -> bool {
        self.close(term).is_some_and(|e| e & u64::from(COPIED) != 0)
    }

    #[inline]
    pub fn first(&mut self, terms: &[Term], term: TermId) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = split(entry).1 & !COPIED;
            return TermId(if first == VARIABLE { term.0 } else { first });
        }
        if !self.enabled {
            return term;
        }
        TermId(self.distant(terms, term, DEPTH))
    }

    #[inline]
    fn distant(&mut self, terms: &[Term], term: TermId, depth: u32) -> u32 {
        match terms.get(index(term.0)) {
            Some(info) if !skippable(info) => self.distant_with(terms, term.0, info, depth),
            _ => term.0,
        }
    }

    fn distant_with(&mut self, terms: &[Term], id: u32, info: &Term, depth: u32) -> u32 {
        if let Some(known) = self.far.get(id) {
            return known;
        }
        if depth == 0 {
            return id;
        }
        let first = self
            .find(terms, id, info, depth.wrapping_sub(1))
            .unwrap_or(id);
        self.far.set(id, first);
        first
    }

    #[inline]
    fn child(&mut self, terms: &[Term], at: TermId, depth: u32) -> Option<(u32, u32)> {
        if let Some(entry) = self.close(at) {
            let (mask, first) = split(entry);
            return Some((first & !COPIED, mask));
        }
        let term = terms.get(index(at.0))?;
        let first = if matches!(term.node, Node::BVar(_)) {
            VARIABLE
        } else if !self.enabled || skippable(term) {
            at.0
        } else {
            self.distant_with(terms, at.0, term, depth)
        };
        Some((first, term.mask))
    }

    #[inline]
    fn outline(&mut self, terms: &[Term], term: &Term, depth: u32) -> Option<(u64, u64)> {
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
        Some((
            pair(first, second),
            ranks(term.mask, left, right.wrapping_shr(binds)) | tag,
        ))
    }

    pub fn note(&mut self, terms: &[Term], range: Range<usize>) {
        self.enabled = true;
        self.near.clear();
        self.far.clear();
        self.start = range.start;
        self.slots.reset(range.len());
        let own = terms.get(range).unwrap_or_default();
        self.near.reserve(own.len());
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        for (id, term) in (start..).zip(own) {
            let entry = match term.node {
                Node::BVar(_) => VARIABLE,
                _ if skippable(term) => id,
                _ => match self.find(terms, id, term, DEPTH) {
                    None => id,
                    Some(first) => {
                        if let Some(e) = self.near.get_mut(index(first).wrapping_sub(self.start)) {
                            *e |= u64::from(COPIED);
                        }
                        first | COPIED
                    }
                },
            };
            self.near.push(pair(term.mask, entry));
        }
    }

    fn find(&mut self, terms: &[Term], id: u32, term: &Term, depth: u32) -> Option<u32> {
        let (head, tail) = self.outline(terms, term, depth)?;
        self.slots.probe(id, head, tail)
    }
}

#[cfg(test)]
mod copies_test;
