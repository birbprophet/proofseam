use alloc::vec::Vec;
use core::ops::Range;

use super::table::{Paged, hash2, index, pair, split};
use super::term::{Node, Term, TermId};

const FAR: u32 = 1 << 31;
const LAMBDA: u64 = 1 << 63;
const PI: u64 = 1 << 31;
const VARIABLE: u32 = u32::MAX;
const PROJECTIONS: u32 = 1 << 30;
const COPIED: u32 = 1 << 31;
const DEPTH: u32 = 1 << 6;

#[derive(Clone, Debug)]
pub struct Copies {
    enabled: bool,
    start: usize,
    near: Vec<u32>,
    far: Paged,
    slots: Vec<u64>,
}

#[inline]
fn ranks(all: u32, left: u32, right: u32) -> u64 {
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
    #[must_use]
    pub fn new(terms: usize) -> Self {
        Self {
            enabled: false,
            start: 0,
            near: Vec::new(),
            far: Paged::new(terms),
            slots: Vec::new(),
        }
    }

    #[inline]
    fn close(&self, term: TermId) -> Option<u32> {
        let at = index(term.0).wrapping_sub(self.start);
        self.near.get(at).copied()
    }

    #[must_use]
    #[inline]
    pub fn copied(&self, term: TermId) -> bool {
        self.close(term).is_some_and(|entry| entry & COPIED != 0)
    }

    #[inline]
    pub fn first(&mut self, terms: &[Term], term: TermId) -> TermId {
        if let Some(entry) = self.close(term) {
            return TermId(entry & !COPIED);
        }
        TermId(self.distant(terms, term, DEPTH))
    }

    fn distant(&mut self, terms: &[Term], term: TermId, depth: u32) -> u32 {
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
    fn child(&mut self, terms: &[Term], at: TermId, depth: u32) -> Option<(u32, u32)> {
        let term = terms.get(index(at.0))?;
        let first = if matches!(term.node, Node::BVar(_)) {
            VARIABLE
        } else if let Some(entry) = self.close(at) {
            entry & !COPIED
        } else {
            self.distant(terms, at, depth)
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
        let marks = ranks(term.mask, left, right.wrapping_shr(binds));
        Some((pair(first, second), marks | tag))
    }

    pub fn note(&mut self, terms: &[Term], range: Range<usize>) {
        self.enabled = true;
        self.near.clear();
        self.far.clear();
        self.slots.clear();
        self.start = range.start;
        let size = range.len().saturating_mul(2).next_power_of_two();
        self.slots.resize(size, 0);
        for (at, term) in terms.iter().enumerate().take(range.end).skip(range.start) {
            let Ok(id) = u32::try_from(at) else {
                return;
            };
            let open = !term.closed() && term.mask & FAR == 0;
            let first = open.then(|| self.find(terms, id, term, DEPTH)).flatten();
            if let Some(first) = first {
                let at = index(first).wrapping_sub(self.start);
                if let Some(entry) = self.near.get_mut(at) {
                    *entry |= COPIED;
                }
                self.near.push(first | COPIED);
            } else {
                self.near.push(id);
            }
        }
    }

    fn find(&mut self, terms: &[Term], id: u32, term: &Term, depth: u32) -> Option<u32> {
        let outline = self.outline(terms, term, depth)?;
        let hash = hash2(outline.0, outline.1);
        let slot = index(hash) & self.slots.len().wrapping_sub(1);
        let (tag, known) = split(*self.slots.get(slot)?);
        if tag == hash
            && known != 0
            && known != id
            && self.outline(terms, terms.get(index(known))?, 0) == Some(outline)
        {
            return Some(known);
        }
        *self.slots.get_mut(slot)? = pair(hash, id);
        None
    }
}
