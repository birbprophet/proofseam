use alloc::vec;
use alloc::vec::Vec;

use super::table::{hash2, index, pair, split};
use super::term::{Node, Term, TermId};

const START: usize = 1 << 12;
const MOST: usize = 1 << 24;
const FAR: u32 = 1 << 31;
const LAMBDA: u64 = 1 << 63;
const PI: u64 = 1 << 31;
const NONE: u32 = u32::MAX;
const PROJECTIONS: u32 = 1 << 30;

#[derive(Clone, Debug)]
pub(super) struct Copies {
    first: Vec<u32>,
    slots: Vec<u64>,
    variable: u32,
}

impl Default for Copies {
    fn default() -> Self {
        Self {
            first: Vec::new(),
            slots: Vec::new(),
            variable: NONE,
        }
    }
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
    #[inline]
    pub(super) fn first(&self, term: TermId) -> TermId {
        self.first
            .get(index(term.0))
            .map_or(term, |&first| TermId(first))
    }

    pub(super) const fn len(&self) -> usize {
        self.first.len()
    }

    #[inline]
    fn outline(&self, terms: &[Term], term: &Term) -> Option<(u64, u64)> {
        let mask = |at: TermId| terms.get(index(at.0)).map(|term| term.mask);
        let first = |at: TermId| self.first.get(index(at.0)).copied();
        let (a, b, binds, tag) = match term.node {
            Node::App(f, x) => (f, x, 0, 0),
            Node::Lam(ty, body) => (ty, body, 1, LAMBDA),
            Node::Pi(ty, body) => (ty, body, 1, PI),
            Node::Proj { name, idx, value } if idx < PROJECTIONS => {
                return Some((pair(first(value)?, name.0), LAMBDA | PI | u64::from(idx)));
            }
            _ => return None,
        };
        let marks = ranks(term.mask, mask(a)?, mask(b)?.wrapping_shr(binds));
        Some((pair(first(a)?, first(b)?), marks | tag))
    }

    pub(super) fn note(&mut self, terms: &mut [Term]) -> Option<()> {
        self.first.reserve(terms.len().saturating_sub(self.len()));
        for at in self.first.len()..terms.len() {
            let id = u32::try_from(at).ok()?;
            let term = terms.get(at)?;
            let first = if term.closed() || term.mask & FAR != 0 {
                id
            } else {
                self.find(terms, id, term)?
            };
            if first != id {
                for copy in [first, id] {
                    terms.get_mut(index(copy))?.share();
                }
            }
            self.first.push(first);
        }
        Some(())
    }

    fn find(&mut self, terms: &[Term], id: u32, term: &Term) -> Option<u32> {
        if let Node::BVar(_) = term.node {
            if self.variable == NONE {
                self.variable = id;
            }
            return Some(self.variable);
        }
        let Some(outline) = self.outline(terms, term) else {
            return Some(id);
        };
        if self.first.len() >= self.slots.len() && self.slots.len() < MOST {
            self.grow();
        }
        let hash = hash2(outline.0, outline.1);
        let slot = index(hash) & self.slots.len().wrapping_sub(1);
        let (tag, known) = split(*self.slots.get(slot)?);
        if tag == hash && known != 0 {
            let known = known.wrapping_sub(1);
            if self.outline(terms, terms.get(index(known))?) == Some(outline) {
                return Some(known);
            }
        }
        *self.slots.get_mut(slot)? = pair(hash, id.wrapping_add(1));
        Some(id)
    }

    #[cold]
    fn grow(&mut self) {
        let size = self.slots.len().wrapping_mul(2).max(START);
        let old = core::mem::replace(&mut self.slots, vec![0; size]);
        for entry in old {
            let at = index(split(entry).0) & size.wrapping_sub(1);
            if entry != 0
                && let Some(slot) = self.slots.get_mut(at)
            {
                *slot = entry;
            }
        }
    }
}
