#[cfg(feature = "verify-caches")]
mod audit;
mod renaming;
mod settle;
mod slots;

use alloc::vec::Vec;

use self::settle::Queue;
use self::slots::Slots;
use super::super::table::index;
use super::super::term::{ASIDE, Base, Node, PENDING, QUEUED, Term, TermId};
use super::{Spread, lone};

#[derive(Clone, Debug, Default)]
pub struct Origins {
    spreads: Vec<u128>,
    singles: Vec<(u32, u32)>,
    slots: Slots,
    queue: Queue,
    broken: bool,
    sealed: bool,
}

#[cold]
#[inline(never)]
fn reserve<T>(buf: &mut Vec<T>) -> bool {
    buf.try_reserve(buf.len().max(1)).is_ok()
}

impl Origins {
    #[must_use]
    #[inline]
    pub const fn whole(&self) -> bool {
        self.sealed && !self.broken && self.queue.is_empty()
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn live(&self) -> bool {
        !self.broken
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn full(&self) -> bool {
        self.queue.full()
    }

    #[must_use]
    #[inline]
    pub fn first(&self, term: TermId, info: &Term) -> TermId {
        if info.projects() && info.copied() {
            return TermId(self.single(term.0));
        }
        TermId(info.first(term.0))
    }

    #[inline]
    fn aside(&self, id: u32) -> Option<usize> {
        self.singles.binary_search_by_key(&id, |&(own, _)| own).ok()
    }

    #[inline(never)]
    fn single(&self, id: u32) -> u32 {
        let known = self.aside(id).and_then(|at| self.singles.get(at));
        known.map_or(id, |&(_, own)| if own & PENDING == 0 { own } else { id })
    }

    #[must_use]
    #[inline(never)]
    pub fn spread(&self, base: &Base, term: TermId) -> Option<Spread> {
        let own = base.far_index(term.0)?;
        let &mask = self.spreads.get(own).filter(|&&mask| mask != 0)?;
        let at = u32::try_from(own.checked_add(1)?).ok()?;
        Some(Spread { at, mask })
    }

    #[must_use]
    #[inline]
    pub fn spread_at(&self, at: u32) -> u128 {
        let own = index(at).wrapping_sub(1);
        self.spreads.get(own).copied().unwrap_or(0)
    }

    #[inline]
    fn uses(&self, base: &Base, at: TermId, info: &Term) -> Option<u128> {
        if info.uses_far() {
            self.spread(base, at).map(|own| own.mask)
        } else {
            Some(u128::from(info.mask))
        }
    }

    #[inline]
    pub(in crate::nbe) fn lead(&mut self, at: u32, term: &mut Term) -> u32 {
        if let Node::App(..) = term.node() {
            return Term::rank_in(term.waiting());
        }
        if term.closed() {
            return 0;
        }
        self.operand(at, term).wrapping_add(1)
    }

    #[inline]
    pub(in crate::nbe) fn operand(&mut self, at: u32, term: &mut Term) -> u32 {
        let state = term.waiting();
        if !Term::is_pending(state) {
            return if state == ASIDE {
                self.operand_aside(at)
            } else {
                0
            };
        }
        let rank = Term::rank_in(state);
        if state & QUEUED == 0 {
            if !self.queue.push(at, rank) {
                self.give_up();
            }
            term.assign(state | QUEUED);
        }
        rank
    }

    #[cold]
    #[inline(never)]
    fn operand_aside(&mut self, at: u32) -> u32 {
        let found = self.aside(at);
        let Some((_, own)) = found.and_then(|own| self.singles.get_mut(own)) else {
            return 0;
        };
        let state = *own;
        let rank = Term::rank_in(state);
        if Term::is_pending(state) && state & QUEUED == 0 {
            *own = state | QUEUED;
            if !self.queue.push(at, rank) {
                self.give_up();
            }
        }
        rank
    }

    #[inline(never)]
    pub(in crate::nbe) fn list(&mut self, base: &Base, id: u32) {
        let Some(term) = base.get(id) else {
            return;
        };
        if self.broken || !term.uses_far() {
            return;
        }
        let mask = self.far_uses(base, term).unwrap_or(0);
        self.keep_spread(mask);
    }

    #[inline]
    pub(in crate::nbe) fn spread_over(
        &mut self,
        left: (Option<usize>, u32),
        right: (Option<usize>, u32),
        binds: u32,
    ) {
        if self.broken {
            return;
        }
        let uses = |(far, mask): (Option<usize>, u32)| match far {
            Some(own) => self.spreads.get(own).copied().filter(|&mask| mask != 0),
            None => Some(u128::from(mask)),
        };
        let whole = uses(left).zip(uses(right));
        let mask = whole.map_or(0, |(left, right)| left | right.wrapping_shr(binds));
        self.keep_spread(mask);
    }

    #[inline]
    fn keep_spread(&mut self, mask: u128) {
        if self.spreads.len() == self.spreads.capacity() && !reserve(&mut self.spreads) {
            self.give_up();
            return;
        }
        self.spreads.push(mask);
    }

    pub(in crate::nbe) fn set_aside(&mut self, id: u32, rank: u32) {
        if self.broken {
            return;
        }
        if self.singles.len() == self.singles.capacity() && !reserve(&mut self.singles) {
            self.give_up();
            return;
        }
        self.singles.push((id, PENDING | rank));
    }

    fn far_uses(&self, base: &Base, term: &Term) -> Option<u128> {
        let uses = |at: TermId| self.uses(base, at, base.get(at.0)?);
        Some(match term.node() {
            Node::BVar(idx) => lone(idx),
            Node::App(f, x, _) => uses(f)? | uses(x)?,
            Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => {
                uses(ty)? | uses(body)?.wrapping_shr(1)
            }
            Node::Let(ty, value, body) => uses(ty)? | uses(value)? | uses(body)?.wrapping_shr(1),
            Node::Proj { value, .. } => uses(value)?,
            _ => return None,
        })
    }

    #[cold]
    #[inline(never)]
    pub(in crate::nbe) fn give_up(&mut self) {
        *self = Self {
            queue: Queue::shut(),
            broken: true,
            ..Self::default()
        };
    }

    pub(in crate::nbe) fn seal(&mut self) {
        (self.slots, self.queue) = (Slots::default(), Queue::default());
        self.singles
            .retain(|&(id, first)| first != id && first & PENDING == 0);
        self.sealed = true;
    }
}

#[cfg(test)]
#[path = "origins_test.rs"]
mod origins_test;
