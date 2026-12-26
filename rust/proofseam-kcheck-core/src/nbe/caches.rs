use alloc::vec::Vec;

use super::recall::{Found, Key, Recall};
use super::table::{Memo, Paged, index, widen};
use super::term::TermId;
use super::value::{EPOCH, Val};
use crate::nat::Nat;

pub(super) const MEMO_LIMIT: usize = 1 << 17;
const SIDE_CAP: usize = EPOCH << 1;
const SIDE_LEAST: usize = 1 << 8;
const RECENT: usize = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Switches(pub u32);

impl Switches {
    pub const ALL: Self = Self(u32::MAX);
    pub const NONE: Self = Self(0);

    pub(super) const fn has(self, bit: u32) -> bool {
        self.0.wrapping_shr(bit) & 1 != 0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Side {
    Type,
    Cheap,
    Core,
    Full,
    Unfold,
    Method,
    Unit,
    Quote,
    Body,
}

impl Side {
    const ALL: [Self; 9] = [
        Self::Type,
        Self::Cheap,
        Self::Core,
        Self::Full,
        Self::Unfold,
        Self::Method,
        Self::Unit,
        Self::Quote,
        Self::Body,
    ];

    const fn at(self) -> usize {
        match self {
            Self::Type => 0,
            Self::Quote => 1,
            Self::Cheap => 3,
            Self::Core => 4,
            Self::Full => 5,
            Self::Unfold => 6,
            Self::Method => 7,
            Self::Unit => 2,
            Self::Body => 8,
        }
    }

    const fn bit(self) -> u32 {
        match self {
            Self::Type | Self::Body => 0,
            Self::Cheap | Self::Core => 1,
            Self::Full => 2,
            Self::Unfold | Self::Method => 3,
            Self::Unit => 6,
            Self::Quote => 7,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct Fixed {
    base: Paged,
    scratch: Vec<u32>,
}

impl Fixed {
    pub(super) fn fit(&mut self, terms: usize) {
        self.base.fit(terms);
        self.scratch.clear();
    }

    #[inline]
    pub(super) fn get(&self, term: TermId) -> Val {
        if let Some(known) = self.base.get(index(term.0)) {
            return Val(known);
        }
        self.outside(term)
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, term: TermId) -> Val {
        let known = term.scratch_index().and_then(|at| self.scratch.get(at));
        Val(known.copied().unwrap_or(0))
    }

    pub(super) fn set(&mut self, term: TermId, value: Val) {
        let Some(at) = term.scratch_index() else {
            self.base.set(index(term.0), value.0);
            return;
        };
        if self.scratch.len() <= at {
            self.scratch.resize(at.saturating_add(1), 0);
        }
        if let Some(slot) = self.scratch.get_mut(at) {
            *slot = value.0;
        }
    }

    pub(super) fn clear(&mut self) {
        self.base.clear();
        self.scratch.clear();
    }
}

#[derive(Clone, Debug)]
pub(super) struct Caches {
    pub(super) switches: Switches,
    sides: [Vec<u32>; 9],
    pub(super) conv: Memo,
    pub(super) fits: Memo,
    pub(super) levels: Memo,
    pub(super) lists: Memo,
    pub(super) rooted: Memo,
    recall: Recall,
    spare: (Memo, Memo),
    pub(super) stuck: Memo,
    recent: Vec<(Val, Nat)>,
    pub(super) pending: Option<Vec<(Side, Val)>>,
}

impl Caches {
    pub(super) const fn new(on: Switches) -> Self {
        Self {
            switches: on,
            sides: [const { Vec::new() }; 9],
            conv: Memo::new(MEMO_LIMIT, on.has(4)),
            fits: Memo::new(MEMO_LIMIT, on.has(0)),
            levels: Memo::new(MEMO_LIMIT, on.has(5)),
            lists: Memo::new(MEMO_LIMIT, on.has(5)),
            rooted: Memo::new(MEMO_LIMIT, on.has(7)),
            recall: Recall::new(),
            spare: (
                Memo::new(MEMO_LIMIT, on.has(4)),
                Memo::new(MEMO_LIMIT, on.has(0)),
            ),
            stuck: Memo::new(MEMO_LIMIT, on.has(2)),
            recent: Vec::new(),
            pending: None,
        }
    }

    pub(super) const fn enabled(&self, bit: u32) -> bool {
        self.switches.has(bit)
    }

    pub(super) fn tables_size(&self) -> usize {
        [
            &self.conv,
            &self.fits,
            &self.levels,
            &self.lists,
            &self.rooted,
            &self.stuck,
            &self.spare.0,
            &self.spare.1,
        ]
        .iter()
        .fold(0, |size, memo| size.saturating_add(memo.size()))
    }

    #[inline]
    pub(super) fn get(&self, side: Side, at: Val) -> Val {
        let known = self
            .sides
            .get(side.at())
            .and_then(|list| list.get(index(at.0)));
        Val(known.copied().unwrap_or(0))
    }

    #[inline]
    pub(super) fn set(&mut self, side: Side, at: Val, value: Val) {
        if !self.enabled(side.bit()) {
            return;
        }
        if let Some(pending) = &mut self.pending {
            pending.push((side, at));
        }
        self.write(side, at, value);
    }

    fn write(&mut self, side: Side, at: Val, value: Val) {
        let at = index(at.0);
        let Some(list) = self.sides.get_mut(side.at()) else {
            return;
        };
        if list.len() <= at {
            let len = at.saturating_add(1).saturating_add(at.wrapping_shr(1));
            widen(list, len.max(SIDE_LEAST));
        }
        if let Some(slot) = list.get_mut(at) {
            *slot = value.0;
        }
    }

    pub(super) fn clear(&mut self) {
        for side in Side::ALL {
            if let Some(list) = self.sides.get_mut(side.at()) {
                list.clear();
                if list.capacity() > SIDE_CAP {
                    list.shrink_to(SIDE_CAP);
                }
            }
        }
        self.forget_numbers();
        self.conv.clear();
        self.fits.clear();
        self.levels.clear();
        self.lists.clear();
        self.rooted.clear();
        self.recall.clear();
        self.spare.0.clear();
        self.spare.1.clear();
        if let Some(pending) = &mut self.pending {
            pending.clear();
        }
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> Vec<usize> {
        let memos = [
            &self.conv,
            &self.fits,
            &self.levels,
            &self.lists,
            &self.rooted,
            &self.stuck,
            &self.spare.0,
            &self.spare.1,
        ];
        let sides = self.sides.iter();
        let sides = sides.map(|side| side.iter().filter(|&&at| at != 0).count());
        let mut held: Vec<usize> = memos.iter().map(|memo| memo.held()).chain(sides).collect();
        held.extend([self.recent.len(), self.recall.held()]);
        held
    }

    #[inline]
    pub(super) fn recalled(&self, key: &Key) -> Found {
        self.recall.find(key)
    }

    #[inline]
    pub(super) fn recall(&mut self, key: &Key, value: Val, ty: Val) {
        let found = Found {
            value: if self.enabled(7) { value } else { Val::NONE },
            ty: if self.enabled(0) { ty } else { Val::NONE },
        };
        if (found.value, found.ty) != (Val::NONE, Val::NONE) {
            self.recall.store(key, found, self.pending.is_some());
        }
    }

    fn forget_numbers(&mut self) {
        self.stuck.empty();
        self.recent.clear();
    }

    pub(super) fn recent(&self, at: Val) -> Option<&Nat> {
        let mut found = self.recent.iter().rev();
        found.find(|(own, _)| *own == at).map(|(_, value)| value)
    }

    pub(super) fn remember(&mut self, at: Val, value: &Nat) {
        if !self.enabled(Side::Full.bit()) {
            return;
        }
        if self.recent.len() >= RECENT {
            self.recent.remove(0);
        }
        self.recent.push((at, value.clone()));
    }

    const fn swap_spare(&mut self) {
        core::mem::swap(&mut self.conv, &mut self.spare.0);
        core::mem::swap(&mut self.fits, &mut self.spare.1);
    }

    pub(super) fn begin_pending(&mut self) {
        self.pending = Some(Vec::new());
        self.swap_spare();
    }

    pub(super) fn end_pending(&mut self) {
        self.forget_numbers();
        for (side, at) in self.pending.take().unwrap_or_default() {
            self.write(side, at, Val::NONE);
        }
        self.recall.forget_noted();
        self.conv.empty();
        self.fits.empty();
        self.swap_spare();
    }
}
