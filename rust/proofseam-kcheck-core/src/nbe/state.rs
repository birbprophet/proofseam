use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Range;

use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::nat::Nat;

use super::constant::{Constant, Inductive, Kind, Recursor};
use super::fail::{Code, Fail, Res};
use super::library::{Certified, Draft, Library, Meter, Own};
use super::quote::QuoteMap;
use super::recall::{Found, Key, Recall};
use super::table::{Memo, Paged, index, stacked, widen};
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{self, Cell, EPOCH, Heap, Val};
use super::words::Word;

const MEMO_LIMIT: usize = 1 << 17;
const SIDE_CAP: usize = EPOCH << 1;
const SIDE_LEAST: usize = 1 << 8;
const RECENT: usize = 16;
pub(super) const STRIDE_BITS: u32 = 3;
const MOST_SPARED: usize = 1 << 13;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    Cheap,
    Core,
    Full,
}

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
    fn fit(&mut self, terms: usize) {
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

    fn clear(&mut self) {
        self.base.clear();
        self.scratch.clear();
    }
}

#[derive(Clone, Debug)]
pub(super) struct Caches {
    switches: Switches,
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
    pending: Option<Vec<(Side, Val)>>,
}

impl Caches {
    const fn new(on: Switches) -> Self {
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

    fn tables_size(&self) -> usize {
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

    fn clear(&mut self) {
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

pub(super) struct Spare {
    heap: value::Spare,
    caches: Caches,
    fixed: Fixed,
    own: Own,
    args: Vec<Val>,
    trail: Vec<Val>,
    spine: Vec<TermId>,
    list_buffer: Vec<LevelId>,
    quote_map: QuoteMap,
    import_cache: QuoteMap,
}

impl Spare {
    fn new(on: Switches) -> Self {
        Self {
            heap: value::Spare::default(),
            caches: Caches::new(on),
            fixed: Fixed::default(),
            own: Own::default(),
            args: Vec::new(),
            trail: Vec::new(),
            spine: Vec::new(),
            list_buffer: Vec::new(),
            quote_map: QuoteMap::new(MEMO_LIMIT),
            import_cache: QuoteMap::new(MEMO_LIMIT),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Wear {
    Fresh,
    Opened,
    Used,
}

pub struct Core<'a> {
    wear: Wear,
    pub(super) heap: Heap<'a>,
    pub(super) levels: LevelArena,
    pub(super) caches: Caches,
    pub(super) fixed: Fixed,
    pub(super) library: &'a Library,
    pub(super) names: &'a NameTable,
    pub(super) tables: &'a Tables,
    pub(super) own: Own,
    pub(super) visible: usize,
    pub(super) certified: Certified,
    pub(super) args: Vec<Val>,
    pub(super) trail: Vec<Val>,
    pub(super) spine: Vec<TermId>,
    pub(super) fault: u32,
    pub(super) var_types: BTreeMap<u32, TermId>,
    pub(super) limits: Limits,
    pub(super) v320: bool,
    pub(super) steps: u64,
    pub(super) ceiling: u64,
    pub(super) wasted: u64,
    pub(super) depth: u32,
    pub(super) retreats: u32,
    pub(super) fresh_level: u32,
    pub(super) persist: bool,
    pub(super) list_buffer: Vec<LevelId>,
    pub(super) quote_map: QuoteMap,
    pub(super) import_cache: QuoteMap,
}

impl<'a> Core<'a> {
    pub(super) fn new(
        tables: &'a Tables,
        library: &'a Library,
        limits: Limits,
        on: Switches,
        v320: bool,
        spare: Option<Box<Spare>>,
    ) -> Self {
        let spare = match spare {
            Some(spare) if spare.caches.switches == on => spare,
            _ => Box::new(Spare::new(on)),
        };
        let (nodes, terms) = (limits.max_nodes, &tables.terms);
        let mut core = Self {
            wear: Wear::Fresh,
            heap: Heap::over(terms, nodes, on.has(5), on.has(8), spare.heap),
            levels: tables.levels.clone(),
            caches: spare.caches,
            fixed: spare.fixed,
            library,
            names: &tables.names,
            tables,
            own: spare.own,
            visible: 0,
            certified: library.certified_before(0),
            args: spare.args,
            trail: spare.trail,
            spine: spare.spine,
            fault: 0,
            var_types: BTreeMap::new(),
            limits,
            v320,
            steps: 0,
            ceiling: limits.max_steps,
            wasted: 0,
            depth: 0,
            retreats: 0,
            fresh_level: 0,
            persist: on.has(9),
            list_buffer: spare.list_buffer,
            quote_map: spare.quote_map,
            import_cache: spare.import_cache,
        };
        core.own.clear();
        core.forget_values();
        core.fixed.fit(terms.base_len());
        core
    }

    pub(super) fn retire(self) -> Option<Box<Spare>> {
        let size = self.heap.tables_size();
        let size = size.saturating_add(self.caches.tables_size());
        if self.caches.pending.is_some() || size > MOST_SPARED {
            return None;
        }
        Some(Box::new(Spare {
            heap: self.heap.retire(),
            caches: self.caches,
            fixed: self.fixed,
            own: self.own,
            args: self.args,
            trail: self.trail,
            spine: self.spine,
            list_buffer: self.list_buffer,
            quote_map: self.quote_map,
            import_cache: self.import_cache,
        }))
    }

    pub(super) fn renew(&mut self, terms: Range<usize>) {
        if self.wear != Wear::Fresh {
            self.reset();
            self.visible = 0;
            self.levels.clone_from(&self.tables.levels);
            self.heap.terms.forget();
            self.wear = Wear::Fresh;
        }
        if self.caches.enabled(10) {
            self.heap.terms.note_copies(terms);
        }
    }

    pub(super) fn look_back(&mut self, visible: usize) {
        let used = self.wear != Wear::Fresh;
        self.wear = if used { Wear::Used } else { Wear::Opened };
        self.own.clear();
        if used && visible < self.visible {
            self.reset();
        }
        self.visible = visible;
        if visible < self.certified.from || visible >= self.certified.until {
            let words = self.certified.words;
            self.certified = self.library.certified_before(visible);
            if used && self.certified.words != words {
                self.reset();
            }
        }
    }

    pub(super) const fn draft(&mut self) -> Draft<'_> {
        Draft {
            library: self.library,
            visible: self.visible,
            own: &mut self.own,
            source: &self.tables.terms,
            levels: &self.levels,
            meter: Meter {
                steps: &mut self.steps,
                ceiling: self.ceiling,
            },
        }
    }

    pub(super) fn word(&self, word: Word) -> NameId {
        self.library.word(word)
    }

    pub(super) fn is(&self, name: NameId, word: Word) -> bool {
        self.word(word) == name
    }

    pub(super) const fn certified(&self, word: Word) -> bool {
        self.certified.words.wrapping_shr(word.at()) & 1 != 0
    }

    #[inline]
    pub(super) fn constant(&self, name: NameId) -> Option<&Constant> {
        match self.library.place(name) {
            Some(at) if at < self.visible => self.library.constants.get(at),
            _ => self.own.constant(name),
        }
    }

    pub(super) fn require_declared(&self, word: Word) -> Res<NameId> {
        let name = self.word(word);
        let known = self.library.place(name);
        if known.is_some_and(|at| at < self.visible) {
            Ok(name)
        } else {
            Err(Fail::Unknown(name).into())
        }
    }

    pub(super) fn inductive(&self, name: NameId) -> Option<&Inductive> {
        let Kind::Inductive(at) = self.constant(name)?.kind else {
            return None;
        };
        stacked(&self.library.inductives, &self.own.inductives, index(at))
    }

    #[inline]
    pub(super) fn recursor(&self, at: u32) -> Option<&Recursor> {
        stacked(&self.library.recursors, &self.own.recursors, index(at))
    }

    pub(super) fn params(&self, id: u32) -> Res<&[NameId]> {
        self.library.params(id)
    }

    pub(super) fn root(&mut self, params: u32, levels: u32) -> Res<u32> {
        self.params(params)?;
        self.heap.root(params, levels)
    }

    pub(super) fn begin(&mut self) {
        let used = core::mem::replace(&mut self.wear, Wear::Used) == Wear::Used;
        let kept = self.persist && self.heap.size() <= EPOCH;
        if used && !kept {
            self.reset();
        }
    }

    #[inline]
    pub(super) const fn tick(&mut self) -> Res<()> {
        self.spend(1)
    }

    #[inline]
    pub(super) const fn spend(&mut self, cost: u64) -> Res<()> {
        let Some(steps) = self.steps.checked_add(cost) else {
            return Err(Code::STEPS);
        };
        self.steps = steps;
        if self.steps <= self.ceiling {
            return Ok(());
        }
        Err(self.spent())
    }

    #[inline]
    pub(super) fn pay(&mut self, count: usize) -> Res<()> {
        self.spend(u64::try_from(count).unwrap_or(u64::MAX))
    }

    #[inline]
    pub(super) fn walk(&mut self, count: usize) -> Res<()> {
        self.pay(count.wrapping_shr(STRIDE_BITS))
    }

    #[inline]
    pub(super) const fn stride(&mut self, done: usize) -> Res<()> {
        if done.trailing_zeros() >= STRIDE_BITS {
            return self.tick();
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    const fn spent(&self) -> Code {
        if self.steps > self.limits.max_steps {
            Code::STEPS
        } else {
            Code::BUDGET
        }
    }

    pub(super) fn attempt<T>(
        &mut self,
        budget: u64,
        f: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<Option<T>> {
        let (outer, depth) = (self.ceiling, self.depth);
        let (args, spine, vars) = (self.args.len(), self.spine.len(), self.heap.vars_len());
        self.ceiling = outer.min(self.steps.saturating_add(budget));
        let result = f(self);
        self.ceiling = outer;
        match result {
            Err(Code::BUDGET | Code::DEPTH) if self.steps <= outer => {
                self.depth = depth;
                self.args.truncate(args);
                self.spine.truncate(spine);
                self.heap.vars.truncate(vars);
                Ok(None)
            }
            other => other.map(Some),
        }
    }

    #[inline]
    pub(super) const fn enter(&mut self) -> Res<()> {
        if self.depth >= self.limits.max_depth {
            return Err(Code::DEPTH);
        }
        self.depth = self.depth.wrapping_add(1);
        Ok(())
    }

    #[inline]
    pub(super) const fn leave(&mut self) {
        self.depth = self.depth.wrapping_sub(1);
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.heap.terms.node(id)
    }

    pub(super) fn make(&mut self, node: Node) -> Res<TermId> {
        self.heap.terms.make(&self.levels, node)
    }

    pub(super) fn reset(&mut self) {
        self.forget_values();
        self.fixed.clear();
        self.heap.clear();
    }

    fn forget_values(&mut self) {
        self.caches.clear();
        self.quote_map.clear();
        self.import_cache.clear();
        self.args.clear();
        self.trail.clear();
        self.spine.clear();
        self.var_types.clear();
        self.depth = 0;
    }

    pub(super) fn sort(&mut self, level: LevelId) -> Res<Val> {
        if self.levels.get(level).is_none() {
            return Err(Fail::Invalid.into());
        }
        self.heap.make(Cell::Sort(level))
    }

    pub(super) fn named(&mut self, word: Word) -> Res<Val> {
        let name = self.word(word);
        self.heap.make(Cell::Const { name, levels: 0 })
    }

    pub(super) fn levels_equal(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let equal = self.levels.is_equiv(a, b);
        if self.levels.exhausted() {
            return Err(Code::STEPS);
        }
        Ok(equal)
    }

    pub(super) fn level_zero(&mut self, level: LevelId) -> Res<bool> {
        if self.levels.is_nonzero(level) {
            return Ok(false);
        }
        self.levels_equal(level, self.levels.zero())
    }

    pub(super) fn level_leq(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        let below = self.levels.leq(a, b);
        if self.levels.exhausted() {
            return Err(Code::STEPS);
        }
        Ok(below)
    }

    pub(super) fn lists_equal(&mut self, a: u32, b: u32) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let len = self.heap.terms.levels(a).len();
        if len != self.heap.terms.levels(b).len() {
            return Ok(false);
        }
        for at in 0..len {
            let left = *self.heap.terms.levels(a).get(at).ok_or(Fail::Invalid)?;
            let right = *self.heap.terms.levels(b).get(at).ok_or(Fail::Invalid)?;
            if !self.levels_equal(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
