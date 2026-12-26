use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Range;

use crate::level::{LevelArena, LevelId, NameId};
use crate::limits::Limits;

use super::caches::{Caches, Fixed, MEMO_LIMIT, Switches};
use super::constant::{Constant, Inductive, Kind, Recursor};
use super::fail::{Code, Fail, Res};
use super::library::{Certified, Draft, Library, Meter, Own};
use super::quote::QuoteMap;
use super::table::index;
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{self, Cell, EPOCH, Heap, Val};
use super::words::Word;

pub(super) const STRIDE_BITS: u32 = 3;
const MOST_SPARED: usize = 1 << 13;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    Cheap,
    Core,
    Full,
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
    pub(super) kept: usize,
    pub(super) heap: Heap<'a>,
    pub(super) levels: LevelArena,
    pub(super) caches: Caches,
    pub(super) fixed: Fixed,
    pub(super) library: &'a Library,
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
            kept: EPOCH,
            heap: Heap::over(terms, nodes, on.has(5), on.has(8), spare.heap),
            levels: tables.levels.clone(),
            caches: spare.caches,
            fixed: spare.fixed,
            library,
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
        if size > MOST_SPARED {
            return None;
        }
        self.retire_whole()
    }

    pub(super) fn retire_whole(self) -> Option<Box<Spare>> {
        if self.caches.pending.is_some() {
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
        let known = &self.library.inductives;
        known.over(&self.own.inductives, index(at))
    }

    #[inline]
    pub(super) fn recursor(&self, at: u32) -> Option<&Recursor> {
        let known = &self.library.recursors;
        known.over(&self.own.recursors, index(at))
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
        let kept = self.persist && self.heap.size() <= self.kept;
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
