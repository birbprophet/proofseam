use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Range;

use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::nat::Nat;

use super::check::inner_memo::Far;
use super::constant::{Constant, Inductive, Kind, ProjCache, Recursor, TelCache};
use super::fail::{Code, Fail, Res};
use super::infer::infer_pi_memo::InferPiCache;
use super::library::{Certified, Draft, Library, Meter, Own};
use super::recall::placed::Placed;
use super::recall::{Fixed, Found, Key, QuoteMap, Recall};
use super::table::{Kept, Memo, Paged, PairL1, index, stacked};
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{self, Cell, EPOCH, Heap, Val};
use super::words::Word;

const MEMO_LIMIT: usize = 1 << 17;
const QUOTE_MAP_LIMIT: usize = 1 << 22;
const RECENT: usize = 16;
const ROOTINGS: usize = 1 << 8;
pub(super) const STRIDE_BITS: u32 = 3;
const MOST_SPARED: usize = 1 << 22;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FrameDepth {
    Root,
    Metered,
    Elided,
}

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

    const fn memo(self, bit: u32) -> Memo {
        Memo::new(MEMO_LIMIT, self.has(bit))
    }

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
    Literal,
}

impl Side {
    const fn meta(self) -> (usize, u32) {
        match self {
            Self::Type => (0, 0),
            Self::Quote => (1, 7),
            Self::Unit => (2, 6),
            Self::Cheap => (3, 1),
            Self::Core => (4, 1),
            Self::Full => (5, 2),
            Self::Unfold => (6, 3),
            Self::Method => (7, 3),
            Self::Body => (8, 0),
            Self::Literal => (9, 2),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Caches {
    switches: Switches,
    sides: [Paged; 10],
    pub(super) conv: Memo,
    pub(super) fits: Memo,
    pub(super) bodies: Memo,
    pub(super) far: [[Far; 2]; 2],
    pub(super) levels: Memo,
    pub(super) lists: Memo,
    pub(super) rooted: Memo,
    pub(super) recall: Recall,
    pub(super) placed: Placed,
    pub(super) rooting: PairL1<ROOTINGS>,
    pub(super) infer_pi: InferPiCache,
    spare: (Memo, Memo, Memo),
    pub(super) stuck: Memo,
    recent: Vec<(Val, Nat)>,
    pub(super) proj: ProjCache,
    pub(super) telescopes: TelCache,
    pub(super) pending: Option<Vec<(Side, Val)>>,
    pub(super) literal_ok: u8,
}

impl Caches {
    const fn new(on: Switches) -> Self {
        Self {
            switches: on,
            sides: [const { Paged::new() }; 10],
            conv: on.memo(4),
            fits: on.memo(0),
            bodies: on.memo(0),
            far: [const { [const { Far::new() }; 2] }; 2],
            levels: on.memo(5),
            lists: on.memo(5),
            rooted: on.memo(7),
            recall: Recall::new(),
            placed: Placed::new(),
            rooting: PairL1::new(),
            infer_pi: InferPiCache::new(),
            spare: (on.memo(4), on.memo(0), on.memo(0)),
            stuck: on.memo(2),
            recent: Vec::new(),
            proj: ProjCache::new(),
            telescopes: TelCache::new(),
            pending: None,
            literal_ok: 0,
        }
    }

    pub(super) const fn enabled(&self, bit: u32) -> bool {
        self.switches.has(bit)
    }

    fn memos(&self) -> impl Iterator<Item = &Memo> {
        let active = [&self.conv, &self.fits, &self.bodies];
        let other = [&self.levels, &self.lists, &self.rooted, &self.stuck];
        let (a, b, c) = &self.spare;
        active.into_iter().chain(other).chain([a, b, c])
    }

    fn tables_size(&self) -> usize {
        self.memos()
            .map(Memo::size)
            .chain(self.far.iter().flatten().map(Far::size))
            .chain([
                self.proj.size(),
                self.telescopes.size(),
                self.infer_pi.size(),
            ])
            .fold(0, usize::saturating_add)
    }

    #[inline]
    pub(super) fn get(&self, side: Side, at: Val) -> Val {
        Val(self
            .sides
            .get(side.meta().0)
            .and_then(|l| l.get(index(at.0)))
            .unwrap_or(0))
    }

    #[inline]
    pub(super) fn set(&mut self, side: Side, at: Val, value: Val) {
        if !self.enabled(side.meta().1) {
            return;
        }
        if let Some(pending) = &mut self.pending {
            pending.push((side, at));
        }
        self.write(side, at, value);
    }

    fn write(&mut self, side: Side, at: Val, value: Val) {
        if let Some(list) = self.sides.get_mut(side.meta().0) {
            list.set_growing(index(at.0), value.0);
        }
    }

    fn clear(&mut self) {
        self.sides.iter_mut().for_each(Paged::reset_bounded);
        self.forget_numbers();
        self.conv.clear();
        self.fits.clear();
        self.bodies.clear();
        self.levels.clear();
        self.lists.clear();
        self.rooted.clear();
        let (a, b, c) = &mut self.spare;
        [a, b, c].into_iter().for_each(Memo::clear);
        self.far.iter_mut().flatten().for_each(Far::clear);
        self.recall.clear();
        self.placed.forget(self.recall.evictions);
        self.rooting.clear();
        self.infer_pi.clear();
        self.reset_ephemeral();
        if let Some(pending) = &mut self.pending {
            pending.clear();
        }
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> Vec<usize> {
        let mut held: Vec<usize> = self
            .memos()
            .map(Memo::held)
            .chain(self.sides.iter().map(Paged::held))
            .collect();
        held.extend([
            self.far.iter().flatten().map(Far::held).sum(),
            self.recent.len(),
            self.recall.held(),
            self.infer_pi.held(),
            self.proj.held(),
            self.telescopes.held(),
            index(self.literal_ok.count_ones()),
        ]);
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

    #[inline]
    pub(super) fn placed(
        &mut self,
        term: TermId,
        context: Option<u32>,
        want: bool,
    ) -> Option<Found> {
        self.placed
            .find(term, context?, self.recall.evictions, want)
    }

    #[inline]
    pub(super) fn place(&mut self, term: TermId, context: Option<u32>, value: Val, ty: Val) {
        if let Some(context) = context
            && self.enabled(0)
            && self.enabled(7)
        {
            let found = Found { value, ty };
            self.placed
                .note(term, context, self.recall.evictions, found);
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
        if !self.enabled(Side::Full.meta().1) {
            return;
        }
        if self.recent.len() >= RECENT {
            self.recent.remove(0);
        }
        self.recent.push((at, value.clone()));
    }

    const fn swap_spare(&mut self) {
        self.far.swap(0, 1);
        core::mem::swap(&mut self.conv, &mut self.spare.0);
        core::mem::swap(&mut self.fits, &mut self.spare.1);
        core::mem::swap(&mut self.bodies, &mut self.spare.2);
    }

    fn reset_ephemeral(&mut self) {
        self.literal_ok = 0;
        self.proj.clear();
        self.telescopes.clear();
    }

    pub(super) fn begin_pending(&mut self) {
        self.reset_ephemeral();
        self.pending = Some(Vec::new());
        self.swap_spare();
    }

    pub(super) fn end_pending(&mut self) {
        self.reset_ephemeral();
        self.forget_numbers();
        for (side, at) in self.pending.take().unwrap_or_default() {
            self.write(side, at, Val::NONE);
        }
        self.far[0].iter_mut().for_each(Far::clear);
        self.recall.forget_noted();
        self.placed.forget(self.recall.evictions);
        self.infer_pi.forget_noted();
        [&mut self.conv, &mut self.fits, &mut self.bodies]
            .into_iter()
            .for_each(Memo::empty);
        self.swap_spare();
    }
}

pub(super) struct Spare {
    heap: value::Spare,
    levels: Option<LevelArena>,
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
            levels: None,
            caches: Caches::new(on),
            fixed: Fixed::default(),
            own: Own::default(),
            args: Vec::new(),
            trail: Vec::new(),
            spine: Vec::new(),
            list_buffer: Vec::new(),
            quote_map: QuoteMap::new(QUOTE_MAP_LIMIT),
            import_cache: QuoteMap::new(QUOTE_MAP_LIMIT),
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
    pub(super) speculating: bool,
    pub(super) wasted: u64,
    pub(super) depth: u32,
    pub(super) elided_depth: u32,
    pub(super) outer_eval_frames: usize,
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
        let levels = spare.levels.map_or_else(
            || tables.levels.clone(),
            |mut l| {
                l.clone_from(&tables.levels);
                l
            },
        );
        let mut core = Self {
            wear: Wear::Fresh,
            heap: Heap::over(terms, nodes, on.has(5), on.has(8), spare.heap),
            levels,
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
            speculating: false,
            wasted: 0,
            depth: 0,
            elided_depth: 0,
            outer_eval_frames: 0,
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

    pub(super) fn afresh(&self) -> Self {
        let on = self.caches.switches;
        Self::new(self.tables, self.library, self.limits, on, self.v320, None)
    }

    pub(super) fn retire(self) -> Option<Box<Spare>> {
        let (a, b) = (self.heap.tables_size(), self.caches.tables_size());
        let (c, d) = (self.quote_map.size(), self.import_cache.size());
        let size = a.saturating_add(b).saturating_add(c).saturating_add(d);
        if self.caches.pending.is_some() || size > MOST_SPARED {
            return None;
        }
        Some(Box::new(Spare {
            heap: self.heap.retire(),
            levels: Some(self.levels),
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

    pub(super) fn renew(&mut self, terms: Range<usize>, kept: Kept, carry: bool) {
        self.caches.placed.begin(carry);
        if self.wear != Wear::Fresh {
            self.reset();
            self.visible = 0;
            self.levels.clone_from(&self.tables.levels);
            self.heap.terms.forget();
            self.wear = Wear::Fresh;
        }
        if self.caches.enabled(10) {
            self.heap.terms.note_copies(terms, kept);
        }
    }

    pub(super) fn look_back(&mut self, visible: usize) {
        let used = self.wear != Wear::Fresh;
        self.wear = if used { Wear::Used } else { Wear::Opened };
        self.own.clear();
        if visible < self.visible {
            self.caches.literal_ok = 0;
            if used {
                self.reset();
            }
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
        self.library
            .place(name)
            .filter(|&at| at < self.visible)
            .map(|_| name)
            .ok_or_else(|| Fail::Unknown(name).into())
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
        let kept = self.persist && self.heap.size() <= EPOCH >> 3;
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
            Ok(())
        } else {
            Err(self.spent())
        }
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
            self.tick()
        } else {
            Ok(())
        }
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
        if !self.speculating {
            let Some(logical) = depth.checked_add(self.elided_depth) else {
                return Ok(None);
            };
            if logical > self.limits.max_depth {
                return Ok(None);
            }
            self.depth = logical;
        }
        let (args, spine, vars) = (self.args.len(), self.spine.len(), self.heap.vars_len());
        self.ceiling = outer.min(self.steps.saturating_add(budget));
        let speculative = core::mem::replace(&mut self.speculating, true);
        let result = f(self);
        self.speculating = speculative;
        self.depth = depth;
        self.ceiling = outer;
        match result {
            Err(Code::BUDGET | Code::DEPTH) if self.steps <= outer => {
                self.args.truncate(args);
                self.spine.truncate(spine);
                self.heap.truncate_vars(vars);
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
    pub(super) const fn meter_frames(&self) -> bool {
        self.speculating || self.caches.pending.is_some()
    }

    #[inline]
    pub(super) const fn release_depth(&mut self, depth: FrameDepth) {
        match depth {
            FrameDepth::Root => {}
            FrameDepth::Metered => self.leave(),
            FrameDepth::Elided => self.elided_depth = self.elided_depth.saturating_sub(1),
        }
    }

    #[inline]
    const fn child_depth(has_parent: bool, metered: bool) -> FrameDepth {
        if !has_parent {
            FrameDepth::Root
        } else if metered {
            FrameDepth::Metered
        } else {
            FrameDepth::Elided
        }
    }

    pub(super) fn push_frame<T>(
        &mut self,
        frames: &mut Vec<T>,
        frame: T,
        depth: FrameDepth,
    ) -> Res<()> {
        match depth {
            FrameDepth::Root => {}
            FrameDepth::Metered => self.enter()?,
            FrameDepth::Elided => {
                self.elided_depth = self.elided_depth.checked_add(1).ok_or(Fail::Nodes)?;
            }
        }
        let limit = index(self.limits.max_nodes);
        let remaining = limit.saturating_sub(self.outer_eval_frames);
        let grow = frames.len().max(1).min(remaining);
        if remaining == 0
            || (frames.len() == frames.capacity() && frames.try_reserve_exact(grow).is_err())
        {
            self.release_depth(depth);
            return Err(Fail::Nodes.into());
        }
        let Some(next) = self.outer_eval_frames.checked_add(1) else {
            self.release_depth(depth);
            return Err(Fail::Nodes.into());
        };
        frames.push(frame);
        self.outer_eval_frames = next;
        Ok(())
    }

    #[inline]
    pub(super) fn pop_frame<T>(&mut self, frames: &mut Vec<T>, depth: FrameDepth) -> Option<T> {
        let frame = frames.pop()?;
        self.outer_eval_frames = self.outer_eval_frames.saturating_sub(1);
        self.release_depth(depth);
        Some(frame)
    }

    #[inline]
    pub(super) fn push_child_frame<T>(
        &mut self,
        frames: &mut Vec<T>,
        frame: T,
        metered: bool,
    ) -> Res<()> {
        self.push_frame(
            frames,
            frame,
            Self::child_depth(!frames.is_empty(), metered),
        )
    }

    #[inline]
    pub(super) fn pop_child_frame<T>(&mut self, frames: &mut Vec<T>, metered: bool) -> Option<T> {
        self.pop_frame(frames, Self::child_depth(frames.len() > 1, metered))
    }

    #[inline]
    pub(super) fn drop_child_frames<T>(&mut self, frames: &mut Vec<T>, metered: bool) {
        while self.pop_child_frame(frames, metered).is_some() {}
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
        self.levels.get(level).ok_or(Fail::Invalid)?;
        self.heap.make(Cell::Sort(level))
    }

    pub(super) fn named(&mut self, word: Word) -> Res<Val> {
        self.heap.make(Cell::Const {
            name: self.word(word),
            levels: 0,
        })
    }

    const fn level_res(&self, ok: bool) -> Res<bool> {
        if self.levels.exhausted() {
            Err(Code::STEPS)
        } else {
            Ok(ok)
        }
    }

    pub(super) fn levels_equal(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let equal = self.levels.is_equiv(a, b);
        self.level_res(equal)
    }

    pub(super) fn level_zero(&mut self, level: LevelId) -> Res<bool> {
        Ok(!self.levels.is_nonzero(level) && self.levels_equal(level, self.levels.zero())?)
    }

    pub(super) fn level_leq(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        let below = self.levels.leq(a, b);
        self.level_res(below)
    }

    pub(super) fn lists_equal(&mut self, a: u32, b: u32) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let (la, lb) = (self.heap.terms.levels(a), self.heap.terms.levels(b));
        if la.len() != lb.len() {
            return Ok(false);
        }
        for at in 0..la.len() {
            let l = *self.heap.terms.levels(a).get(at).ok_or(Fail::Invalid)?;
            let r = *self.heap.terms.levels(b).get(at).ok_or(Fail::Invalid)?;
            if !self.levels_equal(l, r)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod placed_window_test;
#[cfg(test)]
mod retire_test;
