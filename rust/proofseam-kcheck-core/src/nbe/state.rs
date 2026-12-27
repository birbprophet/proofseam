use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Range;

use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::nat::Nat;

use super::constant::{Constant, Inductive, Kind, ProjCache, Recursor, TelCache};
use super::fail::{Code, Fail, Res};
use super::library::{Certified, Draft, Library, Meter, Own};
use super::recall::{Fixed, Found, Key, QuoteMap, Recall};
use super::table::{Memo, Paged, index, stacked};
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{self, Cell, EPOCH, Heap, Val};
use super::words::Word;

const MEMO_LIMIT: usize = 1 << 17;
const QUOTE_MAP_LIMIT: usize = 1 << 22;
const RECENT: usize = 16;
pub(super) const STRIDE_BITS: u32 = 3;
const MOST_SPARED: usize = 1 << 22;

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
    Literal,
}

impl Side {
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
            Self::Literal => 9,
        }
    }

    const fn bit(self) -> u32 {
        match self {
            Self::Type | Self::Body => 0,
            Self::Cheap | Self::Core => 1,
            Self::Full | Self::Literal => 2,
            Self::Unfold | Self::Method => 3,
            Self::Unit => 6,
            Self::Quote => 7,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Caches {
    switches: Switches,
    sides: [Paged; 10],
    pub(super) conv: Memo,
    pub(super) fits: Memo,
    pub(super) levels: Memo,
    pub(super) lists: Memo,
    pub(super) rooted: Memo,
    pub(super) recall: Recall,
    spare: (Memo, Memo),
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
            proj: ProjCache::new(),
            telescopes: TelCache::new(),
            pending: None,
            literal_ok: 0,
        }
    }

    pub(super) const fn enabled(&self, bit: u32) -> bool {
        self.switches.has(bit)
    }

    const fn memos(&self) -> [&Memo; 8] {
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
    }

    fn tables_size(&self) -> usize {
        self.memos().iter().fold(
            self.proj.size().saturating_add(self.telescopes.size()),
            |s, m| s.saturating_add(m.size()),
        )
    }

    #[inline]
    pub(super) fn get(&self, side: Side, at: Val) -> Val {
        Val(self
            .sides
            .get(side.at())
            .and_then(|l| l.get(index(at.0)))
            .unwrap_or(0))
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
        if let Some(list) = self.sides.get_mut(side.at()) {
            list.set_growing(index(at.0), value.0);
        }
    }

    fn clear(&mut self) {
        self.sides.iter_mut().for_each(Paged::reset_bounded);
        self.forget_numbers();
        for memo in [
            &mut self.conv,
            &mut self.fits,
            &mut self.levels,
            &mut self.lists,
            &mut self.rooted,
            &mut self.spare.0,
            &mut self.spare.1,
        ] {
            memo.clear();
        }
        self.recall.clear();
        self.proj.clear();
        self.telescopes.clear();
        self.literal_ok = 0;
        if let Some(pending) = &mut self.pending {
            pending.clear();
        }
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> Vec<usize> {
        let memos = self.memos().into_iter().map(Memo::held);
        let sides = self.sides.iter().map(Paged::held);
        let mut held: Vec<usize> = memos.chain(sides).collect();
        held.extend([
            self.recent.len(),
            self.recall.held(),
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
        self.literal_ok = 0;
        self.proj.clear();
        self.telescopes.clear();
        self.pending = Some(Vec::new());
        self.swap_spare();
    }

    pub(super) fn end_pending(&mut self) {
        self.literal_ok = 0;
        self.proj.clear();
        self.telescopes.clear();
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
        let size = self
            .heap
            .tables_size()
            .saturating_add(self.caches.tables_size())
            .saturating_add(self.quote_map.size())
            .saturating_add(self.import_cache.size());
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
        Ok(!self.levels.is_nonzero(level) && self.levels_equal(level, self.levels.zero())?)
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

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::super::library::Library;
    use super::super::tables::Tables;
    use super::super::term::TermId;
    use super::{Core, MOST_SPARED, Switches};
    use crate::limits::Limits;

    #[test]
    fn retire_accounts_for_quote_maps_and_reset_releases_oversized_buffers() {
        let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
        let library = Library::new(Vec::new());
        let target = MOST_SPARED.saturating_add(1);

        let mut quote_over = Core::new(
            &tables,
            &library,
            Limits::DEFAULT,
            Switches::ALL,
            true,
            None,
        );
        let mut id = 0_u32;
        while quote_over.quote_map.size() <= MOST_SPARED {
            quote_over
                .quote_map
                .note(TermId(id), 1, TermId(id.saturating_add(1)));
            id = id.saturating_add(1);
            if usize::try_from(id).unwrap_or(0) > target {
                break;
            }
        }
        assert!(quote_over.quote_map.size() > MOST_SPARED);
        assert!(quote_over.retire().is_none());

        let mut sum_over = Core::new(
            &tables,
            &library,
            Limits::DEFAULT,
            Switches::ALL,
            true,
            None,
        );
        let mut sid = 0_u32;
        while sum_over.quote_map.size() < MOST_SPARED {
            sum_over
                .quote_map
                .note(TermId(sid), 1, TermId(sid.saturating_add(1)));
            sid = sid.saturating_add(1);
            if usize::try_from(sid).unwrap_or(0) > target {
                break;
            }
        }
        assert_eq!(sum_over.quote_map.size(), MOST_SPARED);
        sum_over.import_cache.note(TermId(1), 1, TermId(2));
        assert!(sum_over.import_cache.size() > 0 && sum_over.import_cache.size() < MOST_SPARED);
        assert!(sum_over.retire().is_none());

        let mut reset_core = Core::new(
            &tables,
            &library,
            Limits::DEFAULT,
            Switches::ALL,
            true,
            None,
        );
        let mut rid = 0_u32;
        while reset_core.quote_map.size() < MOST_SPARED {
            reset_core
                .quote_map
                .note(TermId(rid), 1, TermId(rid.saturating_add(1)));
            rid = rid.saturating_add(1);
            if usize::try_from(rid).unwrap_or(0) > target {
                break;
            }
        }
        reset_core.import_cache.note(TermId(1), 1, TermId(2));
        reset_core.reset();
        assert_eq!(reset_core.quote_map.size(), 0);
        assert_eq!(reset_core.import_cache.held(), 0);
        assert!(reset_core.retire().is_some());

        let mut none_core = Core::new(
            &tables,
            &library,
            Limits::DEFAULT,
            Switches::NONE,
            true,
            None,
        );
        let mut nid = 0_u32;
        while none_core.import_cache.size() <= MOST_SPARED {
            none_core
                .import_cache
                .note(TermId(nid), 1, TermId(nid.saturating_add(1)));
            nid = nid.saturating_add(1);
            if usize::try_from(nid).unwrap_or(0) > target {
                break;
            }
        }
        assert!(none_core.retire().is_none());
    }
}
