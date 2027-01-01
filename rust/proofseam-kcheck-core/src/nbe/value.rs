use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::fail::{Code, Fail};
use super::machine::Spines;
use super::recall::{Key, WIDE, WarmBinders};
use super::source::Source;
use super::table::{
    CompactInterner, PairL1, PairMap, TaggedPairL1, hash_pair, hash_tagged_pair, hash_triple,
    hash1, hash2, index, pair, try_shrink_to,
};
use super::tally::{Event, hit};
use super::term::{self, Term, TermId, Terms};
use crate::level::{LevelId, NameId};

const ID_LIMIT: u32 = (1 << 31) - 1;
const NEAR: u32 = 31;
const UNKNOWN: u32 = u32::MAX;
const FAR: u32 = 1 << NEAR;
pub(super) const EPOCH: usize = 1 << 16;
pub(super) const WIDE_EPOCH: usize = 3 << 16;
const RETAIN: usize = 1 << 21;
pub(super) const DEEP: u32 = 128;
const UNOPENED: u64 = 0;

const KNOWN_MOST_KEPT: usize = 1 << 22;
const CTX_MOST_KEPT: usize = 1 << 16;
const ANCHOR_CONTEXT_CAP: usize = 1 << 20;
const ANCHOR_BIT: u32 = 1 << 31;
const SHARE_LOCALS_BIT: u32 = 1 << 31;
const _: () = assert!(ID_LIMIT & SHARE_LOCALS_BIT == 0);
const SLOTTED: u64 = 1 << 63;
const ROOT_MOST_KEPT: usize = 1 << 14;
const APP1_L1_CAP: usize = 1 << 13;
const CELL_L1_CAP: usize = 1 << 12;

const KIND_CONST: u32 = 1;
const KIND_SORT: u32 = 2;
const KIND_LOCAL: u32 = 3;
const KIND_NAT: u32 = 4;
const KIND_STR: u32 = 5;
const KIND_BYTES: u32 = 6;
const KIND_PI_OF: u32 = 7;
const KIND_LAM0: u32 = 8;
const KIND_PI0: u32 = 9;
const KIND_THUNK0: u32 = 10;
const KIND_APP_STEP: u32 = 11;
const KIND_ROOT: u32 = 12;
const KIND_ERASED: u32 = 13;
const LANE: usize = 32;
pub(super) const FLAT_APP_LIMIT: usize = 64;
pub(super) const SHORT_APP: usize = 7;

static EPOCHS: AtomicU64 = AtomicU64::new(1);

pub use super::table::Val;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cell {
    Void,
    App { start: u32, count: u32 },
    AppStep { prev: Val, arg: Val, count: u32 },
    Const { name: NameId, levels: u32 },
    Sort(LevelId),
    Local { level: u32, ty: Val },
    Nat(u32),
    Str(u32),
    Bytes(u32),
    Proj { name: NameId, idx: u32, value: Val },
    Lam { term: TermId, env: u32 },
    Pi { term: TermId, env: u32 },
    PiOf(Val),
    Thunk { term: TermId, env: u32 },
    Erased,
}

const _: () = assert!(core::mem::size_of::<Slot>() <= 24);

#[derive(Clone, Copy, Debug)]
pub struct Slot {
    pub cell: Cell,
    pub level: Reach,
    pub head: Val,
}

const VOID: Slot = Slot {
    cell: Cell::Void,
    level: Reach::VOID,
    head: Val::NONE,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Shape {
    Lam,
    Pi,
    Thunk,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reach(u32);

impl Reach {
    const SLOTS: u32 = 30;
    const APART: u32 = 1 << Self::SLOTS;
    pub const EMPTY: Self = Self(0);
    pub const UNIQUE: Self = Self(Self::APART);
    pub const VOID: Self = Self(u32::MAX);

    #[must_use]
    #[inline]
    pub const fn word(self) -> u32 {
        self.0
    }

    #[must_use]
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[cfg(test)]
    pub const fn position(level: u32) -> u32 {
        level & !Self::APART
    }

    #[inline]
    const fn slotted(self) -> bool {
        self.0 < Self::APART
    }

    #[must_use]
    #[inline]
    pub const fn is_unique(self) -> bool {
        !self.slotted()
    }

    #[must_use]
    #[inline]
    pub const fn max(self, other: Self) -> Self {
        let both = Self(self.0 | other.0);
        if both.slotted() {
            both
        } else if self.0 > other.0 {
            self
        } else {
            other
        }
    }

    #[must_use]
    #[inline]
    pub const fn within(self, outer: Self) -> bool {
        if outer.slotted() {
            self.0 & !outer.0 == 0
        } else {
            self.0 <= outer.0
        }
    }

    #[must_use]
    #[inline]
    pub const fn either(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            Self::EMPTY
        } else if self.slotted() && other.slotted() {
            Self(self.0 | other.0)
        } else if self.0 < other.0 {
            self
        } else {
            other
        }
    }

    #[must_use]
    #[inline]
    pub const fn misses(self, wanted: Self) -> bool {
        if wanted.slotted() {
            !wanted.is_empty() && self.slotted() && self.0 & wanted.0 == 0
        } else {
            self.0 < wanted.0
        }
    }

    #[inline]
    const fn at(level: u32) -> Option<Self> {
        if level < Self::SLOTS {
            Some(Self(1_u32.wrapping_shl(level)))
        } else if level < Self::APART {
            None
        } else {
            match level.checked_add(1) {
                Some(next) => Some(Self(next)),
                None => None,
            }
        }
    }

    #[inline]
    const fn vacant(self, ty: Val) -> u32 {
        if !self.slotted() {
            return self.0;
        }
        let free = !self.0 & Self::APART.wrapping_sub(1);
        if free == 0 {
            return Self::APART;
        }
        let mixed = ty.0.wrapping_mul(0x9e37_79b1).wrapping_shr(16);
        let start = mixed.wrapping_mul(Self::SLOTS).wrapping_shr(16);
        let high = free.wrapping_shr(start).wrapping_shl(start);
        if high == 0 {
            free.trailing_zeros()
        } else {
            high.trailing_zeros()
        }
    }
}

impl Shape {
    const fn cell(self, term: TermId, env: u32) -> Cell {
        match self {
            Self::Lam => Cell::Lam { term, env },
            Self::Pi => Cell::Pi { term, env },
            Self::Thunk => Cell::Thunk { term, env },
        }
    }

    const fn tag(self) -> u32 {
        match self {
            Self::Lam => 21,
            Self::Pi => 22,
            Self::Thunk => 23,
        }
    }

    const fn close0_kind(self) -> u32 {
        match self {
            Self::Lam => KIND_LAM0,
            Self::Pi => KIND_PI0,
            Self::Thunk => KIND_THUNK0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Scope {
    top: usize,
    count: u32,
    env: u32,
    mask: u32,
    extent: u32,
    root: u32,
    context: u32,
    chain: u32,
    epoch: u64,
}

impl Scope {
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            top: 0,
            count: 0,
            env: 0,
            mask: 0,
            extent: 0,
            root: 0,
            context: 0,
            chain: 0,
            epoch: UNOPENED,
        }
    }

    #[must_use]
    #[inline]
    pub const fn root(&self) -> u32 {
        self.root
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Frame(Scope);

impl Frame {
    #[must_use]
    #[inline]
    pub const fn scope(&self) -> &Scope {
        &self.0
    }
}

#[derive(Clone, Copy, Debug)]
struct Context {
    parent: u32,
    jump: u32,
    depth: u32,
    value: Val,
    level: u32,
}

#[derive(Clone, Copy)]
enum LinkPlan {
    Existing(u32),
    New { at: usize, ctx: Context },
}

impl Context {
    #[inline]
    const fn level(self) -> Reach {
        Reach(self.level & !ANCHOR_BIT)
    }

    #[inline]
    const fn is_anchor(self) -> bool {
        self.level & ANCHOR_BIT != 0
    }

    #[inline]
    const fn clear_anchor(&mut self) {
        self.level &= !ANCHOR_BIT;
    }
}

#[derive(Debug, Default)]
pub struct Spare {
    terms: term::Spare,
    slots: Vec<Slot>,
    known: CompactInterner,
    app1_l1: PairL1<APP1_L1_CAP>,
    cell_l1: TaggedPairL1<CELL_L1_CAP>,
    pool: Vec<u32>,
    args: Vec<Val>,
    joined: Vec<Val>,
    vars: Vec<Val>,
    buffer: Vec<u32>,
    roots: Vec<(u32, u32)>,
    known_roots: PairMap<ROOT_MOST_KEPT>,
    contexts: Vec<Context>,
    known_contexts: PairMap<CTX_MOST_KEPT>,
}

#[derive(Debug)]
pub struct Heap<'a> {
    epoch: u64,
    pub(super) terms: Terms<'a>,
    slots: Vec<Slot>,
    known: CompactInterner,
    app1_l1: PairL1<APP1_L1_CAP>,
    cell_l1: TaggedPairL1<CELL_L1_CAP>,
    pool: Vec<u32>,
    args: Vec<Val>,
    joined: Vec<Val>,
    vars: Vec<Val>,
    buffer: Vec<u32>,
    roots: Vec<(u32, u32)>,
    known_roots: PairMap<ROOT_MOST_KEPT>,
    contexts: Vec<Context>,
    known_contexts: PairMap<CTX_MOST_KEPT>,
    cached_chain: Option<(usize, u32, u32)>,
    pub(super) warm_binders: WarmBinders,
    pub(super) skips: Vec<(u32, u32)>,
    pub(super) spines: Spines,
    max_nodes_and_share: u32,
    anchor_contexts: u32,
}

#[cfg(all(not(test), target_pointer_width = "64"))]
const _: () = assert!(core::mem::size_of::<Heap<'_>>() == 1448);
#[cfg(all(not(test), target_pointer_width = "64"))]
const _: () = assert!(core::mem::size_of::<super::state::Core<'_>>() == 5456);
#[cfg(all(not(test), target_pointer_width = "32"))]
const _: () = assert!(core::mem::size_of::<Heap<'_>>() == 760);
#[cfg(all(not(test), target_pointer_width = "32"))]
const _: () = assert!(core::mem::size_of::<super::state::Core<'_>>() == 2904);

#[inline]
const fn is_deep(range: u32) -> bool {
    range > DEEP
}

#[inline]
fn step(state: u64, value: u32) -> u64 {
    mix(state, u64::from(value))
}

#[inline]
fn hash_app_n(head: Val, args: &[Val]) -> u32 {
    let mut state = u64::from(head.0).wrapping_add(1);
    let (pairs, last) = args.as_chunks();
    for &[a, b] in pairs {
        state = mix(state, pair(a.0, b.0));
    }
    if let &[a] = last {
        state = mix(state, u64::from(a.0));
    }
    hash1(state)
}

#[inline]
fn lane_at(lane: &[Val; LANE], bits: u32) -> Val {
    let at = LANE
        .wrapping_sub(1)
        .wrapping_sub(index(bits.trailing_zeros()));
    lane.get(at & LANE.wrapping_sub(1))
        .copied()
        .unwrap_or(Val::NONE)
}

#[inline]
const fn mix(state: u64, value: u64) -> u64 {
    (state.rotate_left(29) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[cold]
#[inline(never)]
fn grow_vec<T>(vec: &mut Vec<T>, need: usize) -> Result<(), Code> {
    let result = if vec.is_empty() {
        vec.try_reserve_exact(need)
    } else {
        vec.try_reserve(need)
    };
    result.map_err(|_| Fail::Nodes.into())
}

#[cold]
#[inline(never)]
fn grow_and_push_one<T>(
    vec: &mut Vec<T>,
    value: T,
    #[cfg(test)] target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    #[cfg(test)]
    if heap_reserve_probe::take(target) {
        return Err(Fail::Nodes.into());
    }
    grow_vec(vec, 1)?;
    vec.push(value);
    Ok(())
}

#[inline]
fn push_one<T>(
    vec: &mut Vec<T>,
    value: T,
    #[cfg(test)] target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if vec.len() == vec.capacity() {
        return grow_and_push_one(
            vec,
            value,
            #[cfg(test)]
            target,
        );
    }
    vec.push(value);
    Ok(())
}

#[cold]
#[inline(never)]
fn grow_and_push_slot_and_slice<T: Copy>(
    slots: &mut Vec<Slot>,
    aux: &mut Vec<T>,
    slot: Slot,
    items: &[T],
    #[cfg(test)] aux_target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if aux.capacity().wrapping_sub(aux.len()) < items.len() {
        #[cfg(test)]
        if heap_reserve_probe::take(aux_target) {
            return Err(Fail::Nodes.into());
        }
        grow_vec(aux, items.len())?;
    }
    if slots.len() == slots.capacity() {
        #[cfg(test)]
        if heap_reserve_probe::take(heap_reserve_probe::Target::Slots) {
            return Err(Fail::Nodes.into());
        }
        grow_vec(slots, 1)?;
    }
    slots.push(slot);
    aux.extend_from_slice(items);
    Ok(())
}

#[inline]
fn push_slot_and_slice<T: Copy>(
    slots: &mut Vec<Slot>,
    aux: &mut Vec<T>,
    slot: Slot,
    items: &[T],
    #[cfg(test)] aux_target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if slots.len() < slots.capacity() && aux.capacity().wrapping_sub(aux.len()) >= items.len() {
        slots.push(slot);
        aux.extend_from_slice(items);
        return Ok(());
    }
    grow_and_push_slot_and_slice(
        slots,
        aux,
        slot,
        items,
        #[cfg(test)]
        aux_target,
    )
}

#[inline]
fn push_slot_and_one<T>(
    slots: &mut Vec<Slot>,
    aux: &mut Vec<T>,
    slot: Slot,
    item: T,
    #[cfg(test)] aux_target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if slots.len() < slots.capacity() && aux.len() < aux.capacity() {
        slots.push(slot);
        aux.push(item);
        return Ok(());
    }
    grow_and_push_slot_and_one(
        slots,
        aux,
        slot,
        item,
        #[cfg(test)]
        aux_target,
    )
}

#[cold]
#[inline(never)]
fn grow_and_push_slot_and_one<T>(
    slots: &mut Vec<Slot>,
    aux: &mut Vec<T>,
    slot: Slot,
    item: T,
    #[cfg(test)] aux_target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if aux.len() == aux.capacity() {
        #[cfg(test)]
        if heap_reserve_probe::take(aux_target) {
            return Err(Fail::Nodes.into());
        }
        grow_vec(aux, 1)?;
    }
    if slots.len() == slots.capacity() {
        #[cfg(test)]
        if heap_reserve_probe::take(heap_reserve_probe::Target::Slots) {
            return Err(Fail::Nodes.into());
        }
        grow_vec(slots, 1)?;
    }
    slots.push(slot);
    aux.push(item);
    Ok(())
}

#[inline]
fn reserve_vec<T>(
    vec: &mut Vec<T>,
    need: usize,
    #[cfg(test)] target: heap_reserve_probe::Target,
) -> Result<(), Code> {
    if need <= vec.capacity().wrapping_sub(vec.len()) {
        return Ok(());
    }
    #[cfg(test)]
    if heap_reserve_probe::take(target) {
        return Err(Fail::Nodes.into());
    }
    grow_vec(vec, need)
}

#[inline]
fn vars_push_need(scope: &Scope, vars_len: usize) -> Result<usize, Code> {
    if scope.top != vars_len && scope.count != 0 {
        index(scope.count)
            .checked_add(1)
            .ok_or_else(|| Fail::Nodes.into())
    } else {
        Ok(1)
    }
}

#[inline]
fn reserve_vars(vars: &mut Vec<Val>, need: usize) -> Result<(), Code> {
    reserve_vec(
        vars,
        need,
        #[cfg(test)]
        heap_reserve_probe::Target::Vars,
    )
}

#[inline]
fn reserve_buffer(buffer: &mut Vec<u32>, need: usize) -> Result<(), Code> {
    reserve_vec(
        buffer,
        need,
        #[cfg(test)]
        heap_reserve_probe::Target::Buffer,
    )
}

#[inline]
fn reserve_joined(joined: &mut Vec<Val>, need: usize) -> Result<(), Code> {
    reserve_vec(
        joined,
        need,
        #[cfg(test)]
        heap_reserve_probe::Target::Joined,
    )
}

#[inline]
const fn make_slot(id: u32, cell: Cell, level: Reach, head: Val) -> Slot {
    let head = if head.0 == Val::NONE.0 { Val(id) } else { head };
    Slot { cell, level, head }
}

#[cfg(test)]
mod heap_reserve_probe {
    extern crate std;

    use core::cell::Cell;

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(super) enum Target {
        Slots,
        Pool,
        Args,
        Vars,
        Buffer,
        Joined,
        Roots,
        Contexts,
        KnownRoots,
        KnownContexts,
        OutArgs,
        Lane,
        Skips,
        EtaLocals,
    }

    std::thread_local! {
        static FAIL_NEXT: Cell<Option<Target>> = const { Cell::new(None) };
    }

    pub(super) fn set_fail_next(target: Option<Target>) {
        FAIL_NEXT.with(|flag| flag.set(target));
    }

    pub(super) fn take(target: Target) -> bool {
        FAIL_NEXT.with(|flag| {
            if flag.get() == Some(target) {
                flag.set(None);
                true
            } else {
                false
            }
        })
    }
}

#[cold]
#[inline(never)]
const fn void() -> &'static Slot {
    &VOID
}

fn reset_sentinel<T>(buf: &mut Vec<T>, sentinel: T, keep: usize) {
    buf.clear();
    try_shrink_to(buf, keep);
    if buf.capacity() > 0 || buf.try_reserve_exact(1).is_ok() {
        buf.push(sentinel);
    }
}

fn reset_lane(vars: &mut Vec<Val>) -> bool {
    #[cfg(test)]
    if heap_reserve_probe::take(heap_reserve_probe::Target::Lane) {
        return false;
    }
    if vars.capacity() < LANE && vars.try_reserve_exact(LANE).is_err() {
        return false;
    }
    vars.resize(LANE, Val::NONE);
    true
}

impl<'a> Heap<'a> {
    #[cfg(test)]
    #[must_use]
    pub fn new(source: &'a Source, max_nodes: u32, caches: bool, share_locals: bool) -> Self {
        let modes = [caches, share_locals, true];
        Self::over(source, max_nodes, modes, Spare::default())
    }

    #[must_use]
    pub fn over(
        source: &'a Source,
        max_nodes: u32,
        [caches, share_locals, slotted]: [bool; 3],
        spare: Spare,
    ) -> Self {
        let mut heap = Self {
            epoch: if slotted { SLOTTED } else { UNOPENED },
            terms: Terms::new(source, max_nodes, caches, spare.terms),
            slots: spare.slots,
            known: spare.known,
            app1_l1: spare.app1_l1,
            cell_l1: spare.cell_l1,
            pool: spare.pool,
            args: spare.args,
            joined: spare.joined,
            vars: spare.vars,
            buffer: spare.buffer,
            roots: spare.roots,
            known_roots: spare.known_roots,
            contexts: spare.contexts,
            known_contexts: spare.known_contexts,
            cached_chain: None,
            warm_binders: WarmBinders::default(),
            skips: Vec::new(),
            spines: Spines::default(),
            max_nodes_and_share: Self::pack_config(max_nodes, share_locals),
            anchor_contexts: 0,
        };
        heap.clear();
        heap
    }

    #[inline]
    const fn pack_config(max_nodes: u32, share_locals: bool) -> u32 {
        let clamped = if max_nodes < ID_LIMIT {
            max_nodes
        } else {
            ID_LIMIT
        };
        if share_locals {
            clamped | SHARE_LOCALS_BIT
        } else {
            clamped
        }
    }

    #[inline]
    fn max_nodes(&self) -> usize {
        index(self.max_nodes_and_share & !SHARE_LOCALS_BIT)
    }

    #[inline]
    const fn share_locals(&self) -> bool {
        self.max_nodes_and_share & SHARE_LOCALS_BIT != 0
    }

    #[must_use]
    pub fn retire(self) -> Spare {
        Spare {
            terms: self.terms.retire(),
            slots: self.slots,
            known: self.known,
            app1_l1: self.app1_l1,
            cell_l1: self.cell_l1,
            pool: self.pool,
            args: self.args,
            joined: self.joined,
            vars: self.vars,
            buffer: self.buffer,
            roots: self.roots,
            known_roots: self.known_roots,
            contexts: self.contexts,
            known_contexts: self.known_contexts,
        }
    }

    #[must_use]
    pub const fn tables_size(&self) -> usize {
        self.known
            .size()
            .saturating_add(self.known_roots.size())
            .saturating_add(self.known_contexts.size())
            .saturating_add(self.terms.tables_size())
    }

    pub fn clear(&mut self) {
        self.epoch = self.epoch & SLOTTED | EPOCHS.fetch_add(1, Relaxed);
        self.spines = Spines::default();
        self.terms.clear_scratch();
        self.warm_binders = WarmBinders::default();
        self.skips.clear();
        reset_sentinel(&mut self.slots, VOID, RETAIN);
        self.known.clear::<KNOWN_MOST_KEPT>();
        self.app1_l1.clear();
        self.cell_l1.clear();
        reset_sentinel(&mut self.pool, 0, RETAIN << 1);
        self.args.clear();
        try_shrink_to(&mut self.args, RETAIN << 1);
        self.vars.clear();
        try_shrink_to(&mut self.vars, 1 << 16);
        self.cached_chain = None;
        reset_sentinel(&mut self.roots, (0, 0), 1);
        if !reset_lane(&mut self.vars) {
            self.roots.clear();
        }
        self.known_roots.clear();
        reset_sentinel(
            &mut self.contexts,
            Context {
                parent: 0,
                jump: 0,
                depth: 0,
                value: Val::NONE,
                level: 0,
            },
            1 << 16,
        );
        self.known_contexts.clear();
        self.anchor_contexts = 0;
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots
            .len()
            .saturating_add(self.pool.len().wrapping_shr(2))
            .saturating_add(self.args.len().wrapping_shr(2))
            .saturating_add(self.terms.scratch_len())
    }

    #[must_use]
    #[inline]
    pub fn slot(&self, at: Val) -> &Slot {
        if let Some(slot) = self.slots.get(index(at.0)) {
            return slot;
        }
        void()
    }

    #[must_use]
    #[inline]
    pub fn cell_sort(&self, at: Val) -> Option<LevelId> {
        match self.cell(at) {
            Cell::Sort(level) => Some(level),
            _ => None,
        }
    }

    #[must_use]
    #[inline]
    pub fn is_pi(&self, at: Val) -> bool {
        matches!(self.cell(at), Cell::Pi { .. } | Cell::PiOf(_))
    }

    #[must_use]
    #[inline]
    pub fn cell(&self, at: Val) -> Cell {
        self.slot(at).cell
    }

    #[must_use]
    #[inline]
    pub fn level(&self, at: Val) -> Reach {
        self.slot(at).level
    }

    #[must_use]
    #[inline]
    pub fn head(&self, at: Val) -> Val {
        self.slot(at).head
    }

    #[must_use]
    pub fn root_parts(&self, root: u32) -> Option<(u32, u32)> {
        self.roots.get(index(root)).copied()
    }

    pub fn root(&mut self, params: u32, levels: u32) -> Result<u32, Code> {
        if !self.terms.has_levels(levels) {
            return Err(Fail::Invalid.into());
        }
        if self.roots.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let at = match self.known_roots.seek(params, levels) {
            Ok(id) => return Ok(id),
            Err(at) => at,
        };
        let id = u32::try_from(self.roots.len()).map_err(|_| Fail::Nodes)?;
        if self.roots.len() == self.roots.capacity() {
            #[cfg(test)]
            if heap_reserve_probe::take(heap_reserve_probe::Target::Roots) {
                return Err(Fail::Nodes.into());
            }
            grow_vec(&mut self.roots, 1)?;
        }
        #[cfg(test)]
        if heap_reserve_probe::take(heap_reserve_probe::Target::KnownRoots) {
            return Err(Fail::Nodes.into());
        }
        if !self.known_roots.try_put(at, params, levels, id) {
            return Err(Fail::Nodes.into());
        }
        self.roots.push((params, levels));
        Ok(id)
    }

    #[inline]
    pub(super) fn known_root(&self, params: u32, levels: u32) -> Option<u32> {
        let hash = hash_tagged_pair(KIND_ROOT, params, levels);
        self.cell_l1.get(hash, KIND_ROOT, params, levels)
    }

    pub(super) fn note_root(&mut self, params: u32, levels: u32, root: u32) {
        let hash = hash_tagged_pair(KIND_ROOT, params, levels);
        self.cell_l1.set(hash, KIND_ROOT, params, levels, root);
    }

    pub fn scope(&self, root: u32) -> Result<Scope, Code> {
        let scope = Scope {
            root,
            epoch: self.epoch,
            ..Scope::empty()
        };
        self.live(&scope)?;
        Ok(scope)
    }

    #[inline]
    fn can_push_slot(&self, level: Reach) -> Result<u32, Code> {
        if self.slots.is_empty() || self.slots.len() >= self.max_nodes() || level.0 >= ID_LIMIT {
            return Err(Self::refused(level));
        }
        u32::try_from(self.slots.len()).map_err(|_| Fail::Nodes.into())
    }

    #[inline]
    fn push_slot(&mut self, cell: Cell, level: Reach, head: Val) -> Result<u32, Code> {
        let id = self.can_push_slot(level)?;
        push_one(
            &mut self.slots,
            make_slot(id, cell, level, head),
            #[cfg(test)]
            heap_reserve_probe::Target::Slots,
        )?;
        Ok(id)
    }

    #[cold]
    #[inline(never)]
    fn refused(level: Reach) -> Code {
        if level == VOID.level {
            Fail::Invalid.into()
        } else {
            Fail::Nodes.into()
        }
    }

    #[must_use]
    #[inline]
    pub fn args(&self, at: Val) -> &[Val] {
        let Cell::App { start, count } = self.cell(at) else {
            return &[];
        };
        let start = index(start);
        let end = start.wrapping_add(index(count));
        self.args.get(start..end).unwrap_or_default()
    }

    #[must_use]
    #[inline]
    pub fn app_arity(&self, at: Val) -> usize {
        match self.cell(at) {
            Cell::App { count, .. } | Cell::AppStep { count, .. } => index(count),
            _ => 0,
        }
    }

    #[must_use]
    pub fn app_field(&self, at: Val, total: usize, past: usize) -> Option<Val> {
        self.app_arg(at, past)
            .filter(|_| self.app_arity(at) == total)
    }

    #[must_use]
    #[inline]
    pub fn app_arg(&self, at: Val, past: usize) -> Option<Val> {
        if let Cell::App { start, count } = self.cell(at) {
            let at = index(start).wrapping_add(past);
            return self.args.get(at).copied().filter(|_| past < index(count));
        }
        self.app_arg_step(at, past)
    }

    fn app_arg_step(&self, at: Val, past: usize) -> Option<Val> {
        let goal = self.app_arity(at).checked_sub(past)?;
        let cur = self.ancestor(at, goal);
        match self.cell(cur) {
            Cell::AppStep { arg, .. } => Some(arg),
            _ => self
                .args(cur)
                .get(self.app_arity(cur).checked_sub(goal)?)
                .copied(),
        }
    }

    fn ancestor(&self, mut cur: Val, goal: usize) -> Val {
        while let Cell::AppStep { prev, count, .. } = self.cell(cur)
            && index(count) > goal
        {
            let jump = self.skip(cur);
            cur = if self.app_arity(jump) >= goal {
                jump
            } else {
                prev
            };
        }
        cur
    }

    fn skip(&self, at: Val) -> Val {
        let Cell::AppStep { prev, .. } = self.cell(at) else {
            return at;
        };
        let found = self.skips.binary_search_by_key(&at.0, |&(id, _)| id).ok();
        found
            .and_then(|slot| self.skips.get(slot))
            .map_or(prev, |&(_, jump)| Val(jump))
    }

    fn leap(&self, prev: Val) -> Val {
        let near = self.skip(prev);
        let far = self.skip(near);
        let (p, n) = (self.app_arity(prev), self.app_arity(near));
        if p.saturating_sub(n) == n.saturating_sub(self.app_arity(far)) {
            far
        } else {
            prev
        }
    }

    pub fn extend_args(&self, mut at: Val, out: &mut Vec<Val>) -> Result<(), Code> {
        let need = self.app_arity(at);
        if need > out.capacity().wrapping_sub(out.len()) {
            #[cfg(test)]
            if heap_reserve_probe::take(heap_reserve_probe::Target::OutArgs) {
                return Err(Fail::Nodes.into());
            }
            grow_vec(out, need)?;
        }
        while let Cell::AppStep { prev, arg, .. } = self.cell(at) {
            out.push(arg);
            at = prev;
        }
        out.extend_from_slice(self.args(at));
        Ok(())
    }

    fn extend_args_from(
        &self,
        mut at: Val,
        mut skip: usize,
        out: &mut Vec<Val>,
    ) -> Result<(), Code> {
        let need = self.app_arity(at).saturating_sub(skip);
        if need > out.capacity().wrapping_sub(out.len()) {
            #[cfg(test)]
            if heap_reserve_probe::take(heap_reserve_probe::Target::OutArgs) {
                return Err(Fail::Nodes.into());
            }
            grow_vec(out, need)?;
        }
        while let Cell::AppStep { prev, arg, .. } = self.cell(at) {
            if skip == 0 {
                out.push(arg);
            } else {
                skip = skip.wrapping_sub(1);
            }
            at = prev;
        }
        if let Some(slice) = self.args(at).get(skip..) {
            out.extend_from_slice(slice);
        }
        Ok(())
    }

    #[must_use]
    pub fn app_arg_within(&self, mut cur: Val, goal: Val, room: u64) -> (bool, u64) {
        let (mut past, mut used) = (0_usize, 0_u64);
        loop {
            used = used.saturating_add(1);
            if used > room {
                return (false, used);
            }
            match self.step_app_cursor(&mut cur, &mut past) {
                None => return (false, used),
                Some(arg) if arg == goal => return (true, used),
                Some(_) => {}
            }
        }
    }

    pub fn step_app_cursor(&self, cur: &mut Val, past: &mut usize) -> Option<Val> {
        match self.cell(*cur) {
            Cell::AppStep { prev, arg, .. } => {
                *cur = prev;
                Some(arg)
            }
            Cell::App { .. } => {
                let arg = self.args(*cur).get(*past).copied()?;
                *past = past.wrapping_add(1);
                Some(arg)
            }
            _ => None,
        }
    }

    pub fn peel_app_steps_chunk(
        &self,
        mut cur: Val,
        out: &mut Vec<Val>,
        cached: impl Fn(Val) -> Val,
    ) -> Result<(Val, Val, usize), Code> {
        let orig = out.len();
        let mut walked = 0_usize;
        while walked < 8
            && let Cell::AppStep { prev, arg, .. } = self.cell(cur)
        {
            if out.len() == out.capacity() {
                #[cfg(test)]
                if heap_reserve_probe::take(heap_reserve_probe::Target::OutArgs) {
                    out.truncate(orig);
                    return Err(Fail::Nodes.into());
                }
                if let Err(err) = grow_vec(out, 1) {
                    out.truncate(orig);
                    return Err(err);
                }
            }
            walked = walked.wrapping_add(1);
            out.push(arg);
            let known = cached(prev);
            if known != Val::NONE {
                return Ok((prev, known, walked));
            }
            cur = prev;
        }
        Ok((cur, Val::NONE, walked))
    }

    #[must_use]
    pub fn app_suffix_eq(&self, mut actual: Val, mut past: usize, known: Val) -> bool {
        if past == 0 {
            return actual == known;
        }
        while past > 0 {
            match self.cell(actual) {
                Cell::AppStep { prev, .. } => {
                    actual = prev;
                    past = past.wrapping_sub(1);
                }
                Cell::App { .. } => {
                    let Some(rest) = self.args(actual).get(past..) else {
                        return false;
                    };
                    return self.head(known) == self.head(actual) && self.args(known) == rest;
                }
                _ => return false,
            }
        }
        actual == known
    }

    #[inline]
    pub fn apply(&mut self, function: Val, args: &[Val]) -> Result<Val, Code> {
        let Some((&first, rest)) = args.split_first() else {
            return Ok(function);
        };
        let slot = self.slot(function);
        let (cell, head) = (slot.cell, slot.head);
        match cell {
            Cell::AppStep { .. } => self.apply_steps(function, args),
            Cell::App { start, count } => {
                if rest.is_empty()
                    && count == 1
                    && let Some(&prev) = self.args.get(index(start))
                {
                    return self.intern_app2(head, first, prev);
                }
                if index(count).saturating_add(args.len()) > FLAT_APP_LIMIT {
                    return self.apply_over_flat(function, count, args);
                }
                self.apply_more(function, args)
            }
            _ => match *args {
                [a] => self.intern_app1(function, a),
                [a, b] => self.intern_app2(function, a, b),
                [a, b, c] => self.intern_fixed(function, [a, b, c]),
                [a, b, c, d] => self.intern_fixed(function, [a, b, c, d]),
                _ => self.intern_app_n(function, args),
            },
        }
    }

    #[inline]
    pub(super) fn apply_short(
        &mut self,
        function: Val,
        args: &[Val; SHORT_APP],
        count: usize,
    ) -> Result<Val, Code> {
        match (count, args) {
            (1, &[a, ..]) => self.intern_app1(function, a),
            (2, &[a, b, ..]) => self.intern_app2(function, a, b),
            (3, _) => self.apply_first::<3>(function, args),
            (4, _) => self.apply_first::<4>(function, args),
            (5, _) => self.apply_first::<5>(function, args),
            (6, _) => self.apply_first::<6>(function, args),
            (7, _) => self.apply_first::<7>(function, args),
            _ => self.apply(function, args.get(..count).ok_or(Fail::Invalid)?),
        }
    }

    #[inline]
    fn apply_first<const N: usize>(&mut self, function: Val, args: &[Val]) -> Result<Val, Code> {
        let &own = args.first_chunk::<N>().ok_or(Fail::Invalid)?;
        self.intern_fixed(function, own)
    }

    #[inline]
    pub fn app(&mut self, f: Val, a: Val) -> Result<Val, Code> {
        let slot = self.slot(f);
        let (cell, head) = (slot.cell, slot.head);
        match cell {
            Cell::AppStep { .. } => self.intern_app_step(f, a),
            Cell::App { start, count } => {
                if count == 1
                    && let Some(&prev) = self.args.get(index(start))
                {
                    return self.intern_app2(head, a, prev);
                }
                if index(count) >= FLAT_APP_LIMIT {
                    return self.intern_app_step(f, a);
                }
                self.apply_more(f, &[a])
            }
            _ => self.intern_app1(f, a),
        }
    }

    #[inline]
    fn apply_steps(&mut self, mut acc: Val, args: &[Val]) -> Result<Val, Code> {
        for &arg in args.iter().rev() {
            acc = self.intern_app_step(acc, arg)?;
        }
        Ok(acc)
    }

    #[inline(never)]
    fn apply_over_flat(&mut self, function: Val, count: u32, args: &[Val]) -> Result<Val, Code> {
        let own = index(count);
        if own >= FLAT_APP_LIMIT {
            return self.apply_steps(function, args);
        }
        let need = FLAT_APP_LIMIT.saturating_sub(own);
        let split = args.len().saturating_sub(need);
        let (front, fill) = args.split_at(split);
        let base = self.apply_more(function, fill)?;
        self.apply_steps(base, front)
    }

    #[inline(never)]
    fn apply_more(&mut self, function: Val, args: &[Val]) -> Result<Val, Code> {
        let mut whole = core::mem::take(&mut self.joined);
        whole.clear();
        let reserved = {
            let prev = self.args(function);
            args.len()
                .checked_add(prev.len())
                .ok_or_else(|| Fail::Nodes.into())
                .and_then(|need| {
                    reserve_joined(&mut whole, need)?;
                    whole.extend_from_slice(args);
                    whole.extend_from_slice(prev);
                    Ok(())
                })
        };
        let result = reserved.and_then(|()| {
            let head = self.head(function);
            match whole.as_slice() {
                [] => Ok(head),
                &[a0] => self.intern_app1(head, a0),
                &[a0, a1] => self.intern_app2(head, a0, a1),
                _ => self.intern_app_flat(head, &whole),
            }
        });
        self.joined = whole;
        result
    }

    pub fn prefix(&mut self, at: Val, count: usize) -> Result<Val, Code> {
        let head = self.head(at);
        if count == 0 {
            return Ok(head);
        }
        let own_len = self.app_arity(at);
        if count >= own_len {
            return Ok(at);
        }
        if count >= FLAT_APP_LIMIT {
            let cur = self.ancestor(at, count);
            if self.app_arity(cur) != count {
                return Err(Fail::Invalid.into());
            }
            return Ok(cur);
        }
        let mut first = core::mem::take(&mut self.joined);
        first.clear();
        let skip = own_len.wrapping_sub(count);
        let result = (|| {
            reserve_joined(&mut first, count)?;
            self.extend_args_from(at, skip, &mut first)?;
            self.apply(head, &first)
        })();
        self.joined = first;
        result
    }

    #[inline]
    fn intern_fixed<const N: usize>(&mut self, head: Val, args: [Val; N]) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_app_n(head, &args);
        let (slots, pool) = (&self.slots, &self.args);
        let found = self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let Cell::App { start, count } = slot.cell else {
                return false;
            };
            slot.head == head
                && index(count) == N
                && pool.get(index(start)..).and_then(<[Val]>::first_chunk) == Some(&args)
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app_fixed(at, hash, head, args),
        }
    }

    #[inline(never)]
    fn new_app_fixed<const N: usize>(
        &mut self,
        at: usize,
        hash: u32,
        head: Val,
        args: [Val; N],
    ) -> Result<Val, Code> {
        hit(Event::AppNew);
        let mut level = self.level(head);
        for arg in args {
            level = level.max(self.level(arg));
        }
        let start = self.args.len();
        if start.saturating_add(N) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let (Ok(start), Ok(count)) = (u32::try_from(start), u32::try_from(N)) else {
            return Err(Fail::Nodes.into());
        };
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count }, level, head),
            &args,
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    #[inline]
    fn intern_app1(&mut self, head: Val, arg: Val) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_pair(head.0, arg.0);
        if let Some(id) = self.app1_l1.get(hash, head.0, arg.0) {
            return Ok(Val(id));
        }
        let (slots, pool) = (&self.slots, &self.args);
        let found = self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let Cell::App { start, count: 1 } = slot.cell else {
                return false;
            };
            slot.head == head && pool.get(index(start)) == Some(&arg)
        });
        match found {
            Ok(id) => {
                self.app1_l1.set(hash, head.0, arg.0, id);
                Ok(Val(id))
            }
            Err(at) => {
                let made = self.new_app1(at, hash, head, arg)?;
                self.app1_l1.set(hash, head.0, arg.0, made.0);
                Ok(made)
            }
        }
    }

    #[inline(never)]
    fn new_app1(&mut self, at: usize, hash: u32, head: Val, arg: Val) -> Result<Val, Code> {
        hit(Event::AppNew);
        let level = self.level(head).max(self.level(arg));
        let start = u32::try_from(self.args.len()).map_err(|_| Fail::Nodes)?;
        if self.args.len().saturating_add(1) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_one(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count: 1 }, level, head),
            arg,
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    #[inline]
    fn intern_app2(&mut self, head: Val, a0: Val, a1: Val) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_triple(head.0, a0.0, a1.0);
        let (slots, pool) = (&self.slots, &self.args);
        let found = self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let Cell::App { start, count: 2 } = slot.cell else {
                return false;
            };
            let s = index(start);
            slot.head == head && pool.get(s..s.wrapping_add(2)) == Some(&[a0, a1])
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app2(at, hash, head, a0, a1),
        }
    }

    #[inline(never)]
    fn new_app2(&mut self, at: usize, hash: u32, head: Val, a0: Val, a1: Val) -> Result<Val, Code> {
        hit(Event::AppNew);
        let level = self.level(head).max(self.level(a0)).max(self.level(a1));
        let start = u32::try_from(self.args.len()).map_err(|_| Fail::Nodes)?;
        if self.args.len().saturating_add(2) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count: 2 }, level, head),
            &[a0, a1],
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    fn intern_app_n(&mut self, head: Val, args: &[Val]) -> Result<Val, Code> {
        if args.len() > FLAT_APP_LIMIT {
            let split = args.len().saturating_sub(FLAT_APP_LIMIT);
            let (front, tail) = args.split_at(split);
            let base = self.intern_app_flat(head, tail)?;
            return self.apply_steps(base, front);
        }
        self.intern_app_flat(head, args)
    }

    fn intern_app_flat(&mut self, head: Val, args: &[Val]) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_app_n(head, args);
        let (slots, pool) = (&self.slots, &self.args);
        let count = u32::try_from(args.len()).map_err(|_| Fail::Nodes)?;
        let found = self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let Cell::App { start, count: own } = slot.cell else {
                return false;
            };
            let s = index(start);
            slot.head == head
                && own == count
                && pool.get(s..s.wrapping_add(args.len())) == Some(args)
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app_n(at, hash, count, head, args),
        }
    }

    #[inline]
    fn intern_app_step(&mut self, prev: Val, arg: Val) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_tagged_pair(KIND_APP_STEP, prev.0, arg.0);
        let slots = &self.slots;
        let found = self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| {
                matches!(s.cell, Cell::AppStep { prev: p, arg: a, .. } if p == prev && a == arg)
            })
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app_step(at, hash, prev, arg),
        }
    }

    #[inline(never)]
    fn new_app_step(&mut self, at: usize, hash: u32, prev: Val, arg: Val) -> Result<Val, Code> {
        hit(Event::AppNew);
        let prev_slot = self.slot(prev);
        let (prev_count, head, prev_level) = match prev_slot.cell {
            Cell::App { count, .. } | Cell::AppStep { count, .. } => {
                (count, prev_slot.head, prev_slot.level)
            }
            _ => return Err(Fail::Invalid.into()),
        };
        let count = prev_count.checked_add(1).ok_or(Fail::Nodes)?;
        let level = prev_level.max(self.level(arg));
        let id = self.can_push_slot(level)?;
        let jump = self.leap(prev);
        push_slot_and_one(
            &mut self.slots,
            &mut self.skips,
            make_slot(id, Cell::AppStep { prev, arg, count }, level, head),
            (id, jump.0),
            #[cfg(test)]
            heap_reserve_probe::Target::Skips,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    #[inline(never)]
    fn new_app_n(
        &mut self,
        at: usize,
        hash: u32,
        count: u32,
        head: Val,
        args: &[Val],
    ) -> Result<Val, Code> {
        hit(Event::AppNew);
        let mut level = self.level(head);
        for &arg in args {
            level = level.max(self.level(arg));
        }
        let start = u32::try_from(self.args.len()).map_err(|_| Fail::Nodes)?;
        if self.args.len().saturating_add(args.len()) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count }, level, head),
            args,
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    pub fn make(&mut self, cell: Cell) -> Result<Val, Code> {
        let (kind, a, b, level) = match cell {
            Cell::Local { level, ty } => {
                self.held(ty)?;
                return self.local_at(level, ty, self.level(ty));
            }
            Cell::Proj { name, idx, value } => {
                let level = self.level(value);
                let hash = hash_triple(name.0, idx, value.0);
                let slots = &self.slots;
                let at = match self.known.seek(hash, |id| {
                    slots.get(index(id)).is_some_and(|s| s.cell == cell)
                }) {
                    Ok(id) => return Ok(Val(id)),
                    Err(at) => at,
                };
                let id = self.push_slot(cell, level, Val::NONE)?;
                self.known.put(at, hash, id);
                return Ok(Val(id));
            }
            Cell::Const { name, levels } => {
                if !self.terms.has_levels(levels) {
                    return Err(Fail::Invalid.into());
                }
                (KIND_CONST, name.0, levels, Reach::EMPTY)
            }
            Cell::Sort(level) => (KIND_SORT, level.0, 0, Reach::EMPTY),
            Cell::Nat(id) => {
                if self.terms.nat_value(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_NAT, id, 0, Reach::EMPTY)
            }
            Cell::Str(id) => {
                if self.terms.text(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_STR, id, 0, Reach::EMPTY)
            }
            Cell::Bytes(id) => {
                if self.terms.text(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_BYTES, id, 0, Reach::EMPTY)
            }
            Cell::PiOf(value) => (KIND_PI_OF, value.0, 0, self.level(value)),
            Cell::Erased => (KIND_ERASED, 0, 0, Reach::EMPTY),
            Cell::Void
            | Cell::App { .. }
            | Cell::AppStep { .. }
            | Cell::Lam { .. }
            | Cell::Pi { .. }
            | Cell::Thunk { .. } => {
                return Err(Fail::Invalid.into());
            }
        };
        let hash = hash_tagged_pair(kind, a, b);
        if let Some(id) = self.cell_l1.get(hash, kind, a, b) {
            return Ok(Val(id));
        }
        let slots = &self.slots;
        let at = match self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| s.cell == cell)
        }) {
            Ok(id) => {
                self.cell_l1.set(hash, kind, a, b, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = self.push_slot(cell, level, Val::NONE)?;
        self.known.put(at, hash, id);
        self.cell_l1.set(hash, kind, a, b, id);
        Ok(Val(id))
    }

    #[inline]
    pub fn erased(&mut self) -> Result<Val, Code> {
        self.make(Cell::Erased)
    }

    #[must_use]
    pub fn has_erased(&self) -> bool {
        let hash = hash_tagged_pair(KIND_ERASED, 0, 0);
        self.cell_l1.get(hash, KIND_ERASED, 0, 0).is_some()
            || self
                .known
                .seek(hash, |id| {
                    self.slots
                        .get(index(id))
                        .is_some_and(|s| s.cell == Cell::Erased)
                })
                .is_ok()
    }

    #[cfg(test)]
    pub fn local(&mut self, level: u32, ty: Val) -> Result<Val, Code> {
        self.held(ty)?;
        let own = if ty == Val::NONE {
            Reach::EMPTY
        } else {
            self.level(ty)
        };
        self.local_at(self.position(level), ty, own)
    }

    #[cfg(test)]
    pub(super) const fn position(&self, level: u32) -> u32 {
        if level >= Reach::APART || self.slotted() && level < Reach::SLOTS {
            level
        } else {
            Reach::APART.wrapping_add(level)
        }
    }

    pub const fn scatter(&mut self, on: bool) {
        self.epoch = if on {
            self.epoch | SLOTTED
        } else {
            self.epoch & !SLOTTED
        };
    }

    #[inline]
    const fn slotted(&self) -> bool {
        self.epoch & SLOTTED != 0
    }

    #[inline]
    const fn vacant(&self, used: Reach, ty: Val) -> u32 {
        if self.slotted() {
            used.vacant(ty)
        } else {
            used.max(Reach::UNIQUE).vacant(ty)
        }
    }

    #[inline]
    pub fn fresh(&mut self, used: Reach, ty: Val) -> Result<Val, Code> {
        let own = self.level(ty);
        if !own.within(used) {
            return Err(Fail::Invalid.into());
        }
        self.local_at(self.vacant(used, ty), ty, own)
    }

    #[must_use]
    #[inline]
    pub fn bound_level(&self, local: Val) -> Reach {
        if local == Val::NONE {
            Reach::EMPTY
        } else {
            self.level(local)
        }
    }

    #[must_use]
    pub fn sought(&self, vars: &[TermId]) -> Option<Reach> {
        let levels = vars.iter().map(|&var| self.terms.level(var));
        levels.reduce(Reach::either)
    }

    #[must_use]
    pub fn mark(&self, local: Val) -> Reach {
        match self.cell(local) {
            Cell::Local { level, .. } => Reach::at(level).unwrap_or(Reach::EMPTY),
            _ => Reach::EMPTY,
        }
    }

    fn local_at(&mut self, level: u32, ty: Val, own: Reach) -> Result<Val, Code> {
        let cell = Cell::Local { level, ty };
        let next = own.max(Reach::at(level).ok_or(Fail::Nodes)?);
        if !self.share_locals() {
            let id = self.push_slot(cell, next, Val::NONE)?;
            return Ok(Val(id));
        }
        let hash = hash_tagged_pair(KIND_LOCAL, level, ty.0);
        if let Some(id) = self.cell_l1.get(hash, KIND_LOCAL, level, ty.0) {
            return Ok(Val(id));
        }
        let slots = &self.slots;
        let at = match self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| s.cell == cell)
        }) {
            Ok(id) => {
                self.cell_l1.set(hash, KIND_LOCAL, level, ty.0, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = self.push_slot(cell, next, Val::NONE)?;
        self.known.put(at, hash, id);
        self.cell_l1.set(hash, KIND_LOCAL, level, ty.0, id);
        Ok(Val(id))
    }

    #[inline]
    fn held(&self, value: Val) -> Result<(), Code> {
        if index(value.0) < self.slots.len() {
            Ok(())
        } else {
            Err(Fail::Invalid.into())
        }
    }

    #[inline]
    fn usable(&self, term: TermId, scope: &Scope) -> Result<Term, Code> {
        self.live(scope)?;
        let info = self.terms.known(term).ok_or(Fail::Invalid)?;
        Ok(*info)
    }

    #[must_use]
    #[inline]
    pub const fn vars_len(&self) -> usize {
        self.vars.len().wrapping_sub(LANE)
    }

    #[inline]
    pub fn truncate_vars(&mut self, len: usize) {
        let len = len.wrapping_add(LANE);
        self.vars.truncate(len);
        if let Some((start, count, _)) = self.cached_chain
            && start.saturating_add(index(count)) > len
        {
            self.cached_chain = None;
        }
    }

    #[inline]
    pub(super) const fn current(&self, scope: &Scope) -> bool {
        scope.epoch == self.epoch || scope.epoch == UNOPENED && scope.root == 0 && scope.count == 0
    }

    #[inline]
    fn live(&self, scope: &Scope) -> Result<(), Code> {
        let rooted = index(scope.root) < self.roots.len();
        let linked = index(scope.context.wrapping_add(1)) <= self.contexts.len();
        if self.current(scope) && rooted && linked {
            Ok(())
        } else {
            Err(Fail::Invalid.into())
        }
    }

    #[inline]
    fn next_count(&self, scope: &Scope, value: Val) -> Result<u32, Code> {
        self.live(scope)?;
        self.held(value)?;
        let within = scope.top <= self.vars.len() && index(scope.count) <= scope.top;
        if scope.count != 0 && !within {
            return Err(Fail::Invalid.into());
        }
        scope.count.checked_add(1).ok_or_else(|| Fail::Nodes.into())
    }

    #[inline]
    fn push_reserved(&mut self, scope: &mut Scope, count: u32, value: Val) {
        if scope.top != self.vars.len() && scope.count != 0 {
            let start = scope.top.wrapping_sub(index(scope.count));
            self.vars.extend_from_within(start..scope.top);
        }
        self.vars.push(value);
        scope.top = self.vars.len();
        scope.count = count;
        scope.context = UNKNOWN;
        scope.epoch = self.epoch;
    }

    #[inline]
    fn push(&mut self, scope: &mut Scope, count: u32, value: Val) -> Result<(), Code> {
        if scope.top != self.vars.len() && scope.count != 0 {
            let need = index(scope.count).checked_add(1).ok_or(Fail::Nodes)?;
            reserve_vars(&mut self.vars, need)?;
            let start = scope.top.wrapping_sub(index(scope.count));
            self.vars.extend_from_within(start..scope.top);
            self.vars.push(value);
        } else {
            push_one(
                &mut self.vars,
                value,
                #[cfg(test)]
                heap_reserve_probe::Target::Vars,
            )?;
        }
        scope.top = self.vars.len();
        scope.count = count;
        scope.context = UNKNOWN;
        scope.epoch = self.epoch;
        Ok(())
    }

    #[inline]
    pub fn bind(&mut self, scope: &Scope, value: Val) -> Result<Scope, Code> {
        let mut inner = *scope;
        self.extend(&mut inner, value)?;
        Ok(inner)
    }

    #[inline(never)]
    pub fn extend(&mut self, scope: &mut Scope, value: Val) -> Result<(), Code> {
        let count = self.next_count(scope, value)?;
        self.push(scope, count, value)
    }

    #[inline]
    pub fn frame(&self, closure: Val) -> Result<Frame, Code> {
        self.opened(closure).map(Frame)
    }

    pub fn root_frame(&self, root: u32) -> Result<Frame, Code> {
        let scope = self.scope(root)?;
        let top = self.vars.len();
        Ok(Frame(Scope { top, ..scope }))
    }

    #[inline]
    pub fn grow(&mut self, frame: &mut Frame, value: Val) -> Result<(), Code> {
        let scope = &mut frame.0;
        if scope.epoch != self.epoch || scope.top != self.vars.len() {
            return self.extend(scope, value);
        }
        self.held(value)?;
        let count = scope.count.checked_add(1).ok_or(Fail::Nodes)?;
        push_one(
            &mut self.vars,
            value,
            #[cfg(test)]
            heap_reserve_probe::Target::Vars,
        )?;
        scope.count = count;
        scope.context = UNKNOWN;
        scope.top = self.vars.len();
        Ok(())
    }

    #[inline]
    pub(super) fn grow_all(&mut self, frame: &mut Frame, values: &[Val]) -> Result<(), Code> {
        let scope = &mut frame.0;
        let added = u32::try_from(values.len()).map_err(|_| Fail::Nodes)?;
        let count = scope.count.checked_add(added).ok_or(Fail::Nodes)?;
        let held = values.iter().all(|value| index(value.0) < self.slots.len());
        if !held || scope.epoch != self.epoch || scope.top != self.vars.len() {
            return Err(Fail::Invalid.into());
        }
        if values.is_empty() {
            return Ok(());
        }
        reserve_vars(&mut self.vars, values.len())?;
        self.vars.extend(values.iter().rev());
        scope.count = count;
        scope.context = UNKNOWN;
        scope.top = self.vars.len();
        Ok(())
    }

    pub fn bind_pair(
        &mut self,
        scope: &mut Scope,
        other: &mut Scope,
        value: Val,
    ) -> Result<(), Code> {
        self.live(other)?;
        if scope.count != other.count || scope.count != 0 && scope.top != other.top {
            return Err(Fail::Invalid.into());
        }
        self.extend(scope, value)?;
        (other.top, other.count) = (scope.top, scope.count);
        other.context = UNKNOWN;
        Ok(())
    }

    pub fn deepen(&mut self, scope: &Scope, value: Val) -> Result<Scope, Code> {
        let count = self.next_count(scope, value)?;
        let need = vars_push_need(scope, self.vars.len())?;
        reserve_vars(&mut self.vars, need)?;
        let context = if scope.context == UNKNOWN {
            UNKNOWN
        } else {
            self.link(scope.context, value)?
        };
        let mut inner = *scope;
        self.push_reserved(&mut inner, count, value);
        Ok(Scope { context, ..inner })
    }

    pub fn deepen_pair(
        &mut self,
        scope: &Scope,
        frame: &mut Scope,
        value: Val,
    ) -> Result<Scope, Code> {
        self.live(frame)?;
        let frame_count = frame.count.checked_add(1).ok_or(Fail::Nodes)?;
        let count = self.next_count(scope, value)?;
        let need = vars_push_need(scope, self.vars.len())?;
        let (context, frame_context) = if frame.context == scope.context {
            reserve_vars(&mut self.vars, need)?;
            let context = if scope.context == UNKNOWN {
                UNKNOWN
            } else {
                self.link(scope.context, value)?
            };
            (context, context)
        } else if scope.context == UNKNOWN {
            reserve_vars(&mut self.vars, need)?;
            let frame_context = self.link(frame.context, value)?;
            (UNKNOWN, frame_context)
        } else if frame.context == UNKNOWN {
            reserve_vars(&mut self.vars, need)?;
            let context = self.link(scope.context, value)?;
            (context, UNKNOWN)
        } else {
            let first = self.prepare_link(scope.context, value)?;
            let second = self.prepare_link(frame.context, value)?;
            let first_is_new = matches!(first, LinkPlan::New { .. });
            let second_is_new = matches!(second, LinkPlan::New { .. });
            let new_slots = usize::from(first_is_new).saturating_add(usize::from(second_is_new));
            let promote = self
                .anchor_ancestors_pair(self.plan_anchor_root(first), self.plan_anchor_root(second));
            if self
                .mandatory_contexts()
                .saturating_add(promote)
                .saturating_add(new_slots)
                > self.max_nodes()
            {
                return Err(Fail::Nodes.into());
            }
            let (base_id, rehashed) = if new_slots > 0 {
                let total = self
                    .contexts
                    .len()
                    .checked_add(new_slots)
                    .ok_or(Fail::Nodes)?;
                if total > index(ID_LIMIT) {
                    return Err(Fail::Nodes.into());
                }
                let base_id = u32::try_from(self.contexts.len()).map_err(|_| Fail::Nodes)?;
                if new_slots > self.contexts.capacity().wrapping_sub(self.contexts.len()) {
                    #[cfg(test)]
                    if heap_reserve_probe::take(heap_reserve_probe::Target::Contexts) {
                        return Err(Fail::Nodes.into());
                    }
                    grow_vec(&mut self.contexts, new_slots)?;
                }
                #[cfg(test)]
                if heap_reserve_probe::take(heap_reserve_probe::Target::KnownContexts) {
                    return Err(Fail::Nodes.into());
                }
                let Some(rehashed) = self.known_contexts.try_reserve_for(new_slots) else {
                    return Err(Fail::Nodes.into());
                };
                (base_id, rehashed)
            } else {
                (0, false)
            };
            reserve_vars(&mut self.vars, need)?;
            let context = self.commit_link_plan(first, !rehashed, base_id)?;
            let second_id = base_id.wrapping_add(u32::from(first_is_new));
            let frame_context =
                self.commit_link_plan(second, !rehashed && !first_is_new, second_id)?;
            (context, frame_context)
        };
        let mut inner = *scope;
        self.push_reserved(&mut inner, count, value);
        frame.top = inner.top;
        frame.count = frame_count;
        frame.context = frame_context;
        Ok(Scope { context, ..inner })
    }

    #[inline]
    fn mandatory_contexts(&self) -> usize {
        self.contexts
            .len()
            .saturating_sub(index(self.anchor_contexts))
    }

    #[inline]
    fn anchor_cap(&self) -> usize {
        self.max_nodes()
            .clamp(CTX_MOST_KEPT, ANCHOR_CONTEXT_CAP)
            .min(index(ID_LIMIT).saturating_sub(self.max_nodes()))
    }

    #[cfg(test)]
    #[must_use]
    pub(super) fn anchor_cap_for_test(max_nodes: u32) -> usize {
        let clamped = index(max_nodes.min(ID_LIMIT));
        clamped
            .clamp(CTX_MOST_KEPT, ANCHOR_CONTEXT_CAP)
            .min(index(ID_LIMIT).saturating_sub(clamped))
    }

    #[cfg(test)]
    pub(super) const fn set_max_nodes_for_test(&mut self, max_nodes: u32) {
        self.max_nodes_and_share = Self::pack_config(max_nodes, self.share_locals());
    }

    #[cfg(test)]
    #[must_use]
    pub(super) const fn contexts_len(&self) -> usize {
        self.contexts.len()
    }

    #[cfg(test)]
    #[must_use]
    pub(super) const fn known_contexts_stats(&self) -> (usize, usize, u32) {
        (
            self.known_contexts.size(),
            self.known_contexts.len(),
            self.known_contexts.stamp,
        )
    }

    #[cfg(test)]
    pub(super) fn known_contexts_seek(&self, parent: u32, value: Val) -> Result<u32, usize> {
        self.known_contexts.seek(parent, value.0)
    }

    #[cfg(test)]
    #[must_use]
    pub(super) const fn anchor_contexts(&self) -> u32 {
        self.anchor_contexts
    }

    #[cfg(test)]
    #[must_use]
    pub(super) fn anchor_context_cap(&self) -> usize {
        self.anchor_cap()
    }

    fn anchor_ancestors(&self, mut at: u32) -> usize {
        let mut count = 0_usize;
        while at != 0 {
            let Some(ctx) = self.contexts.get(index(at)) else {
                break;
            };
            if !ctx.is_anchor() {
                break;
            }
            count = count.saturating_add(1);
            at = ctx.parent;
        }
        count
    }

    fn anchor_ancestors_pair(&self, mut a: u32, mut b: u32) -> usize {
        let mut count = 0_usize;
        while a != 0 || b != 0 {
            let ca = if a != 0 {
                self.contexts.get(index(a)).filter(|ctx| ctx.is_anchor())
            } else {
                None
            };
            let cb = if b != 0 {
                self.contexts.get(index(b)).filter(|ctx| ctx.is_anchor())
            } else {
                None
            };
            match (ca, cb) {
                (None, None) => break,
                (Some(xa), None) => {
                    count = count.saturating_add(1);
                    a = xa.parent;
                    b = 0;
                }
                (None, Some(xb)) => {
                    count = count.saturating_add(1);
                    a = 0;
                    b = xb.parent;
                }
                (Some(xa), Some(xb)) => {
                    count = count.saturating_add(1);
                    if a == b {
                        a = xa.parent;
                        b = 0;
                    } else if xa.depth >= xb.depth {
                        a = xa.parent;
                    } else {
                        b = xb.parent;
                    }
                }
            }
        }
        count
    }

    fn plan_anchor_root(&self, plan: LinkPlan) -> u32 {
        match plan {
            LinkPlan::Existing(id) => {
                if self
                    .contexts
                    .get(index(id))
                    .is_some_and(|ctx| ctx.is_anchor())
                {
                    id
                } else {
                    0
                }
            }
            LinkPlan::New { ctx, .. } => ctx.parent,
        }
    }

    fn prepare_link(&self, parent: u32, value: Val) -> Result<LinkPlan, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => Ok(LinkPlan::Existing(id)),
            Err(at) => {
                let id = self.contexts.len();
                if id >= index(ID_LIMIT) {
                    return Err(Fail::Nodes.into());
                }
                let _ = u32::try_from(id).map_err(|_| Fail::Nodes)?;
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let depth = parent_ctx.depth.checked_add(1).ok_or(Fail::Nodes)?;
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                let level = parent_ctx.level().max(own).word();
                Ok(LinkPlan::New {
                    at,
                    ctx: Context {
                        parent,
                        jump,
                        depth,
                        value,
                        level,
                    },
                })
            }
        }
    }

    fn commit_link_plan(&mut self, plan: LinkPlan, fresh_at: bool, id: u32) -> Result<u32, Code> {
        match plan {
            LinkPlan::Existing(existing) => {
                if self
                    .contexts
                    .get(index(existing))
                    .is_some_and(|ctx| ctx.is_anchor())
                {
                    self.mark_mandatory(existing);
                }
                Ok(existing)
            }
            LinkPlan::New { at, ctx } => {
                let at = if fresh_at {
                    at
                } else {
                    match self.known_contexts.seek(ctx.parent, ctx.value.0) {
                        Ok(existing) => return Ok(existing),
                        Err(slot) => slot,
                    }
                };
                if !self.known_contexts.try_put(at, ctx.parent, ctx.value.0, id) {
                    return Err(Fail::Nodes.into());
                }
                self.mark_mandatory(ctx.parent);
                self.contexts.push(ctx);
                Ok(id)
            }
        }
    }

    fn mark_mandatory(&mut self, mut at: u32) {
        while at != 0 {
            let Some(ctx) = self.contexts.get_mut(index(at)) else {
                break;
            };
            if !ctx.is_anchor() {
                break;
            }
            ctx.clear_anchor();
            self.anchor_contexts = self.anchor_contexts.saturating_sub(1);
            at = ctx.parent;
        }
    }

    fn promote_anchor(&mut self, at: u32) -> Result<(), Code> {
        if !self
            .contexts
            .get(index(at))
            .is_some_and(|ctx| ctx.is_anchor())
        {
            return Ok(());
        }
        let needed = self.anchor_ancestors(at);
        if self.mandatory_contexts().saturating_add(needed) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        self.mark_mandatory(at);
        Ok(())
    }

    fn context_jump(&self, parent: u32, parent_ctx: Context) -> Result<u32, Code> {
        if parent == 0 {
            return Ok(0);
        }
        let j1 = self
            .contexts
            .get(index(parent_ctx.jump))
            .copied()
            .ok_or(Fail::Invalid)?;
        let j2 = self
            .contexts
            .get(index(j1.jump))
            .copied()
            .ok_or(Fail::Invalid)?;
        if parent_ctx.depth.wrapping_sub(j1.depth) == j1.depth.wrapping_sub(j2.depth) {
            Ok(j1.jump)
        } else {
            Ok(parent)
        }
    }

    fn link(&mut self, parent: u32, value: Val) -> Result<u32, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => {
                self.promote_anchor(id)?;
                Ok(id)
            }
            Err(at) => {
                let parent_needed = self.anchor_ancestors(parent);
                if self.mandatory_contexts().saturating_add(parent_needed) >= self.max_nodes()
                    || self.contexts.len() >= index(ID_LIMIT)
                {
                    return Err(Fail::Nodes.into());
                }
                let id = u32::try_from(self.contexts.len()).map_err(|_| Fail::Nodes)?;
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let depth = parent_ctx.depth.checked_add(1).ok_or(Fail::Nodes)?;
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                let level = parent_ctx.level().max(own).word();
                let next_ctx = Context {
                    parent,
                    jump,
                    depth,
                    value,
                    level,
                };
                if self.contexts.len() == self.contexts.capacity() {
                    #[cfg(test)]
                    if heap_reserve_probe::take(heap_reserve_probe::Target::Contexts) {
                        return Err(Fail::Nodes.into());
                    }
                    grow_vec(&mut self.contexts, 1)?;
                }
                #[cfg(test)]
                if heap_reserve_probe::take(heap_reserve_probe::Target::KnownContexts) {
                    return Err(Fail::Nodes.into());
                }
                if !self.known_contexts.try_put(at, parent, value.0, id) {
                    return Err(Fail::Nodes.into());
                }
                self.mark_mandatory(parent);
                self.contexts.push(next_ctx);
                Ok(id)
            }
        }
    }

    fn link_anchor(&mut self, parent: u32, value: Val) -> Result<Option<u32>, Code> {
        self.link_anchor_inner(parent, value, |map, at, parent, value, id| {
            map.try_put(at, parent, value, id)
        })
    }

    #[cfg(test)]
    pub(super) fn link_anchor_with(
        &mut self,
        parent: u32,
        value: Val,
        try_alloc: impl FnOnce(usize) -> bool,
    ) -> Result<Option<u32>, Code> {
        self.link_anchor_inner(parent, value, |map, at, parent, value, id| {
            map.try_put_with(at, parent, value, id, try_alloc)
        })
    }

    fn link_anchor_inner(
        &mut self,
        parent: u32,
        value: Val,
        put: impl FnOnce(&mut PairMap<CTX_MOST_KEPT>, usize, u32, u32, u32) -> bool,
    ) -> Result<Option<u32>, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => Ok(Some(id)),
            Err(at) => {
                let anchor_cap = self.anchor_cap();
                if index(self.anchor_contexts) >= anchor_cap
                    || self.contexts.len() >= index(ID_LIMIT)
                {
                    return Ok(None);
                }
                let Ok(id) = u32::try_from(self.contexts.len()) else {
                    return Ok(None);
                };
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let Some(depth) = parent_ctx.depth.checked_add(1) else {
                    return Ok(None);
                };
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                if own.word() >= ID_LIMIT {
                    return Ok(None);
                }
                let level = parent_ctx.level().max(own).word();
                if self.contexts.len() == self.contexts.capacity() {
                    let remaining = anchor_cap.saturating_sub(index(self.anchor_contexts));
                    let id_room = index(ID_LIMIT).saturating_sub(self.contexts.len());
                    let grow = self.contexts.len().max(64).min(remaining).min(id_room);
                    if grow == 0 || self.contexts.try_reserve_exact(grow).is_err() {
                        return Ok(None);
                    }
                }
                if !put(&mut self.known_contexts, at, parent, value.0, id) {
                    return Ok(None);
                }
                self.contexts.push(Context {
                    parent,
                    jump,
                    depth,
                    value,
                    level: level | ANCHOR_BIT,
                });
                self.anchor_contexts = self.anchor_contexts.saturating_add(1);
                Ok(Some(id))
            }
        }
    }

    pub fn extend_chain(&mut self, base: u32, values: &[Val]) -> Result<Option<u32>, Code> {
        if index(base) >= self.contexts.len() {
            return Err(Fail::Invalid.into());
        }
        if values.is_empty() {
            return Ok(Some(base));
        }
        for &value in values {
            self.held(value)?;
        }
        let mut at = base;
        for &value in values {
            let Some(next) = self.link_anchor(at, value)? else {
                return Ok(None);
            };
            at = next;
        }
        Ok(Some(at))
    }

    pub fn chain_scope(&self, root: u32, chain: u32, rewind: u32) -> Result<Scope, Code> {
        if index(root) >= self.roots.len() {
            return Err(Fail::Invalid.into());
        }
        let ctx = self.contexts.get(index(chain)).ok_or(Fail::Invalid)?;
        if rewind > ctx.depth {
            return Err(Fail::Invalid.into());
        }
        let rewound = if rewind == 0 {
            chain
        } else {
            self.walk_chain(chain, rewind)
        };
        let depth = self
            .contexts
            .get(index(rewound))
            .ok_or(Fail::Invalid)?
            .depth;
        let scope = if rewound == 0 {
            Scope {
                top: self.vars.len(),
                root,
                epoch: self.epoch,
                ..Scope::empty()
            }
        } else {
            Scope {
                top: self.vars.len(),
                count: 0,
                env: 0,
                mask: 0,
                extent: depth,
                root,
                context: UNKNOWN,
                chain: rewound,
                epoch: self.epoch,
            }
        };
        self.live(&scope)?;
        Ok(scope)
    }

    fn chain(&mut self, range: u32, scope: &Scope) -> Result<u32, Code> {
        if scope.env == 0 && scope.context != UNKNOWN {
            return Ok(scope.context);
        }
        if scope.env == 0
            && range <= scope.count
            && scope.top <= self.vars.len()
            && index(scope.count) <= scope.top
        {
            let start = scope.top.wrapping_sub(index(scope.count));
            let (mut at, done) = match self.cached_chain {
                Some((cs, cc, cid)) if cs == start => {
                    if cc == scope.count {
                        return Ok(cid);
                    }
                    if cc > scope.count {
                        return Ok(self.walk_chain(cid, cc.wrapping_sub(scope.count)));
                    }
                    (cid, index(cc))
                }
                _ => (0, 0),
            };
            let total = index(scope.count);
            for offset in done..total {
                let value = self
                    .vars
                    .get(start.wrapping_add(offset))
                    .copied()
                    .unwrap_or(Val::NONE);
                at = self.link(at, value)?;
            }
            self.cached_chain = Some((start, scope.count, at));
            return Ok(at);
        }
        let visible = scope.count.saturating_add(scope.extent);
        let (mut at, count) = if scope.chain != 0 && range <= visible {
            self.promote_anchor(scope.chain)?;
            (scope.chain, scope.count)
        } else {
            (0, range)
        };
        for idx in (0..count).rev() {
            at = self.link(at, self.read(scope, idx))?;
        }
        Ok(at)
    }

    fn context_level(&self, at: u32) -> Reach {
        self.contexts
            .get(index(at))
            .map_or(Reach::VOID, |context| context.level())
    }

    fn closure(&self, at: Val) -> Option<(TermId, u32)> {
        match self.cell(at) {
            Cell::Lam { term, env } | Cell::Pi { term, env } | Cell::Thunk { term, env } => {
                Some((term, env))
            }
            _ => None,
        }
    }

    pub fn opened(&self, closure: Val) -> Result<Scope, Code> {
        let (term, env) = self.closure(closure).ok_or(Fail::Invalid)?;
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let root = *self.pool.get(index(env)).ok_or(Fail::Nodes)?;
        let info = self.terms.get(term);
        let range = self.terms.range(term, info);
        let deep = is_deep(range);
        let first = index(env).wrapping_add(1);
        Ok(Scope {
            top: self.vars.len(),
            count: 0,
            env,
            mask: if deep { 0 } else { info.mask },
            extent: range,
            root,
            context: if env == 0 { 0 } else { UNKNOWN },
            chain: if deep {
                self.pool.get(first).copied().unwrap_or(0)
            } else {
                0
            },
            epoch: self.epoch,
        })
    }

    #[must_use]
    #[inline]
    pub fn peek(&self, scope: &Scope, idx: u32) -> Val {
        if self.current(scope) {
            self.read(scope, idx)
        } else {
            Val::NONE
        }
    }

    #[inline]
    const fn mix_far(state: u64, value: u64) -> u64 {
        (state.rotate_left(29) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    pub(super) fn fill_far_words(
        &self,
        scope: &Scope,
        near: u32,
        far_end: u32,
        out: &mut [u32],
        mut state: u64,
    ) -> u64 {
        if !self.current(scope) {
            for slot in out.iter_mut() {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let mut used = 0_usize;
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let mut local = near & bound;
        let top = scope.top.wrapping_sub(1);
        while local != 0 {
            let at = top.wrapping_sub(index(local.trailing_zeros()));
            let value = self.vars.get(at).copied().unwrap_or(Val::NONE).0;
            if let Some(slot) = out.get_mut(used) {
                *slot = value;
            }
            used = used.wrapping_add(1);
            state = Self::mix_far(state, u64::from(value));
            local &= local.wrapping_sub(1);
        }
        let mut outer = near & !bound;
        while outer != 0 {
            let idx = outer.trailing_zeros();
            let value = self.peek_env(scope, idx.wrapping_sub(scope.count)).0;
            if let Some(slot) = out.get_mut(used) {
                *slot = value;
            }
            used = used.wrapping_add(1);
            state = Self::mix_far(state, u64::from(value));
            outer &= outer.wrapping_sub(1);
        }
        if far_end <= NEAR {
            return state;
        }
        let vars_end = far_end.min(scope.count);
        if NEAR < vars_end {
            let count = index(vars_end.wrapping_sub(NEAR));
            let hi = scope.top.wrapping_sub(index(NEAR));
            let slice_ok = hi <= self.vars.len() && count <= hi;
            if slice_ok && let Some(src) = self.vars.get(hi.wrapping_sub(count)..hi) {
                for (&Val(value), slot) in src.iter().rev().zip(out.iter_mut().skip(used)) {
                    *slot = value;
                    state = Self::mix_far(state, u64::from(value));
                }
                used = used.saturating_add(count);
            } else {
                for idx in NEAR..vars_end {
                    let at = scope.top.wrapping_sub(index(idx)).wrapping_sub(1);
                    let value = self.vars.get(at).copied().unwrap_or(Val::NONE).0;
                    if let Some(slot) = out.get_mut(used) {
                        *slot = value;
                    }
                    used = used.wrapping_add(1);
                    state = Self::mix_far(state, u64::from(value));
                }
            }
        }
        let rest_start = NEAR.max(scope.count);
        if far_end <= rest_start {
            return state;
        }
        let Some(tail) = out.get_mut(used..) else {
            return state;
        };
        self.fill_far_env(scope, rest_start, far_end, tail, state)
    }

    #[inline(never)]
    fn fill_far_env(
        &self,
        scope: &Scope,
        rest_start: u32,
        far_end: u32,
        tail: &mut [u32],
        mut state: u64,
    ) -> u64 {
        let rest_count = index(far_end.wrapping_sub(rest_start));
        let offset = rest_start.wrapping_sub(scope.count);
        if scope.chain != 0 {
            let live_chain = index(scope.extent.saturating_sub(offset)).min(rest_count);
            let mut chain = if live_chain != 0 {
                self.walk_chain(scope.chain, offset)
            } else {
                0
            };
            let mut filled = 0_usize;
            for slot in tail.iter_mut().take(live_chain) {
                let Some(ctx) = (chain != 0)
                    .then(|| self.contexts.get(index(chain)))
                    .flatten()
                else {
                    break;
                };
                let value = ctx.value.0;
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
                chain = ctx.parent;
                filled = filled.wrapping_add(1);
            }
            for slot in tail
                .iter_mut()
                .skip(filled)
                .take(rest_count.saturating_sub(filled))
            {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let mut idx = rest_start;
        if idx < NEAR.saturating_add(scope.count) {
            let env_near_end = far_end.min(NEAR.saturating_add(scope.count));
            while idx < env_near_end
                && let Some(slot) = tail.get_mut(index(idx.wrapping_sub(rest_start)))
            {
                let value = self.peek_env(scope, idx.wrapping_sub(scope.count)).0;
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
                idx = idx.wrapping_add(1);
            }
        }
        if idx >= far_end {
            return state;
        }
        let done = index(idx.wrapping_sub(rest_start));
        let left = rest_count.saturating_sub(done);
        let Some(pool_tail) = tail.get_mut(done..) else {
            return state;
        };
        if scope.mask & FAR == 0 || offset.max(idx.wrapping_sub(scope.count)) >= scope.extent {
            for slot in pool_tail.iter_mut().take(left) {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let first_env = idx.wrapping_sub(scope.count);
        let live_env = index(scope.extent.saturating_sub(first_env)).min(left);
        let before = (scope.mask & !FAR)
            .count_ones()
            .wrapping_add(first_env.wrapping_sub(NEAR));
        let at = index(scope.env).wrapping_add(index(before)).wrapping_add(1);
        let avail = self.pool.len().saturating_sub(at).min(live_env);
        if let Some(src) = self.pool.get(at..at.saturating_add(avail)) {
            for (&value, slot) in src.iter().zip(pool_tail.iter_mut()) {
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
            }
        }
        for slot in pool_tail
            .iter_mut()
            .skip(avail)
            .take(left.saturating_sub(avail))
        {
            *slot = 0;
            state = Self::mix_far(state, 0);
        }
        state
    }

    pub(super) fn peek_range(
        &self,
        scope: &Scope,
        start: u32,
        end: u32,
    ) -> impl Iterator<Item = Val> + '_ {
        let scope = *scope;
        let live = self.current(&scope);
        let mut idx = start;
        let mut chain = if live && scope.chain != 0 && end > start && end > scope.count {
            let first = start.max(scope.count);
            let offset = first.wrapping_sub(scope.count);
            if offset < scope.extent {
                self.walk_chain(scope.chain, offset)
            } else {
                0
            }
        } else {
            0
        };
        core::iter::from_fn(move || {
            if idx >= end {
                return None;
            }
            let cur = idx;
            idx = idx.wrapping_add(1);
            if !live {
                return Some(Val::NONE);
            }
            if cur < scope.count {
                let at = scope.top.wrapping_sub(index(cur)).wrapping_sub(1);
                return Some(self.vars.get(at).copied().unwrap_or(Val::NONE));
            }
            if scope.chain != 0 {
                let offset = cur.wrapping_sub(scope.count);
                if offset >= scope.extent || chain == 0 {
                    return Some(Val::NONE);
                }
                let Some(ctx) = self.contexts.get(index(chain)) else {
                    chain = 0;
                    return Some(Val::NONE);
                };
                chain = ctx.parent;
                return Some(ctx.value);
            }
            Some(self.peek_env(&scope, cur.wrapping_sub(scope.count)))
        })
    }

    #[inline]
    pub(super) fn read(&self, scope: &Scope, idx: u32) -> Val {
        if idx < scope.count {
            let at = scope.top.wrapping_sub(index(idx)).wrapping_sub(1);
            return self.vars.get(at).copied().unwrap_or(Val::NONE);
        }
        self.captured(scope, idx.wrapping_sub(scope.count))
    }

    #[inline(never)]
    fn captured(&self, scope: &Scope, idx: u32) -> Val {
        self.peek_env(scope, idx)
    }

    fn walk_chain(&self, chain: u32, steps: u32) -> u32 {
        let mut at = chain;
        let mut left = steps;
        while left != 0 && at != 0 {
            let Some(ctx) = self.contexts.get(index(at)) else {
                return 0;
            };
            let jump_depth = self.contexts.get(index(ctx.jump)).map_or(0, |j| j.depth);
            let span = ctx.depth.saturating_sub(jump_depth);
            if span != 0 && span <= left {
                at = ctx.jump;
                left = left.wrapping_sub(span);
            } else {
                at = ctx.parent;
                left = left.wrapping_sub(1);
            }
        }
        at
    }

    pub(super) fn eval_chain(
        &self,
        term: TermId,
        scope: &Scope,
        range: u32,
    ) -> Result<Option<u32>, Code> {
        if !term.is_base()
            || scope.count != 0 && (scope.top > self.vars.len() || index(scope.count) > scope.top)
        {
            return Ok(None);
        }
        let chain = self.capture_chain(scope, range);
        if chain.is_some() {
            self.usable(term, scope)?;
        }
        Ok(chain)
    }

    pub(super) fn capture_chain(&self, scope: &Scope, range: u32) -> Option<u32> {
        if scope.env != 0 || scope.context == UNKNOWN {
            return self.far_chain(scope, range);
        }
        if !self.current(scope)
            || range > scope.count
            || scope.top > self.vars.len()
            || index(scope.count) > scope.top
            || self.contexts.get(index(scope.context))?.depth != scope.count
        {
            return None;
        }
        let chain = self.walk_chain(scope.context, NEAR);
        (self.contexts.get(index(chain))?.depth >= range.checked_sub(NEAR)?).then_some(chain)
    }

    pub(super) fn far_chain(&self, scope: &Scope, range: u32) -> Option<u32> {
        let skip = NEAR.checked_sub(scope.count)?;
        if scope.chain == 0
            || !self.current(scope)
            || range > scope.count.saturating_add(scope.extent)
        {
            return None;
        }
        let chain = self.walk_chain(scope.chain, skip);
        let depth = self.contexts.get(index(chain))?.depth;
        (depth >= range.checked_sub(NEAR)?).then_some(chain)
    }

    pub(super) fn chain_values(&self, mut chain: u32) -> impl Iterator<Item = Val> + '_ {
        core::iter::from_fn(move || {
            if chain == 0 {
                return None;
            }
            let context = self.contexts.get(index(chain))?;
            chain = context.parent;
            Some(context.value)
        })
    }

    fn peek_chain(&self, chain: u32, idx: u32) -> Val {
        let at = self.walk_chain(chain, idx);
        if at == 0 {
            return Val::NONE;
        }
        self.contexts
            .get(index(at))
            .map_or(Val::NONE, |context| context.value)
    }

    fn peek_env(&self, scope: &Scope, idx: u32) -> Val {
        if idx >= scope.extent {
            return Val::NONE;
        }
        if scope.chain != 0 {
            return self.peek_chain(scope.chain, idx);
        }
        let before = if idx < NEAR {
            if scope.mask.wrapping_shr(idx) & 1 == 0 {
                return Val::NONE;
            }
            let below = 1_u32.wrapping_shl(idx).wrapping_sub(1);
            (scope.mask & below).count_ones()
        } else {
            if scope.mask & FAR == 0 {
                return Val::NONE;
            }
            (scope.mask & !FAR)
                .count_ones()
                .wrapping_add(idx.wrapping_sub(NEAR))
        };
        let at = index(scope.env).wrapping_add(index(before)).wrapping_add(1);
        self.pool.get(at).copied().map_or(Val::NONE, Val)
    }

    #[inline]
    pub fn lookup(&self, scope: &Scope, idx: u32) -> Result<Val, Code> {
        if !self.current(scope) {
            return Err(Fail::Invalid.into());
        }
        self.read(scope, idx)
            .some()
            .ok_or_else(|| Fail::Loose.into())
    }

    #[inline]
    fn lane(&self, scope: &Scope) -> Option<&[Val; LANE]> {
        self.vars.get(..scope.top)?.last_chunk()
    }

    #[cold]
    #[inline(never)]
    fn short_lane(&self, scope: &Scope) -> [Val; LANE] {
        let mut lane = [Val::NONE; LANE];
        let mut at = scope.top;
        for slot in lane.iter_mut().rev() {
            at = at.wrapping_sub(1);
            *slot = self.vars.get(at).copied().unwrap_or(Val::NONE);
        }
        lane
    }

    #[inline]
    fn gather_near(&self, info: &Term, scope: &Scope, out: &mut [u32; 32]) -> (usize, u64) {
        let root = if info.params() == 0 { 0 } else { scope.root };
        let mask = info.mask & !FAR;
        let mut state = u64::from(root);
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let [own, words @ ..] = out;
        *own = root;
        let mut local = mask & bound;
        let mut short = None;
        let lane = self
            .lane(scope)
            .unwrap_or_else(|| short.insert(self.short_lane(scope)));
        let mut words = words.iter_mut();
        while local != 0
            && let Some(word) = words.next()
        {
            let value = lane_at(lane, local);
            *word = value.0;
            state = step(state, value.0);
            local &= local.wrapping_sub(1);
        }
        let outer = mask & !bound;
        if outer != 0 {
            self.gather_outer(outer.wrapping_shr(scope.count), scope, words, &mut state);
        }
        (index(mask.count_ones()).wrapping_add(1), state)
    }

    #[inline]
    fn gather_outer(
        &self,
        mut wanted: u32,
        scope: &Scope,
        words: core::slice::IterMut<'_, u32>,
        state: &mut u64,
    ) {
        let mut near = scope.mask & !FAR;
        let mut at = index(scope.env).wrapping_add(1);
        for word in words {
            if wanted == 0 {
                return;
            }
            let bit = wanted.isolate_lowest_one();
            let value = if scope.chain == 0 {
                let below = near & bit.wrapping_sub(1);
                at = at.wrapping_add(index(below.count_ones()));
                near ^= below;
                if near & bit == 0 {
                    0
                } else {
                    self.pool.get(at).copied().unwrap_or(0)
                }
            } else {
                self.peek_env(scope, wanted.trailing_zeros()).0
            };
            *word = value;
            *state = step(*state, value);
            wanted ^= bit;
        }
    }

    fn gather_far(&mut self, info: &Term, range: u32, scope: &Scope) -> Result<(usize, u64), Code> {
        let mut stack = [0_u32; 32];
        let (used, mut state) = self.gather_near(info, scope, &mut stack);
        let far = index(range.saturating_sub(NEAR));
        let total = used.checked_add(far).ok_or(Fail::Nodes)?;
        let need = total.saturating_sub(self.buffer.len());
        reserve_buffer(&mut self.buffer, need)?;
        if self.buffer.len() < total {
            self.buffer.resize(total, 0);
        }
        if let (Some(dst), Some(src)) = (self.buffer.get_mut(..used), stack.get(..used)) {
            dst.copy_from_slice(src);
        }
        let mut cursor = used;
        for idx in NEAR..range {
            let value = self.read(scope, idx);
            if let Some(slot) = self.buffer.get_mut(cursor) {
                *slot = value.0;
            }
            cursor = cursor.wrapping_add(1);
            state = step(state, value.0);
        }
        Ok((cursor, state))
    }

    pub fn close(&mut self, shape: Shape, term: TermId, scope: &Scope) -> Result<Val, Code> {
        let info = self.usable(term, scope)?;
        let first = self.terms.first_copy(term, &info);
        self.close_with_info(shape, term, &info, first, scope)
    }

    #[inline]
    pub(super) fn close_of(
        &mut self,
        shape: Shape,
        term: TermId,
        info: &Term,
        scope: &Scope,
    ) -> Result<Val, Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        self.close_with_info(shape, term, info, first, scope)
    }

    fn close_with_info(
        &mut self,
        shape: Shape,
        term: TermId,
        info: &Term,
        first: TermId,
        scope: &Scope,
    ) -> Result<Val, Code> {
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let level = self.terms.level(term);
        if info.mask == 0 {
            let root = if info.params() == 0 { 0 } else { scope.root };
            return self.intern_close0(shape, first, root, level);
        }
        if !info.uses_far() {
            let mut stack = [0_u32; 32];
            let (used, state) = self.gather_near(info, scope, &mut stack);
            let wanted = stack.get(..used).ok_or(Fail::Invalid)?;
            return self.intern_close_span(shape, first, wanted, state, level, false);
        }
        let range = self.terms.range(term, info);
        if is_deep(range) {
            let chain = self.chain(range, scope)?;
            let root = if info.params() == 0 { 0 } else { scope.root };
            let wanted = [root, chain];
            let state = pair(root, chain);
            return self.intern_close_span(shape, first, &wanted, state, level, true);
        }
        let (used, state) = self.gather_far(info, range, scope)?;
        let buffer = core::mem::take(&mut self.buffer);
        let result = (|| {
            let wanted = buffer.get(..used).ok_or(Fail::Invalid)?;
            self.intern_close_span(shape, first, wanted, state, level, false)
        })();
        self.buffer = buffer;
        result
    }

    #[inline]
    fn intern_close0(
        &mut self,
        shape: Shape,
        term: TermId,
        root: u32,
        level: Reach,
    ) -> Result<Val, Code> {
        let kind = shape.close0_kind();
        let l1_hash = hash_tagged_pair(kind, term.0, root);
        if let Some(id) = self.cell_l1.get(l1_hash, kind, term.0, root) {
            return Ok(Val(id));
        }
        let hash = hash2(pair(shape.tag(), term.0), u64::from(root));
        let (slots, pool) = (&self.slots, &self.pool);
        let at = match self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let env = match (slot.cell, shape) {
                (Cell::Lam { term: own, env }, Shape::Lam)
                | (Cell::Pi { term: own, env }, Shape::Pi)
                | (Cell::Thunk { term: own, env }, Shape::Thunk)
                    if own == term =>
                {
                    index(env)
                }
                _ => return false,
            };
            pool.get(env) == Some(&root)
        }) {
            Ok(id) => {
                self.cell_l1.set(l1_hash, kind, term.0, root, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = if root == 0 {
            let env = 0;
            self.push_slot(shape.cell(term, env), level, Val::NONE)?
        } else {
            if self.pool.is_empty() {
                return Err(Fail::Nodes.into());
            }
            let env = u32::try_from(self.pool.len()).map_err(|_| Fail::Nodes)?;
            if self.pool.len().saturating_add(1) > self.max_nodes() {
                return Err(Fail::Nodes.into());
            }
            let id = self.can_push_slot(level)?;
            push_slot_and_one(
                &mut self.slots,
                &mut self.pool,
                make_slot(id, shape.cell(term, env), level, Val::NONE),
                root,
                #[cfg(test)]
                heap_reserve_probe::Target::Pool,
            )?;
            id
        };
        self.known.put(at, hash, id);
        self.cell_l1.set(l1_hash, kind, term.0, root, id);
        Ok(Val(id))
    }

    #[inline]
    fn intern_close_span(
        &mut self,
        shape: Shape,
        term: TermId,
        wanted: &[u32],
        state: u64,
        base_level: Reach,
        deep: bool,
    ) -> Result<Val, Code> {
        let hash = hash2(pair(shape.tag(), term.0), state);
        let (slots, pool) = (&self.slots, &self.pool);
        let at = match self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let env = match (slot.cell, shape) {
                (Cell::Lam { term: own, env }, Shape::Lam)
                | (Cell::Pi { term: own, env }, Shape::Pi)
                | (Cell::Thunk { term: own, env }, Shape::Thunk)
                    if own == term =>
                {
                    index(env)
                }
                _ => return false,
            };
            pool.get(env..env.wrapping_add(wanted.len())) == Some(wanted)
        }) {
            Ok(id) => return Ok(Val(id)),
            Err(at) => at,
        };
        let mut level = base_level;
        if deep {
            level = level.max(
                wanted
                    .get(1)
                    .map_or(Reach::VOID, |&at| self.context_level(at)),
            );
        } else {
            for &value in wanted.iter().skip(1) {
                if value != 0 {
                    level = level.max(self.level(Val(value)));
                }
            }
        }
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let env = u32::try_from(self.pool.len()).map_err(|_| Fail::Nodes)?;
        if self.pool.len().saturating_add(wanted.len()) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.pool,
            make_slot(id, shape.cell(term, env), level, Val::NONE),
            wanted,
            #[cfg(test)]
            heap_reserve_probe::Target::Pool,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    pub(super) fn known_thunk(&self, term: TermId, first: TermId, scope: &Scope) -> Option<Val> {
        let info = self.usable(term, scope).ok()?;
        let range = self.terms.range(term, &info);
        let mut words = [0; 32];
        let (used, state, end) = if is_deep(range) {
            let root = if info.params() == 0 { 0 } else { scope.root };
            let (mut chain, count) = if scope.env == 0 && scope.context != UNKNOWN {
                (scope.context, 0)
            } else if scope.env == 0 && range <= scope.count {
                (0, scope.count)
            } else if scope.chain != 0 && range <= scope.count.saturating_add(scope.extent) {
                (scope.chain, scope.count)
            } else {
                (0, range)
            };
            for idx in (0..count).rev() {
                chain = self
                    .known_contexts
                    .seek(chain, self.read(scope, idx).0)
                    .ok()?;
            }
            words[0] = root;
            words[1] = chain;
            (2, pair(root, chain), NEAR)
        } else {
            let (used, state) = self.gather_near(&info, scope, &mut words);
            (used, state, range)
        };
        let far = (NEAR..end).map(|idx| self.read(scope, idx).0);
        let hash = hash2(
            pair(Shape::Thunk.tag(), first.0),
            far.clone().fold(state, step),
        );
        let len = used.checked_add(far.len())?;
        let wanted = words.get(..used)?.iter().copied().chain(far);
        self.known
            .seek(hash, |id| {
                let Cell::Thunk { term: own, env } = self.cell(Val(id)) else {
                    return false;
                };
                own == first
                    && self
                        .pool
                        .get(index(env)..index(env).saturating_add(len))
                        .is_some_and(|span| span.iter().copied().eq(wanted.clone()))
            })
            .ok()
            .map(Val)
    }

    #[inline]
    pub fn key(&mut self, term: TermId, scope: &Scope, key: &mut Key) -> Result<(), Code> {
        let info = self.usable(term, scope)?;
        self.key_of(term, &info, scope, key)
    }

    #[inline]
    pub(super) fn key_of(
        &mut self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> Result<(), Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        if !self.fill(info, first, scope, key) {
            key.used = 0;
            key.cell = self.close_with_info(Shape::Thunk, term, info, first, scope)?;
        }
        Ok(())
    }

    #[inline]
    pub(in crate::nbe) fn check_usable(&self, term: TermId, scope: &Scope) -> Result<(), Code> {
        self.usable(term, scope)?;
        Ok(())
    }

    #[inline]
    pub(super) fn key_near(
        &mut self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> Result<bool, Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        Ok(self.fill(info, first, scope, key))
    }

    #[inline]
    fn fill(&self, info: &Term, first: TermId, scope: &Scope, key: &mut Key) -> bool {
        let mask = info.mask;
        let captures = index(mask.count_ones());
        if mask & FAR != 0 || captures > WIDE.saturating_sub(2) {
            return false;
        }
        let root = if info.params() == 0 { 0 } else { scope.root };
        let [own, base, words @ ..] = &mut key.words;
        *own = first.0.wrapping_add(1);
        *base = root;
        let mut state = pair(first.0, root);
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let mut local = mask & bound;
        let mut words = words.iter_mut();
        if local != 0 {
            let Some(lane) = self.lane(scope) else {
                return false;
            };
            while local != 0
                && let Some(word) = words.next()
            {
                let Val(value) = lane_at(lane, local);
                *word = value;
                state = step(state, value);
                local &= local.wrapping_sub(1);
            }
        }
        let outer = mask & !bound;
        if outer != 0 && !self.fill_outer(outer.wrapping_shr(scope.count), scope, words, &mut state)
        {
            return false;
        }
        key.used = captures.wrapping_add(2);
        key.hash = hash1(state);
        true
    }

    #[inline]
    fn fill_outer(
        &self,
        mut wanted: u32,
        scope: &Scope,
        words: core::slice::IterMut<'_, u32>,
        state: &mut u64,
    ) -> bool {
        let mut near = scope.mask & !FAR;
        let mut at = index(scope.env).wrapping_add(1);
        for word in words {
            if wanted == 0 {
                return true;
            }
            let bit = wanted.isolate_lowest_one();
            let value = if scope.chain == 0 {
                let below = near & bit.wrapping_sub(1);
                at = at.wrapping_add(index(below.count_ones()));
                near ^= below;
                if near & bit == 0 {
                    0
                } else {
                    let Some(&value) = self.pool.get(at) else {
                        return false;
                    };
                    value
                }
            } else {
                self.peek_env(scope, wanted.trailing_zeros()).0
            };
            *word = value;
            *state = step(*state, value);
            wanted ^= bit;
        }
        wanted == 0
    }

    pub fn reach(&self, term: TermId, scope: &Scope) -> Result<Reach, Code> {
        let info = self.usable(term, scope)?;
        let mut level = self.terms.level(term);
        let range = self.terms.range(term, &info);
        if is_deep(range) {
            if scope.env == 0 && scope.context != UNKNOWN {
                return Ok(level.max(self.context_level(scope.context)));
            }
            if scope.chain != 0 && scope.count == 0 && range <= scope.extent {
                return Ok(level.max(self.context_level(scope.chain)));
            }
        }
        let mut mask = info.mask & !FAR;
        while mask != 0 {
            let value = self.read(scope, mask.trailing_zeros());
            if value != Val::NONE {
                level = level.max(self.level(value));
            }
            mask &= mask.wrapping_sub(1);
        }
        if info.uses_far() {
            for idx in NEAR..range {
                let value = self.read(scope, idx);
                if value != Val::NONE {
                    level = level.max(self.level(value));
                }
            }
        }
        Ok(level)
    }

    #[must_use]
    pub fn covers(&mut self, term: TermId, scope: &Scope, closure: Val) -> bool {
        let Some((own, env)) = self.closure(closure) else {
            return false;
        };
        let Ok(info) = self.usable(term, scope) else {
            return false;
        };
        let range = self.terms.range(term, &info);
        if own != self.terms.first_copy(term, &info) || is_deep(range) {
            return false;
        }
        let mut at = index(env);
        let root = if info.params() == 0 { 0 } else { scope.root };
        if self.pool.get(at) != Some(&root) {
            return false;
        }
        let mut mask = info.mask & !FAR;
        while mask != 0 {
            at = at.wrapping_add(1);
            if self.pool.get(at) != Some(&self.read(scope, mask.trailing_zeros()).0) {
                return false;
            }
            mask &= mask.wrapping_sub(1);
        }
        !info.uses_far()
            || (NEAR..range).all(|idx| {
                at = at.wrapping_add(1);
                self.pool.get(at) == Some(&self.read(scope, idx).0)
            })
    }
    pub(super) fn nats_equal(&self, left: u32, right: u32) -> Result<bool, Code> {
        let first = self.terms.nat_value(left).ok_or(Fail::Invalid)?;
        let second = self.terms.nat_value(right).ok_or(Fail::Invalid)?;
        Ok(left == right || first == second)
    }
}

pub(super) fn pair_key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(a.0, b.0)
    } else {
        pair(b.0, a.0)
    }
}

pub(super) fn failed_key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(b.0, a.0)
    } else {
        pair(a.0, b.0)
    }
}

pub(super) trait EtaEnv<'a> {
    fn heap(&self) -> &Heap<'a>;
    fn heap_mut(&mut self) -> &mut Heap<'a>;
    fn tick(&mut self) -> Result<(), Code>;
    fn pay(&mut self, count: usize) -> Result<(), Code>;
    fn infer(&mut self, at: Val) -> Result<Val, Code>;
    fn as_pi(&mut self, at: Val) -> Result<Option<Val>, Code>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Result<Val, Code>;
    fn domain(&mut self, at: Val) -> Result<Val, Code>;
    fn codomain(&mut self, at: Val, value: Val) -> Result<Val, Code>;
    fn conv(&mut self, a: Val, b: Val) -> Result<bool, Code>;
    fn applied(&mut self, target: Val, arg: Val) -> Result<Val, Code>;
}

pub(super) fn apply_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    target: Val,
    locals: &[Val],
) -> Result<Val, Code> {
    if let &[single] = locals {
        return env.applied(target, single);
    }
    if matches!(env.heap().cell(target), Cell::App { .. }) {
        let count = env.heap().args(target).len();
        env.pay(count)?;
    }
    env.heap_mut().apply(target, locals)
}

pub(super) fn run_eta<'a, E: EtaEnv<'a>>(env: &mut E, a: Val, b: Val) -> Result<bool, Code> {
    if !matches!(env.heap().cell(a), Cell::Lam { .. })
        || matches!(env.heap().cell(b), Cell::Lam { .. })
    {
        return Ok(false);
    }
    let ty = env.infer(b)?;
    let Some((tail, locals)) = peel_eta(env, a, b, ty, None)? else {
        return Ok(false);
    };
    let right = apply_eta(env, b, &locals)?;
    env.conv(tail, right)
}

pub(super) fn run_partial_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    a: Val,
    b: Val,
    wanted: usize,
) -> Result<bool, Code> {
    let have = env.heap().app_arity(a);
    if have >= wanted {
        return Ok(false);
    }
    let ty = env.infer(a)?;
    let other = env.infer(b)?;
    if !env.conv(ty, other)? {
        return Ok(false);
    }
    let Some((_, locals)) = peel_eta(env, a, b, ty, Some(wanted.saturating_sub(have)))? else {
        return Ok(false);
    };
    let left = apply_eta(env, a, &locals)?;
    let right = apply_eta(env, b, &locals)?;
    env.conv(left, right)
}

pub(super) fn peel_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    mut a: Val,
    b: Val,
    mut ty: Val,
    mut limit: Option<usize>,
) -> Result<Option<(Val, Vec<Val>)>, Code> {
    let full = limit.is_none();
    let mut spine = EtaSpine::new(env.heap(), a, b, ty);
    while if full {
        matches!(env.heap().cell(a), Cell::Lam { .. })
    } else {
        limit.is_some_and(|n| n > 0)
    } {
        let Some(pi) = env.as_pi(ty)? else {
            if full {
                return Ok(None);
            }
            break;
        };
        spine.note(env.heap(), a, pi);
        let step = match (full, env.heap().cell(a), env.heap().cell(pi)) {
            (true, Cell::Lam { term: left, .. }, Cell::Pi { term: right, .. }) => {
                peel_eta_pair(env, a, left, pi, right, &mut spine)?
            }
            (false, _, Cell::Pi { term: right, .. }) => {
                Some((a, peel_pi_run(env, pi, right, &mut limit, &mut spine)?))
            }
            _ => {
                env.tick()?;
                let domain = env.domain(if full { a } else { pi })?;
                let expected = if full {
                    let exp = env.domain(pi)?;
                    if !env.conv(domain, exp)? {
                        return Ok(None);
                    }
                    exp
                } else {
                    domain
                };
                let local = spine.push(env.heap_mut(), domain, expected)?;
                let next_a = if full { env.codomain(a, local)? } else { a };
                if let Some(left) = &mut limit {
                    *left = left.saturating_sub(1);
                }
                let more = if full {
                    matches!(env.heap().cell(next_a), Cell::Lam { .. })
                } else {
                    limit.is_some_and(|n| n > 0)
                };
                let next_ty = if more {
                    env.codomain(pi, local)?
                } else {
                    Val::NONE
                };
                Some((next_a, next_ty))
            }
        };
        let Some((next_a, next_ty)) = step else {
            return Ok(None);
        };
        (a, ty) = (next_a, next_ty);
    }
    Ok((!spine.is_empty()).then(|| (a, spine.into_reversed())))
}

fn peel_eta_pair<'a, E: EtaEnv<'a>>(
    env: &mut E,
    a: Val,
    left: TermId,
    pi: Val,
    right: TermId,
    spine: &mut EtaSpine,
) -> Result<Option<(Val, Val)>, Code> {
    let start = env.heap().vars_len();
    let result: Result<Option<(Val, Val)>, Code> = (|| {
        let (mut scope, mut frame) = (env.heap().opened(a)?, env.heap().opened(pi)?);
        let (mut left, mut right) = (left, right);
        while let (term::Node::Lam(dom, body), term::Node::Pi(own, inner)) =
            (env.heap().terms.node(left), env.heap().terms.node(right))
        {
            env.tick()?;
            let (domain, expected) = (env.eval(dom, &scope)?, env.eval(own, &frame)?);
            if !env.conv(domain, expected)? {
                return Ok(None);
            }
            let local = spine.push(env.heap_mut(), domain, expected)?;
            env.heap_mut().bind_pair(&mut scope, &mut frame, local)?;
            (left, right) = (body, inner);
        }
        let next_a = env.eval(left, &scope)?;
        let next_ty = if matches!(env.heap().cell(next_a), Cell::Lam { .. }) {
            env.eval(right, &frame)?
        } else {
            Val::NONE
        };
        Ok(Some((next_a, next_ty)))
    })();
    env.heap_mut().truncate_vars(start);
    result
}

fn peel_pi_run<'a, E: EtaEnv<'a>>(
    env: &mut E,
    pi: Val,
    term: TermId,
    limit: &mut Option<usize>,
    spine: &mut EtaSpine,
) -> Result<Val, Code> {
    let start = env.heap().vars_len();
    let result: Result<Val, Code> = (|| {
        let (mut frame, mut body) = (env.heap().frame(pi)?, term);
        while limit.is_some_and(|n| n > 0)
            && let term::Node::Pi(dom, inner) = env.heap().terms.node(body)
        {
            env.tick()?;
            let domain = env.eval(dom, frame.scope())?;
            let local = spine.push(env.heap_mut(), domain, domain)?;
            env.heap_mut().grow(&mut frame, local)?;
            body = inner;
            if let Some(left) = limit {
                *left = left.saturating_sub(1);
            }
        }
        if limit.is_some_and(|n| n > 0) {
            env.eval(body, frame.scope())
        } else {
            Ok(Val::NONE)
        }
    })();
    env.heap_mut().truncate_vars(start);
    result
}

struct EtaSpine {
    level: Reach,
    locals: Vec<Val>,
}

impl EtaSpine {
    fn new(heap: &Heap<'_>, a: Val, b: Val, ty: Val) -> Self {
        Self {
            level: heap.level(a).max(heap.level(b)).max(heap.level(ty)),
            locals: Vec::new(),
        }
    }

    fn note(&mut self, heap: &Heap<'_>, a: Val, b: Val) {
        self.level = self.level.max(heap.level(a)).max(heap.level(b));
    }

    fn push(&mut self, heap: &mut Heap<'_>, domain: Val, expected: Val) -> Result<Val, Code> {
        reserve_vec(
            &mut self.locals,
            1,
            #[cfg(test)]
            heap_reserve_probe::Target::EtaLocals,
        )?;
        let current = self.level.max(heap.level(domain)).max(heap.level(expected));
        let local = heap.fresh(current, domain)?;
        self.level = current.max(heap.level(local));
        self.locals.push(local);
        Ok(local)
    }

    fn into_reversed(mut self) -> Vec<Val> {
        self.locals.reverse();
        self.locals
    }

    const fn is_empty(&self) -> bool {
        self.locals.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::super::fail::{Code, Fail};
    use super::super::recall::Key;
    use super::super::source::Source;
    use super::super::table::{hash1, index, pair, split};
    use super::super::term::{Node, TermId};
    use super::{
        Cell, DEEP, FLAT_APP_LIMIT, Heap, ID_LIMIT, NEAR, Reach, SHORT_APP, Scope, Shape, UNKNOWN,
        UNOPENED, Val, hash_app_n,
    };
    use crate::level::{LevelArena, LevelId, NameId};
    use crate::nat::Nat;

    const NODES: u32 = 1 << 16;
    const SHAPES: [Shape; 3] = [Shape::Lam, Shape::Pi, Shape::Thunk];

    fn links(way: u32, level: u32) -> bool {
        match way {
            0 => false,
            1 => true,
            2 => level >= DEEP,
            3 => level < DEEP,
            _ => hash1(pair(way, level)) & 1 == 0,
        }
    }

    fn step(
        heap: &mut Heap<'_>,
        scope: &Scope,
        value: Val,
        way: u32,
        level: u32,
    ) -> Result<Scope, Code> {
        if links(way, level) {
            heap.deepen(scope, value)
        } else {
            heap.bind(scope, value)
        }
    }

    fn applied(heap: &mut Heap<'_>, levels: &LevelArena, uses: &[u32]) -> Result<TermId, Code> {
        let mut term = heap.terms.make(
            levels,
            Node::Const {
                name: NameId(0),
                levels: 0,
            },
        )?;
        for &idx in uses {
            let variable = heap.terms.make(levels, Node::BVar(idx))?;
            term = heap.terms.app(term, variable)?;
        }
        Ok(term)
    }

    fn filled(heap: &mut Heap<'_>, count: u32, way: u32) -> Result<(Scope, Vec<Val>), Code> {
        let mut scope = Scope::empty();
        let mut values = Vec::new();
        for level in 0..count {
            let value = heap.local(level, Val::NONE)?;
            scope = step(heap, &scope, value, way, level)?;
            values.insert(0, value);
        }
        Ok((scope, values))
    }

    fn captured(uses: &[u32], idx: u32) -> bool {
        let range = uses.iter().max().map_or(0, |most| most.saturating_add(1));
        idx < range && (range > DEEP || idx >= NEAR || uses.contains(&idx))
    }

    fn check_reads(heap: &mut Heap<'_>, uses: &[u32], at: Val, values: &[Val]) -> Result<(), Code> {
        let mut scope = heap.opened(at)?;
        for bound in 0..3 {
            for (idx, &value) in (0..).zip(values) {
                let wanted = if captured(uses, idx) && value != Val::NONE {
                    Ok(value)
                } else {
                    Err(Code::from(Fail::Loose))
                };
                assert_eq!(
                    heap.lookup(&scope, idx.wrapping_add(bound)),
                    wanted,
                    "{uses:?} {idx}"
                );
            }
            assert_eq!(heap.lookup(&scope, 1 << 12), Err(Fail::Loose.into()));
            heap.extend(&mut scope, Val(1))?;
        }
        Ok(())
    }

    #[test]
    fn direct_arguments_match_the_collected_spine_at_every_width() -> Result<(), Code> {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut args = Vec::new();
        for level in 0..130 {
            args.push(heap.local(level, Val::NONE)?);
        }
        let root = heap.local(500, Val::NONE)?;
        for width in 0..=args.len() {
            let at = heap.apply(root, args.get(..width).unwrap_or_default())?;
            let mut spine = Vec::new();
            heap.extend_args(at, &mut spine)?;
            assert_eq!(spine.len(), width);
            for past in 0..width.saturating_add(3) {
                let wanted = spine.get(past).copied();
                assert_eq!(heap.app_arg(at, past), wanted, "{width} {past}");
            }
            assert_eq!(heap.app_arg(at, usize::MAX), None);
        }
        Ok(())
    }

    #[test]
    fn keys_stay_inline_exactly_up_to_fourteen_captures() -> Result<(), Code> {
        let levels = LevelArena::new();
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut scope = Scope::empty();
        for level in 0..31 {
            let value = heap.local(level, Val::NONE)?;
            scope = heap.bind(&scope, value)?;
        }
        for count in 1..=31_u32 {
            for start in 0..=31_u32.saturating_sub(count) {
                let uses: Vec<u32> = (start..start.saturating_add(count)).collect();
                let term = applied(&mut heap, &levels, &uses)?;
                let mut key = Key::EMPTY;
                heap.key(term, &scope, &mut key)?;
                let size = usize::try_from(count).unwrap_or(0).saturating_add(2);
                assert_eq!(
                    key.used,
                    if count <= 14 { size } else { 0 },
                    "{start} {count}"
                );
                assert_eq!(key.cell == Val::NONE, count <= 14, "{start} {count}");
            }
        }
        Ok(())
    }

    #[test]
    fn closures_read_only_what_they_captured() -> Result<(), Code> {
        let levels = LevelArena::new();
        let mut state = 1_u64;
        let mut next = |bound: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state % u64::from(bound)).unwrap_or(0)
        };
        let edges = [0, 30, 31, 32, 33, 126, 127, 128, 129, 150];
        for way in 0..8 {
            for shape in SHAPES {
                for edge in edges {
                    for extra in 0..4 {
                        let source = Source::new(NODES);
                        let mut heap = Heap::new(&source, NODES, true, true);
                        let (scope, values) = filled(&mut heap, 160, way)?;
                        let mut first = Vec::from([edge]);
                        first.extend((0..extra).map(|_| next(edge + 1)));
                        let second = [next(160), next(160)];
                        let mut closed = Vec::new();
                        for uses in [first.as_slice(), &second] {
                            let term = applied(&mut heap, &levels, uses)?;
                            closed.push((uses, heap.close(shape, term, &scope)?));
                        }
                        for near in [31, 40, 127] {
                            let term = applied(&mut heap, &levels, &[near])?;
                            heap.close(shape, term, &scope)?;
                        }
                        for (uses, at) in closed {
                            check_reads(&mut heap, uses, at, &values)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn closures_never_regain_what_an_outer_closure_dropped() -> Result<(), Code> {
        let levels = LevelArena::new();
        let mut state = 1_u64;
        let mut next = |bound: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state % u64::from(bound)).unwrap_or(0)
        };
        for way in 0..8 {
            for edge in [30, 31, 32, 126, 127, 128, 129, 130, 150] {
                for added in [0, 1, 2, 30, 40] {
                    for past in 0..6 {
                        let source = Source::new(NODES);
                        let mut heap = Heap::new(&source, NODES, true, true);
                        let (mut scope, mut view) = filled(&mut heap, 160, way)?;
                        let mut last = edge;
                        for round in 0..4 {
                            let uses = [last, next(last + 1)];
                            let term = applied(&mut heap, &levels, &uses)?;
                            let at = heap.close(Shape::Thunk, term, &scope)?;
                            check_reads(&mut heap, &uses, at, &view)?;
                            scope = heap.opened(at)?;
                            for (idx, value) in (0..).zip(&mut view) {
                                if !captured(&uses, idx) {
                                    *value = Val::NONE;
                                }
                            }
                            for own in 0..added {
                                let level = 200 + round * 50 + own;
                                let value = heap.local(level, Val::NONE)?;
                                scope = step(&mut heap, &scope, value, way, level)?;
                                view.insert(0, value);
                            }
                            last = (last + added + past).saturating_sub(1);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn covers_compares_one_closure_with_its_own_captures() -> Result<(), Code> {
        let levels = LevelArena::new();
        let sets: [&[u32]; 9] = [
            &[31],
            &[33],
            &[32],
            &[0],
            &[0, 31],
            &[2, 30],
            &[1, 40],
            &[127],
            &[128],
        ];
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut scopes = Vec::new();
        for changed in [None, Some(31), Some(33), Some(0), Some(40), Some(127)] {
            let mut scope = Scope::empty();
            let mut view = Vec::new();
            for idx in (0..160_u32).rev() {
                let value = if idx == 32 {
                    Val::NONE
                } else if changed == Some(idx) {
                    heap.local(33, Val::NONE)?
                } else {
                    heap.local(idx, Val::NONE)?
                };
                scope = heap.deepen(&scope, value)?;
                view.insert(0, value);
            }
            scopes.push((scope, view));
        }
        let reads = |uses: &[u32], view: &[Val]| -> Vec<Val> {
            (0..)
                .zip(view)
                .filter(|&(idx, _)| captured(uses, idx))
                .map(|(_, &value)| value)
                .collect()
        };
        let mut closed = Vec::new();
        for uses in sets {
            let term = applied(&mut heap, &levels, uses)?;
            for (scope, view) in &scopes {
                let at = heap.close(Shape::Lam, term, scope)?;
                closed.push((uses, at, reads(uses, view)));
            }
        }
        for uses in sets {
            let term = applied(&mut heap, &levels, uses)?;
            for (scope, view) in &scopes {
                for (own, at, captures) in &closed {
                    let same = *own == uses && *captures == reads(uses, view);
                    let shallow = uses.iter().all(|&idx| idx < DEEP);
                    let found = heap.covers(term, scope, *at);
                    assert_eq!(found, same && shallow, "{uses:?} {own:?}");
                }
                for &value in view {
                    assert!(!heap.covers(term, scope, value));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn every_mix_of_binding_steps_builds_the_same_closure() -> Result<(), Code> {
        let levels = LevelArena::new();
        for count in [1, 31, 32, 127, 128, 129, 130, 131, 160] {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, NODES, true, true);
            let uses = [count - 1];
            let term = applied(&mut heap, &levels, &uses)?;
            let (scope, _) = filled(&mut heap, count, 0)?;
            let wanted = heap.close(Shape::Thunk, term, &scope)?;
            assert!(heap.reach(term, &scope)?.within(heap.level(wanted)));
            for way in 0..64 {
                let (scope, values) = filled(&mut heap, count, way)?;
                let at = heap.close(Shape::Thunk, term, &scope)?;
                assert_eq!(at, wanted, "{count} {way}");
                assert!(heap.reach(term, &scope)?.within(heap.level(at)));
                check_reads(&mut heap, &uses, at, &values)?;
            }
        }
        Ok(())
    }

    #[test]
    fn missing_handles_are_refused_and_add_nothing() -> Result<(), Code> {
        let levels = LevelArena::new();
        let invalid = Code::from(Fail::Invalid);
        for stored in 0..6 {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, NODES, true, true);
            let mut terms = Vec::new();
            for idx in 0..stored {
                terms.push(heap.terms.make(&levels, Node::BVar(idx * 40))?);
            }
            let (mut scope, _) = filled(&mut heap, stored * 40, 1)?;
            let mut closed = Vec::new();
            for &term in &terms {
                closed.push(heap.close(Shape::Pi, term, &scope)?);
            }
            let size = heap.size();
            let vars = heap.vars_len();
            for past in 0..4_u32 {
                for bad in [past, (1 << 31) + stored + past, u32::MAX - past].map(TermId) {
                    for shape in SHAPES {
                        for scope in [Scope::empty(), scope] {
                            assert_eq!(heap.close(shape, bad, &scope), Err(invalid));
                        }
                    }
                    assert_eq!(heap.key(bad, &scope, &mut Key::EMPTY.clone()), Err(invalid));
                    assert_eq!(heap.reach(bad, &scope), Err(invalid));
                    assert!(!heap.terms.params_declared(bad, &[]));
                    for &at in &closed {
                        assert!(!heap.covers(bad, &scope, at));
                    }
                    for &good in terms.iter().chain([&bad]) {
                        for node in [
                            Node::App(bad, good),
                            Node::App(good, bad),
                            Node::Lam(bad, good),
                            Node::Pi(good, bad),
                            Node::Let(bad, good, good),
                            Node::Let(good, bad, good),
                            Node::Let(good, good, bad),
                            Node::Proj {
                                name: NameId(0),
                                idx: 0,
                                value: bad,
                            },
                        ] {
                            assert_eq!(heap.terms.make(&levels, node), Err(invalid));
                        }
                        assert_eq!(heap.terms.app(bad, good), Err(invalid));
                        assert_eq!(heap.terms.app(good, bad), Err(invalid));
                    }
                }
                let slots = u32::try_from(heap.slots.len()).map_err(|_| Fail::Nodes)?;
                for bad in [slots + past, u32::MAX - past].map(Val) {
                    for good in [Val::NONE, Val(1), bad] {
                        assert_eq!(heap.app(bad, good), Err(invalid));
                        assert_eq!(heap.app(good, bad), Err(invalid));
                    }
                    let proj = Cell::Proj {
                        name: NameId(0),
                        idx: 0,
                        value: bad,
                    };
                    assert_eq!(heap.make(proj), Err(invalid));
                    assert_eq!(heap.make(Cell::PiOf(bad)), Err(invalid));
                    assert_eq!(heap.local(0, bad), Err(invalid));
                    assert_eq!(heap.bind(&scope, bad).err(), Some(invalid));
                    assert_eq!(heap.deepen(&scope, bad).err(), Some(invalid));
                    assert_eq!(heap.extend(&mut scope, bad), Err(invalid));
                    assert_eq!(heap.opened(bad).err(), Some(invalid));
                }
                assert_eq!(heap.root(0, past + 1), Err(invalid));
                assert_eq!(heap.scope(past + 1).err(), Some(invalid));
                let unrooted = Scope {
                    root: past + 1,
                    ..heap.scope(0)?
                };
                for &term in &terms {
                    assert_eq!(heap.close(Shape::Lam, term, &unrooted), Err(invalid));
                    assert_eq!(heap.reach(term, &unrooted), Err(invalid));
                }
            }
            assert_eq!((heap.size(), heap.vars_len()), (size, vars));
        }
        Ok(())
    }

    fn sizes(heap: &Heap<'_>) -> [usize; 6] {
        [
            heap.slots.len(),
            heap.pool.len(),
            heap.vars.len(),
            heap.roots.len(),
            heap.contexts.len(),
            heap.terms.scratch_len(),
        ]
    }

    fn check_refused(heap: &mut Heap<'_>, scope: &Scope, terms: &[TermId]) {
        for idx in [0, 1, 30, 31, 128, u32::MAX] {
            assert_eq!(heap.lookup(scope, idx), Err(Fail::Invalid.into()));
            assert_eq!(heap.peek(scope, idx), Val::NONE);
        }
        check_unusable(heap, scope, terms);
    }

    fn check_unusable(heap: &mut Heap<'_>, scope: &Scope, terms: &[TermId]) {
        let invalid = Code::from(Fail::Invalid);
        let before = sizes(heap);
        for value in [Val::NONE, Val(1)] {
            assert_eq!(heap.bind(scope, value).err(), Some(invalid));
            assert_eq!(heap.deepen(scope, value).err(), Some(invalid));
            assert_eq!(heap.extend(&mut scope.clone(), value), Err(invalid));
            let (mut own, mut other) = (*scope, *scope);
            assert_eq!(heap.bind_pair(&mut own, &mut other, value), Err(invalid));
        }
        for &term in terms {
            for shape in SHAPES {
                assert_eq!(heap.close(shape, term, scope), Err(invalid));
            }
            assert_eq!(heap.reach(term, scope), Err(invalid));
            assert_eq!(heap.key(term, scope, &mut Key::EMPTY.clone()), Err(invalid));
        }
        assert_eq!(sizes(heap), before);
        for (id, context) in (0_u32..).zip(&heap.contexts).skip(1) {
            assert!(context.parent < id && context.level().word() < ID_LIMIT);
        }
    }

    #[test]
    fn a_scope_from_before_a_clear_cannot_link_to_itself() -> Result<(), Code> {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, 1024, true, true);
        let root = Scope::empty();
        let first = heap.local(0, Val::NONE)?;
        let old = heap.deepen(&root, first)?;
        heap.clear();
        let second = heap.local(1, Val::NONE)?;
        heap.bind(&root, second)?;
        check_refused(&mut heap, &old, &[]);
        Ok(())
    }

    #[test]
    fn scopes_work_only_in_the_heap_and_epoch_that_made_them() -> Result<(), Code> {
        let levels = LevelArena::new();
        for count in [1, 2, 31, 32, 129, 160] {
            for way in 0..6 {
                let source = Source::new(NODES);
                let mut heaps = [
                    Heap::new(&source, NODES, true, true),
                    Heap::new(&source, NODES, true, true),
                ];
                let mut old: Vec<Scope> = Vec::new();
                for round in 0..5_u32 {
                    for heap in &mut heaps {
                        for _ in 0..=round & 1 {
                            heap.clear();
                        }
                        let mut terms = Vec::new();
                        for uses in [&[][..], &[0], &[count - 1]] {
                            terms.push(applied(heap, &levels, uses)?);
                        }
                        let (scope, values) = filled(heap, count, way)?;
                        let mut made = Vec::from([scope]);
                        for &term in &terms {
                            let at = heap.close(Shape::Lam, term, &scope)?;
                            let shallow = heap.terms.range(term, heap.terms.get(term)) <= DEEP;
                            assert_eq!(heap.covers(term, &scope, at), shallow);
                            for stale in &old {
                                assert!(!heap.covers(term, stale, at));
                            }
                            made.push(heap.opened(at)?);
                        }
                        assert_eq!(heap.lookup(&scope, 0).ok(), values.first().copied());
                        for stale in &old {
                            check_refused(heap, stale, &terms);
                        }
                        for scope in &made {
                            heap.bind(scope, Val::NONE)?;
                            heap.deepen(scope, Val::NONE)?;
                        }
                        old.extend(made);
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn roots_with_equal_ids_do_not_carry_over() -> Result<(), Code> {
        let mut levels = LevelArena::new();
        let level = levels.param(NameId(0)).ok_or(Fail::Invalid)?;
        for count in 1..5_u32 {
            let source = Source::new(NODES);
            let mut heaps = [
                Heap::new(&source, NODES, true, true),
                Heap::new(&source, NODES, true, true),
            ];
            let mut old: Vec<(Scope, (u32, u32))> = Vec::new();
            for round in 0..4_u32 {
                for (side, heap) in (0_u32..).zip(&mut heaps) {
                    heap.clear();
                    let term = heap.terms.make(&levels, Node::Sort(level))?;
                    heap.make(Cell::Sort(level))?;
                    let mut fresh = Vec::new();
                    for id in 1..=count {
                        let parts = (round * 100 + side * 10 + id, 0);
                        assert_eq!(heap.root(parts.0, parts.1), Ok(id));
                        fresh.push((heap.scope(id)?, parts));
                    }
                    for (scope, parts) in &fresh {
                        assert_eq!(heap.root_parts(scope.root), Some(*parts));
                        let at = heap.close(Shape::Lam, term, scope)?;
                        assert_eq!(heap.opened(at)?.root, scope.root);
                        assert!(heap.covers(term, scope, at));
                        for (stale, parts) in &old {
                            assert_ne!(heap.root_parts(stale.root), Some(*parts));
                            assert!(!heap.covers(term, stale, at));
                        }
                        let loose = Scope {
                            epoch: UNOPENED,
                            ..*scope
                        };
                        assert!(!heap.covers(term, &loose, at));
                        check_refused(heap, &loose, &[term]);
                    }
                    for (stale, _) in &old {
                        check_refused(heap, stale, &[term]);
                    }
                    for scope in [Scope::empty(), heap.scope(0)?] {
                        let inner = heap.bind(&scope, Val(1))?;
                        assert_eq!(heap.lookup(&inner, 0), Ok(Val(1)));
                    }
                    old.extend(fresh);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn scopes_with_missing_parts_are_refused_and_change_nothing() -> Result<(), Code> {
        let levels = LevelArena::new();
        for roots in 0..4_u32 {
            for count in [1, 31, 129] {
                let source = Source::new(NODES);
                let mut heap = Heap::new(&source, NODES, true, true);
                for params in 0..roots {
                    heap.root(params, 0)?;
                }
                let term = applied(&mut heap, &levels, &[count - 1])?;
                let (scope, _) = filled(&mut heap, count, 1)?;
                let contexts = u32::try_from(heap.contexts.len()).map_err(|_| Fail::Nodes)?;
                for past in [0, 1, 7] {
                    for root in [roots + 1 + past, u32::MAX - past] {
                        assert_eq!(heap.scope(root).err(), Some(Fail::Invalid.into()));
                        let bare = heap.scope(0)?;
                        check_unusable(&mut heap, &Scope { root, ..bare }, &[term]);
                        check_unusable(&mut heap, &Scope { root, ..scope }, &[term]);
                    }
                    for context in [contexts + past, UNKNOWN - 1 - past] {
                        check_unusable(&mut heap, &Scope { context, ..scope }, &[term]);
                    }
                    let gap = usize::try_from(past).unwrap_or(0);
                    let before = sizes(&heap);
                    for bad in [
                        Scope {
                            top: heap.vars.len() + 1 + gap,
                            ..scope
                        },
                        Scope { top: 0, ..scope },
                        Scope {
                            count: u32::MAX - past,
                            ..scope
                        },
                    ] {
                        let invalid = Some(Code::from(Fail::Invalid));
                        assert_eq!(heap.bind(&bad, Val(1)).err(), invalid);
                        assert_eq!(heap.deepen(&bad, Val(1)).err(), invalid);
                        assert_eq!(heap.extend(&mut bad.clone(), Val(1)).err(), invalid);
                    }
                    assert_eq!(sizes(&heap), before);
                }
                for root in 0..=roots {
                    let value = heap.local(count, Val::NONE)?;
                    let scope = heap.deepen(&heap.scope(root)?, value)?;
                    assert_eq!(heap.lookup(&scope, 0), Ok(value));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn a_full_heap_refuses_to_deepen_without_binding() -> Result<(), Code> {
        for room in 2..40 {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, room, true, true);
            let value = heap.local(0, Val::NONE)?;
            let mut scope = Scope::empty();
            for _ in 1..room {
                scope = heap.deepen(&scope, value)?;
            }
            let before = sizes(&heap);
            assert_eq!(heap.deepen(&scope, value).err(), Some(Fail::Nodes.into()));
            assert_eq!(sizes(&heap), before);
        }
        Ok(())
    }

    #[test]
    fn only_closures_open_or_cover() -> Result<(), Code> {
        let levels = LevelArena::new();
        for uses in [&[0_u32][..], &[31], &[33], &[0, 40], &[128], &[]] {
            let mut source = Source::new(NODES);
            source.intern_nat(Nat::ZERO).ok_or(Fail::Nodes)?;
            source.intern_text("").ok_or(Fail::Nodes)?;
            let mut heap = Heap::new(&source, NODES, true, true);
            let (scope, values) = filled(&mut heap, 160, 1)?;
            let term = applied(&mut heap, &levels, uses)?;
            let mut closed = Vec::new();
            for shape in SHAPES {
                let at = heap.close(shape, term, &scope)?;
                closed.push(at);
                check_reads(&mut heap, uses, at, &values)?;
                assert_eq!(heap.covers(term, &scope, at), !uses.contains(&128));
                heap.app(at, at)?;
                for cell in [
                    Cell::PiOf(at),
                    Cell::Proj {
                        name: NameId(0),
                        idx: 0,
                        value: at,
                    },
                    Cell::Local {
                        level: Reach::UNIQUE.word(),
                        ty: at,
                    },
                    Cell::Const {
                        name: NameId(0),
                        levels: 0,
                    },
                    Cell::Sort(LevelId(0)),
                    Cell::Nat(0),
                    Cell::Str(0),
                    Cell::Bytes(0),
                ] {
                    heap.make(cell)?;
                }
            }
            let slots = u32::try_from(heap.slots.len()).map_err(|_| Fail::Nodes)?;
            for id in (0..slots + 8).chain([ID_LIMIT, u32::MAX]) {
                let at = Val(id);
                if !closed.contains(&at) {
                    assert_eq!(heap.opened(at).err(), Some(Fail::Invalid.into()));
                    assert!(!heap.covers(term, &scope, at));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn locals_have_one_level_however_they_are_made() -> Result<(), Code> {
        for share in [false, true] {
            for order in 0..8_u32 {
                let source = Source::new(NODES);
                let mut heap = Heap::new(&source, NODES, true, share);
                for level in [0, 1, 5, 29, 127, 128, ID_LIMIT - 2] {
                    let ty = heap.make(Cell::Sort(LevelId(level)))?;
                    let level = heap.position(level);
                    let alone = Reach::at(level).ok_or(Fail::Nodes)?;
                    let mut made = Vec::new();
                    for step in 0..3 {
                        made.push(if order.wrapping_shr(step) & 1 == 0 {
                            heap.local(level, ty)?
                        } else {
                            heap.make(Cell::Local { level, ty })?
                        });
                    }
                    for &at in &made {
                        assert_eq!(heap.cell(at), Cell::Local { level, ty });
                        assert_eq!((heap.level(at), heap.mark(at)), (alone, alone));
                        assert_eq!(heap.head(at), at);
                        let applied = heap.app(ty, at)?;
                        assert_eq!(heap.level(applied), alone);
                        for cell in [
                            Cell::PiOf(at),
                            Cell::Proj {
                                name: NameId(0),
                                idx: 0,
                                value: at,
                            },
                        ] {
                            let outer = heap.make(cell)?;
                            assert_eq!(heap.level(outer), alone);
                        }
                    }
                    made.dedup();
                    assert_eq!(made.len(), if share { 1 } else { 3 });
                }
                for level in [ID_LIMIT - 1, ID_LIMIT, u32::MAX] {
                    let ty = heap.make(Cell::Sort(LevelId(0)))?;
                    let failed = Err(Fail::Nodes.into());
                    assert_eq!(heap.make(Cell::Local { level, ty }), failed);
                    assert_eq!(heap.local(level, ty), failed);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn cells_are_level_zero_or_refused_when_they_name_no_value() -> Result<(), Code> {
        let mut source = Source::new(NODES);
        for id in 0..64_u32 {
            let mut heap = Heap::new(&source, NODES, true, true);
            let name = NameId(id);
            let missing = [
                Cell::Const {
                    name,
                    levels: id + 1,
                },
                Cell::Nat(id),
                Cell::Str(id),
                Cell::Bytes(id),
            ];
            for cell in missing {
                assert_eq!(heap.make(cell), Err(Fail::Invalid.into()));
            }
            let text = "a".repeat(usize::try_from(id).unwrap_or(0));
            let nat = Nat::from(u64::from(id));
            source.intern_levels(&[LevelId(id)]).ok_or(Fail::Nodes)?;
            source.intern_nat(nat).ok_or(Fail::Nodes)?;
            source.intern_text(&text).ok_or(Fail::Nodes)?;
            let mut heap = Heap::new(&source, NODES, true, true);
            for cell in [
                Cell::Const { name, levels: id },
                Cell::Sort(LevelId(id)),
                Cell::Nat(id),
                Cell::Str(id),
                Cell::Bytes(id),
            ] {
                let at = heap.make(cell)?;
                assert_eq!((heap.cell(at), heap.level(at)), (cell, Reach::EMPTY));
                assert_eq!(heap.make(cell), Ok(at));
            }
            let size = heap.size();
            let term = TermId(id);
            for cell in [
                Cell::Void,
                Cell::App { start: 0, count: 1 },
                Cell::AppStep {
                    prev: Val::NONE,
                    arg: Val::NONE,
                    count: 2,
                },
                Cell::Lam { term, env: id },
                Cell::Pi { term, env: id },
                Cell::Thunk { term, env: id },
            ] {
                assert_eq!(heap.make(cell), Err(Fail::Invalid.into()));
            }
            assert_eq!(heap.size(), size);
        }
        Ok(())
    }

    fn joined_level(heap: &Heap<'_>, view: &[Val], uses: &[u32]) -> Reach {
        uses.iter()
            .filter_map(|&idx| {
                view.get(usize::try_from(idx).unwrap_or(usize::MAX))
                    .copied()
            })
            .filter(|&v| v != Val::NONE)
            .map(|v| heap.level(v))
            .fold(Reach::EMPTY, Reach::max)
    }

    #[test]
    fn paired_deepening_bounds_reach_and_preserves_frame_isolation() -> Result<(), Code> {
        let levels = LevelArena::new();
        for outer_count in [0_u32, 1, 7, 35, 135] {
            for outer_way in [0_u32, 1] {
                for closed_env in [true, false] {
                    let source = Source::new(NODES);
                    let mut heap = Heap::new(&source, NODES, true, true);
                    let (mut scope, mut scope_view) = filled(&mut heap, outer_count, outer_way)?;
                    let outer_last = outer_count.saturating_sub(1);
                    let seed_uses: &[u32] = if closed_env || outer_count == 0 {
                        &[]
                    } else {
                        &[outer_last]
                    };
                    let seed_term = applied(&mut heap, &levels, seed_uses)?;
                    let closure = heap.close(Shape::Pi, seed_term, &scope)?;
                    let mut frame = heap.opened(closure)?;
                    let mut frame_view: Vec<Val> = if closed_env || outer_count == 0 {
                        Vec::new()
                    } else {
                        (0..outer_count)
                            .map(|idx| {
                                if captured(&[outer_last], idx) {
                                    scope_view
                                        .get(usize::try_from(idx).unwrap_or(0))
                                        .copied()
                                        .unwrap_or(Val::NONE)
                                } else {
                                    Val::NONE
                                }
                            })
                            .collect()
                    };
                    for step in 0..145_u32 {
                        let value = if step & 7 == 3 {
                            Val::NONE
                        } else {
                            let lvl = if step & 1 == 0 {
                                step.saturating_mul(3)
                            } else {
                                500_u32.saturating_sub(step)
                            };
                            heap.local(lvl, Val::NONE)?
                        };
                        scope = heap.deepen_pair(&scope, &mut frame, value)?;
                        scope_view.insert(0, value);
                        frame_view.insert(0, value);
                        if matches!(step, 0 | 30 | 31 | 32 | 127 | 128 | 129 | 144) {
                            let uses = [0_u32, step];
                            let term = applied(&mut heap, &levels, &uses)?;
                            for (own, view) in [(&frame, &frame_view), (&scope, &scope_view)] {
                                let least = joined_level(&heap, view, &uses);
                                assert!(least.within(heap.reach(term, own)?));
                            }
                            if step >= DEEP && closed_env {
                                let all_frame = frame_view
                                    .iter()
                                    .filter(|&&v| v != Val::NONE)
                                    .map(|&v| heap.level(v))
                                    .fold(Reach::EMPTY, Reach::max);
                                assert_eq!(heap.reach(term, &frame)?, all_frame);
                            }
                            let closed_frame = heap.close(Shape::Thunk, term, &frame)?;
                            check_reads(&mut heap, &uses, closed_frame, &frame_view)?;
                            if closed_env && outer_count > 0 {
                                let opened_again = heap.opened(closed_frame)?;
                                assert_eq!(
                                    heap.lookup(&opened_again, step.saturating_add(1)),
                                    Err(Fail::Loose.into())
                                );
                            }
                        }
                    }
                    let stale = Scope {
                        epoch: UNOPENED,
                        count: 1,
                        ..frame
                    };
                    let before = sizes(&heap);
                    assert_eq!(
                        heap.deepen_pair(&scope, &mut stale.clone(), Val::NONE)
                            .err(),
                        Some(Fail::Invalid.into())
                    );
                    assert_eq!(sizes(&heap), before);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn intern_app_arity_and_apply_more_match_reference_model() -> Result<(), Code> {
        use alloc::collections::BTreeMap;

        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut model: BTreeMap<(u32, Vec<u32>), Val> = BTreeMap::new();
        let mut heads = Vec::new();
        for i in 0..8_u32 {
            heads.push(heap.make(Cell::Sort(LevelId(i)))?);
        }
        let first_head = heads.first().copied().ok_or(Fail::Invalid)?;
        let mut atoms = Vec::new();
        for i in 0..24_u32 {
            atoms.push(heap.local(i, first_head)?);
        }
        let mut rng = 0x1234_5678_9abc_def0_u64;
        let mut next = |bound: usize| -> usize {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            usize::try_from(rng % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
        };
        for step in 0..2_000_u32 {
            let func = heads.get(next(heads.len())).copied().ok_or(Fail::Invalid)?;
            let arity = match next(12) {
                0 => 0,
                1..=3 => 1,
                4..=6 => 2,
                7 => 3,
                8 => 5,
                9 => 17,
                10 => 64,
                _ => 73,
            };
            let mut args = Vec::with_capacity(arity);
            for _ in 0..arity {
                args.push(atoms.get(next(atoms.len())).copied().ok_or(Fail::Invalid)?);
            }
            let direct = heap.apply(func, &args)?;
            if arity == 0 {
                assert_eq!(direct, func);
                continue;
            }
            let key = (func.0, args.iter().map(|v| v.0).collect::<Vec<_>>());
            match model.get(&key).copied() {
                Some(prev) => assert_eq!(direct, prev, "step {step} arity {arity}"),
                None => {
                    model.insert(key, direct);
                }
            }
            assert_eq!(heap.head(direct), func);
            let mut collected = Vec::new();
            heap.extend_args(direct, &mut collected)?;
            assert_eq!(collected.as_slice(), args.as_slice());
            assert_eq!(heap.app_arity(direct), args.len());
            if arity <= FLAT_APP_LIMIT {
                assert_eq!(heap.args(direct), args.as_slice());
            } else {
                assert!(matches!(heap.cell(direct), Cell::AppStep { .. }));
            }
            let expected_level = args
                .iter()
                .fold(heap.level(func), |acc, &v| acc.max(heap.level(v)));
            assert_eq!(heap.level(direct), expected_level);

            if let &[single] = args.as_slice() {
                assert_eq!(heap.app(func, single)?, direct);
            } else {
                let split = 1 + next(arity - 1);
                let (front, back) = args.split_at(split);
                let partial = heap.apply(func, back)?;
                let chained = if let &[single] = front {
                    heap.app(partial, single)?
                } else {
                    heap.apply(partial, front)?
                };
                assert_eq!(chained, direct, "apply_more mismatch at step {step}");
                assert_eq!(heap.prefix(direct, back.len())?, partial);
            }
        }

        let mut tight = Heap::new(&source, 8, true, true);
        let h = tight.make(Cell::Sort(LevelId(0)))?;
        let a = tight.local(1, h)?;
        let b = tight.local(2, h)?;
        let c = tight.local(3, h)?;
        let _ = tight.apply(h, &[a, b, c, a, b, c, a, b])?;
        let before = (tight.slots.len(), tight.args.len(), tight.tables_size());
        assert_eq!(tight.app(h, a), Err(Fail::Nodes.into()));
        assert_eq!(tight.apply(h, &[a, b]), Err(Fail::Nodes.into()));
        assert_eq!(tight.apply(h, &[a, b, c, b]), Err(Fail::Nodes.into()));
        assert_eq!(
            (tight.slots.len(), tight.args.len(), tight.tables_size()),
            before
        );
        Ok(())
    }

    fn colliding<const N: usize>(head: Val, values: &[Val]) -> Vec<[[Val; N]; 2]> {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut seen: BTreeMap<u32, [Val; N]> = BTreeMap::new();
        let mut found = Vec::new();
        for _ in 0..1 << 18 {
            let args = core::array::from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let at = index(split(state).0) & values.len().wrapping_sub(1);
                values.get(at).copied().unwrap_or(head)
            });
            if let Some(other) = seen.insert(hash_app_n(head, &args), args)
                && other != args
            {
                found.push([other, args]);
            }
        }
        found
    }

    fn keep_apart<const N: usize>(heap: &mut Heap<'_>, values: &[Val]) -> Result<(), Code> {
        let &function = values.first().ok_or(Fail::Invalid)?;
        let collisions = colliding::<N>(function, values);
        assert!(!collisions.is_empty(), "no collision at arity {N}");
        for both in collisions {
            let mut made = Vec::new();
            for args in both {
                let mut padded = [function; SHORT_APP];
                for (slot, arg) in padded.iter_mut().zip(args) {
                    *slot = arg;
                }
                let value = heap.apply_short(function, &padded, N)?;
                assert_eq!(heap.args(value), args);
                assert_eq!(heap.apply(function, &args)?, value);
                made.push(value);
            }
            assert_ne!(made.first(), made.last(), "{both:?}");
        }
        Ok(())
    }

    #[test]
    fn spines_with_equal_hashes_stay_apart_at_every_short_arity() -> Result<(), Code> {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let values = (0..1 << 10)
            .map(|level| heap.make(Cell::Sort(LevelId(level))))
            .collect::<Result<Vec<_>, _>>()?;
        keep_apart::<3>(&mut heap, &values)?;
        keep_apart::<4>(&mut heap, &values)?;
        keep_apart::<5>(&mut heap, &values)?;
        keep_apart::<6>(&mut heap, &values)?;
        keep_apart::<7>(&mut heap, &values)
    }

    #[test]
    fn full_heap_slots_refuse_app_arities_atomically() -> Result<(), Code> {
        let source = Source::new(NODES);
        let mut slot_tight = Heap::new(&source, 6, true, true);
        let sh = slot_tight.make(Cell::Sort(LevelId(0)))?;
        let sa = slot_tight.local(1, sh)?;
        let sb = slot_tight.local(2, sh)?;
        let sc = slot_tight.local(3, sh)?;
        let _ = slot_tight.app(sh, sa)?;
        let sbefore = (
            slot_tight.slots.len(),
            slot_tight.args.len(),
            slot_tight.tables_size(),
        );
        assert_eq!(slot_tight.app(sh, sb), Err(Fail::Nodes.into()));
        assert_eq!(slot_tight.apply(sh, &[sb, sc]), Err(Fail::Nodes.into()));
        assert_eq!(slot_tight.apply(sh, &[sb, sc, sa]), Err(Fail::Nodes.into()));
        assert_eq!(
            (
                slot_tight.slots.len(),
                slot_tight.args.len(),
                slot_tight.tables_size()
            ),
            sbefore
        );
        Ok(())
    }

    #[test]
    fn key_and_close_agree_across_empty_near_sparse_far_and_deep_scopes() -> Result<(), Code> {
        let levels = LevelArena::new();
        for way in 0..5_u32 {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, NODES, true, true);
            let (mut scope, _) = filled(&mut heap, 160, way)?;
            let mut sparse = Scope::empty();
            for idx in 0..40_u32 {
                let val = if idx & 3 == 1 {
                    Val::NONE
                } else {
                    heap.local(idx.saturating_add(500), Val::NONE)?
                };
                sparse = step(&mut heap, &sparse, val, way, idx)?;
            }
            let closed_empty = applied(&mut heap, &levels, &[])?;
            let closed_empty_val = heap.close(Shape::Thunk, closed_empty, &scope)?;
            assert_eq!(
                heap.close(Shape::Thunk, closed_empty, &sparse)?,
                closed_empty_val
            );
            let mut k1 = Key::EMPTY;
            heap.key(closed_empty, &scope, &mut k1)?;
            assert_eq!(k1.used, 2);
            assert_eq!(k1.cell, Val::NONE);

            for vars_list in [
                &[0_u32][..],
                &[0, 5, 19],
                &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
                &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
                &[0, 31],
                &[0, 15, 32],
                &[0, 127],
                &[0, 128, 155],
            ] {
                let term = applied(&mut heap, &levels, vars_list)?;
                let mut k_a = Key::EMPTY;
                let mut k_b = Key::EMPTY;
                heap.key(term, &scope, &mut k_a)?;
                heap.key(term, &scope, &mut k_b)?;
                assert_eq!(k_a.used, k_b.used);
                assert_eq!(k_a.hash, k_b.hash);
                assert_eq!(k_a.cell, k_b.cell);
                assert_eq!(k_a.words, k_b.words);
                let expects_fallback = vars_list.len() > 14 || vars_list.iter().any(|&v| v >= NEAR);
                if expects_fallback {
                    assert_eq!(k_a.used, 0);
                    let closed = heap.close(Shape::Thunk, term, &scope)?;
                    assert_eq!(k_a.cell, closed);
                } else {
                    assert_eq!(k_a.used, vars_list.len().saturating_add(2));
                    assert_eq!(k_a.cell, Val::NONE);
                }
            }

            let outer_term = applied(&mut heap, &levels, &[0, 3, 7, 15, 22])?;
            let outer_lam = heap.close(Shape::Lam, outer_term, &sparse)?;
            let mut inner = heap.opened(outer_lam)?;
            let extra = heap.local(999, Val::NONE)?;
            inner = heap.bind(&inner, extra)?;
            let mut k_outer = Key::EMPTY;
            heap.key(outer_term, &inner, &mut k_outer)?;
            let mut k_check = Key::EMPTY;
            heap.key(outer_term, &inner, &mut k_check)?;
            assert_eq!(k_outer.used, k_check.used);
            assert_eq!(k_outer.hash, k_check.hash);
            assert_eq!(k_outer.words, k_check.words);

            let prev_val = heap.local(1_000, Val::NONE)?;
            scope = heap.deepen(&scope, prev_val)?;
            let deep_term = applied(&mut heap, &levels, &[0, 140])?;
            let d1 = heap.close(Shape::Pi, deep_term, &scope)?;
            let d2 = heap.close(Shape::Pi, deep_term, &scope)?;
            assert_eq!(d1, d2);
        }
        Ok(())
    }

    #[test]
    fn proj_cells_dedup_and_respect_epoch_clears() -> Result<(), Code> {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let base = heap.make(Cell::Sort(LevelId(0)))?;
        let p1 = heap.make(Cell::Proj {
            name: NameId(7),
            idx: 2,
            value: base,
        })?;
        let p2 = heap.make(Cell::Proj {
            name: NameId(7),
            idx: 2,
            value: base,
        })?;
        let p3 = heap.make(Cell::Proj {
            name: NameId(7),
            idx: 3,
            value: base,
        })?;
        assert_eq!(p1, p2);
        assert_ne!(p1, p3);
        let mut tight = Heap::new(&source, 2, true, true);
        let s = tight.make(Cell::Sort(LevelId(0)))?;
        assert_eq!(
            tight.make(Cell::Proj {
                name: NameId(1),
                idx: 0,
                value: s,
            }),
            Err(Fail::Nodes.into())
        );
        heap.clear();
        let fresh = heap.make(Cell::Sort(LevelId(0)))?;
        assert_eq!(
            heap.make(Cell::Proj {
                name: NameId(7),
                idx: 2,
                value: fresh,
            })?,
            Val(2)
        );
        Ok(())
    }

    fn heap_state(heap: &Heap<'_>) -> [usize; 9] {
        [
            heap.slots.len(),
            heap.pool.len(),
            heap.args.len(),
            heap.vars.len(),
            heap.roots.len(),
            heap.contexts.len(),
            heap.skips.len(),
            heap.buffer.len(),
            usize::try_from(heap.anchor_contexts).unwrap_or(usize::MAX),
        ]
    }

    fn fill_to_capacity<T>(vec: &mut Vec<T>, make: impl FnMut() -> T) {
        let gap = vec.capacity().saturating_sub(vec.len());
        vec.extend(core::iter::repeat_with(make).take(gap));
    }

    fn expect_oom<T: core::fmt::Debug>(
        heap: &mut Heap<'_>,
        target: super::heap_reserve_probe::Target,
        run: impl FnOnce(&mut Heap<'_>) -> Result<T, Code>,
    ) {
        let before = heap_state(heap);
        super::heap_reserve_probe::set_fail_next(Some(target));
        let got = run(heap);
        assert!(
            !super::heap_reserve_probe::take(target),
            "probe {target:?} was not triggered"
        );
        assert_eq!(got.err(), Some(Code::from(Fail::Nodes)), "{target:?}");
        assert_eq!(heap_state(heap), before, "{target:?}");
    }

    #[test]
    fn heap_pool_slots_args_and_skips_oom_fail_atomically() -> Result<(), Code> {
        use super::heap_reserve_probe::Target;

        let mut source = Source::new(NODES);
        source.intern_levels(&[LevelId(0)]).ok_or(Fail::Nodes)?;
        let levels = LevelArena::new();
        let mut heap = Heap::new(&source, NODES, true, true);
        let sort0 = heap.make(Cell::Sort(LevelId(0)))?;
        let a = heap.local(1, sort0)?;
        let b = heap.local(2, sort0)?;
        let c = heap.local(3, sort0)?;
        let root = heap.root(0, 0)?;
        let scoped = heap.scope(root)?;
        let lam_closed = heap.terms.make(&levels, Node::BVar(0))?;
        let lam_closed = heap
            .terms
            .make(&levels, Node::Lam(lam_closed, lam_closed))?;
        let mut l2 = LevelArena::new();
        let pl = l2.param(NameId(0)).ok_or(Fail::Invalid)?;
        let rooted_term = heap.terms.make(&l2, Node::Sort(pl))?;
        let rooted_scope = heap.scope(root)?;
        let near_term = applied(&mut heap, &levels, &[0])?;
        let near_scope = heap.bind(&scoped, a)?;

        let slot_gap = heap.slots.capacity().saturating_sub(heap.slots.len());
        for i in 0..slot_gap {
            let lvl = LevelId(u32::try_from(i.saturating_add(10)).unwrap_or(u32::MAX));
            heap.make(Cell::Sort(lvl))?;
        }
        expect_oom(&mut heap, Target::Slots, |hp| {
            hp.make(Cell::Sort(LevelId(999)))
        });
        expect_oom(&mut heap, Target::Slots, |hp| hp.app(a, b));
        expect_oom(&mut heap, Target::Slots, |hp| {
            hp.close(Shape::Lam, lam_closed, &scoped)
        });
        expect_oom(&mut heap, Target::Slots, |hp| {
            hp.close(Shape::Lam, rooted_term, &rooted_scope)
        });
        expect_oom(&mut heap, Target::Slots, |hp| {
            hp.close(Shape::Thunk, near_term, &near_scope)
        });
        let added = heap.make(Cell::Sort(LevelId(999)))?;
        assert_eq!(
            added,
            Val(u32::try_from(heap.slots.len().wrapping_sub(1)).map_err(|_| Fail::Nodes)?)
        );

        fill_to_capacity(&mut heap.pool, || 0);
        assert_eq!(heap.pool.len(), heap.pool.capacity());
        expect_oom(&mut heap, Target::Pool, |hp| {
            hp.close(Shape::Lam, rooted_term, &rooted_scope)
        });
        expect_oom(&mut heap, Target::Pool, |hp| {
            hp.close(Shape::Thunk, near_term, &near_scope)
        });
        let closed_ok = heap.close(Shape::Thunk, near_term, &near_scope)?;
        assert_eq!(heap.opened(closed_ok)?.root, 0);
        let closed_rooted = heap.close(Shape::Lam, rooted_term, &rooted_scope)?;
        assert_eq!(heap.opened(closed_rooted)?.root, root);

        fill_to_capacity(&mut heap.args, || Val::NONE);
        expect_oom(&mut heap, Target::Args, |hp| hp.app(sort0, a));
        expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b]));
        expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b, c]));
        expect_oom(&mut heap, Target::Args, |hp| {
            hp.apply(sort0, &[a, b, c, a, b, c, a, b])
        });
        let app8 = heap.apply(sort0, &[a, b, c, a, b, c, a, b])?;
        assert_eq!(heap.app_arity(app8), 8);

        let full64 = heap.apply(sort0, &[a; FLAT_APP_LIMIT])?;
        fill_to_capacity(&mut heap.skips, || (0, 0));
        expect_oom(&mut heap, Target::Skips, |hp| hp.app(full64, b));
        let step65 = heap.app(full64, b)?;
        assert_eq!(heap.app_arity(step65), FLAT_APP_LIMIT.saturating_add(1));

        Ok(())
    }

    #[test]
    fn empty_pool_sentinel_fails_closed() -> Result<(), Code> {
        let mut source = Source::new(NODES);
        source.intern_levels(&[LevelId(0)]).ok_or(Fail::Nodes)?;
        let levels = LevelArena::new();
        let mut heap = Heap::new(&source, NODES, true, true);
        let sort0 = heap.make(Cell::Sort(LevelId(0)))?;
        let a = heap.local(1, sort0)?;
        let root = heap.root(0, 0)?;
        let scoped = heap.scope(root)?;
        let sort0_term = heap.terms.make(&levels, Node::Sort(LevelId(0)))?;
        let bvar0 = heap.terms.make(&levels, Node::BVar(0))?;
        let lam_closed = heap.terms.make(&levels, Node::Lam(sort0_term, bvar0))?;
        let empty = heap.close(Shape::Lam, lam_closed, &scoped)?;
        assert_eq!(heap.closure(empty).map(|(_, env)| env), Some(0));
        assert_eq!(heap.opened(empty)?.root, 0);

        let mut l2 = LevelArena::new();
        let pl = l2.param(NameId(0)).ok_or(Fail::Invalid)?;
        let rooted_term = heap.terms.make(&l2, Node::Sort(pl))?;
        let rooted_scope = heap.scope(root)?;
        let near_term = applied(&mut heap, &levels, &[0])?;
        let near_scope = heap.bind(&scoped, a)?;

        heap.pool = Vec::new();
        assert_eq!(
            heap.close(Shape::Lam, rooted_term, &rooted_scope),
            Err(Fail::Nodes.into())
        );
        assert_eq!(
            heap.close(Shape::Thunk, near_term, &near_scope),
            Err(Fail::Nodes.into())
        );
        assert_eq!(
            heap.close(Shape::Lam, lam_closed, &scoped),
            Err(Fail::Nodes.into())
        );
        assert_eq!(heap.pool, [0_u32; 0]);
        assert_eq!(heap.opened(empty).err(), Some(Code::from(Fail::Nodes)));

        heap.pool.push(0);
        assert_eq!(heap.opened(empty)?.root, 0);
        let closed_rooted = heap.close(Shape::Lam, rooted_term, &rooted_scope)?;
        assert_eq!(heap.opened(empty)?.root, 0);
        assert_eq!(heap.opened(closed_rooted)?.root, root);
        Ok(())
    }

    fn check_deepen_pair_context_oom(
        heap: &mut Heap<'_>,
        base_scope: &Scope,
        a: Val,
        c: Val,
    ) -> Result<(), Code> {
        use super::heap_reserve_probe::Target;

        let outer = heap.deepen(base_scope, a)?;
        assert_ne!(outer.context, 0);
        let promoted = heap.extend_chain(outer.context, &[c])?.ok_or(Fail::Nodes)?;
        assert!(
            heap.contexts
                .get(index(promoted))
                .is_some_and(|ctx| ctx.is_anchor())
        );
        let mut inner_frame = Scope::empty();
        assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
        fill_to_capacity(&mut heap.contexts, || super::Context {
            parent: 0,
            jump: 0,
            depth: 0,
            value: Val::NONE,
            level: 0,
        });
        let mandatory_before = heap.mandatory_contexts();
        let vars_before = heap.vars.len();
        expect_oom(heap, Target::Contexts, |hp| {
            hp.deepen_pair(&outer, &mut inner_frame, c)
        });
        assert_eq!(heap.mandatory_contexts(), mandatory_before);
        assert_eq!(heap.vars.len(), vars_before);
        assert!(
            heap.contexts
                .get(index(promoted))
                .is_some_and(|ctx| ctx.is_anchor())
        );
        assert_eq!(inner_frame.context, 0);
        assert_eq!(inner_frame.count, 0);
        assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
        let deepened = heap.deepen_pair(&outer, &mut inner_frame, c)?;
        assert_eq!(deepened.context, promoted);
        assert!(
            heap.contexts
                .get(index(promoted))
                .is_some_and(|ctx| !ctx.is_anchor())
        );
        assert!(heap.known_contexts.seek(0, c.0).is_ok());
        assert_eq!(inner_frame.count, 1);
        Ok(())
    }

    fn check_eta_spine_slots_oom(heap: &mut Heap<'_>, h: Val, a: Val, b: Val) {
        use super::heap_reserve_probe::Target;

        let mut spine = super::EtaSpine::new(heap, h, a, h);
        assert_eq!(spine.level, heap.level(a));
        fill_to_capacity(&mut heap.slots, || super::Slot {
            cell: Cell::Sort(LevelId(0)),
            level: Reach::EMPTY,
            head: Val::NONE,
        });
        let slots_before = heap.slots.len();
        super::heap_reserve_probe::set_fail_next(Some(Target::Slots));
        assert_eq!(spine.push(heap, b, h), Err(Fail::Nodes.into()));
        assert!(!super::heap_reserve_probe::take(Target::Slots));
        assert_eq!(heap.slots.len(), slots_before);
        assert_eq!(spine.level, heap.level(a));
        assert_eq!(spine.locals.len(), 0);
        assert!(spine.push(heap, b, h).is_ok());
        let made = spine.locals.last().map_or(Reach::VOID, |&v| heap.mark(v));
        let used = heap.level(a).max(heap.level(b));
        assert!(used.misses(made));
        assert_eq!(spine.level, used.max(made));
        assert_eq!(spine.locals.len(), 1);
    }

    #[test]
    fn heap_buffer_joined_vars_roots_contexts_and_eta_oom_fail_atomically() -> Result<(), Code> {
        use super::heap_reserve_probe::Target;

        let levels = LevelArena::new();
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let h = heap.make(Cell::Sort(LevelId(0)))?;
        let a = heap.local(1, h)?;
        let b = heap.local(2, h)?;
        let (far_scope, far_vals) = filled(&mut heap, 40, 0)?;
        let far_term = applied(&mut heap, &levels, &[0, 35])?;
        expect_oom(&mut heap, Target::Buffer, |hp| {
            hp.close(Shape::Lam, far_term, &far_scope)
        });
        assert_eq!(heap.buffer.capacity(), 0);
        let far_ok = heap.close(Shape::Lam, far_term, &far_scope)?;
        check_reads(&mut heap, &[0, 35], far_ok, &far_vals)?;

        let app2 = heap.apply(h, &[a, b])?;
        heap.joined.clear();
        expect_oom(&mut heap, Target::Joined, |hp| hp.apply(app2, &[a, b]));
        assert_eq!(heap.joined.capacity(), 0);
        expect_oom(&mut heap, Target::Joined, |hp| hp.prefix(app2, 1));
        assert_eq!(heap.joined.capacity(), 0);
        assert_eq!(heap.prefix(app2, 1)?, heap.app(h, b)?);

        fill_to_capacity(&mut heap.vars, || Val::NONE);
        let base_scope = Scope::empty();
        expect_oom(&mut heap, Target::Vars, |hp| hp.bind(&base_scope, a));
        let mut frame = heap.root_frame(0)?;
        expect_oom(&mut heap, Target::Vars, |hp| hp.grow(&mut frame, a));
        expect_oom(&mut heap, Target::Vars, |hp| hp.deepen(&base_scope, a));
        let bound = heap.bind(&base_scope, a)?;
        assert_eq!(heap.lookup(&bound, 0), Ok(a));

        fill_to_capacity(&mut heap.roots, || (0, 0));
        expect_oom(&mut heap, Target::Roots, |hp| hp.root(10, 0));
        assert!(heap.known_roots.seek(10, 0).is_err());
        assert!(heap.root(10, 0)? > 0);

        let anchor = heap.extend_chain(0, &[a])?.ok_or(Fail::Nodes)?;
        fill_to_capacity(&mut heap.contexts, || super::Context {
            parent: 0,
            jump: 0,
            depth: 0,
            value: Val::NONE,
            level: 0,
        });
        let linked_before = heap.contexts.len();
        let before_anchors = heap.anchor_contexts;
        expect_oom(&mut heap, Target::Contexts, |hp| hp.deepen(&base_scope, b));
        assert!(heap.known_contexts.seek(0, b.0).is_err());
        expect_oom(&mut heap, Target::Contexts, |hp| hp.link(anchor, b));
        assert_eq!(heap.contexts.len(), linked_before);
        assert_eq!(heap.anchor_contexts, before_anchors);
        assert!(heap.known_contexts.seek(anchor, b.0).is_err());
        assert!(usize::try_from(heap.link(anchor, b)?).unwrap_or(0) >= linked_before);

        let c = heap.local(3, h)?;
        check_deepen_pair_context_oom(&mut heap, &base_scope, a, c)?;

        let mut spine = super::EtaSpine::new(&heap, h, a, h);
        let before_eta = (heap.slots.len(), spine.level, spine.locals.len());
        super::heap_reserve_probe::set_fail_next(Some(Target::EtaLocals));
        assert_eq!(spine.push(&mut heap, h, h), Err(Fail::Nodes.into()));
        assert_eq!(
            (heap.slots.len(), spine.level, spine.locals.len()),
            before_eta
        );
        assert!(spine.push(&mut heap, h, h).is_ok());
        assert_eq!(spine.locals.len(), 1);

        check_eta_spine_slots_oom(&mut heap, h, a, b);
        Ok(())
    }

    #[test]
    fn pair_map_and_out_args_oom_fail_atomically() -> Result<(), Code> {
        use super::heap_reserve_probe::Target;
        const STEP_ARGS: usize = super::FLAT_APP_LIMIT.saturating_add(4);

        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let h = heap.make(Cell::Sort(LevelId(0)))?;
        let a = heap.local(1, h)?;
        let b = heap.local(2, h)?;
        let base_scope = Scope::empty();

        expect_oom(&mut heap, Target::KnownRoots, |hp| hp.root(11, 0));
        assert!(heap.known_roots.seek(11, 0).is_err());
        assert!(heap.root(11, 0)? > 0);

        expect_oom(&mut heap, Target::KnownContexts, |hp| hp.link(0, a));
        assert!(heap.known_contexts.seek(0, a.0).is_err());
        let linked = heap.link(0, a)?;
        assert!(linked > 0);

        let anchor = heap.extend_chain(0, &[b])?.ok_or(Fail::Nodes)?;
        let mut frame = base_scope;
        let outer = heap.deepen(&base_scope, a)?;
        assert!(
            heap.contexts
                .get(index(anchor))
                .is_some_and(|ctx| ctx.is_anchor())
        );
        let mandatory_before = heap.mandatory_contexts();
        expect_oom(&mut heap, Target::KnownContexts, |hp| {
            hp.deepen_pair(&outer, &mut frame, b)
        });
        assert_eq!(heap.mandatory_contexts(), mandatory_before);
        assert!(
            heap.contexts
                .get(index(anchor))
                .is_some_and(|ctx| ctx.is_anchor())
        );
        assert!(heap.known_contexts.seek(outer.context, b.0).is_err());

        let args = [a; STEP_ARGS];
        let app = heap.apply(h, &args)?;
        let mut out = Vec::new();
        super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
        assert_eq!(heap.extend_args(app, &mut out), Err(Fail::Nodes.into()));
        assert!(!super::heap_reserve_probe::take(Target::OutArgs));
        assert_eq!(out.as_slice(), &[]);
        heap.extend_args(app, &mut out)?;
        assert_eq!(out.len(), args.len());

        let mut peeled = Vec::new();
        assert!(peeled.try_reserve_exact(1).is_ok());
        peeled.push(h);
        super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
        assert_eq!(
            heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE),
            Err(Fail::Nodes.into())
        );
        assert!(!super::heap_reserve_probe::take(Target::OutArgs));
        assert_eq!(peeled.as_slice(), &[h]);
        let (_, _, walked) = heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE)?;
        assert!(walked > 0);
        assert_eq!(peeled.len(), 1_usize.saturating_add(walked));
        Ok(())
    }
}

#[cfg(test)]
mod keys_test;
#[cfg(test)]
mod local_reuse_test;
