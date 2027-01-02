mod app_and_local;
mod eta;
mod scope_ops;
mod spread;

use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[cfg(test)]
use self::eta::EtaSpine;
pub(super) use self::eta::{EtaEnv, failed_key, pair_key, run_eta, run_partial_eta};
use super::fail::{Code, Fail};
use super::machine::Spines;
use super::recall::WarmBinders;
use super::source::Source;
use super::table::{
    CompactInterner, PairL1, PairMap, TaggedPairL1, hash_pair, hash_tagged_pair, hash_triple,
    hash1, index, pair, try_shrink_to,
};
use super::tally::{Event, hit};
use super::term::{self, TermId, Terms};
use crate::level::{LevelId, NameId};

const ID_LIMIT: u32 = (1 << 31) - 1;
const NEAR: u32 = 31;
const UNKNOWN: u32 = u32::MAX;
const FAR: u32 = 1 << NEAR;
pub(super) const EPOCH: usize = 1 << 16;
pub(super) const WIDE_EPOCH: usize = 3 << 16;
pub(super) const VAST_EPOCH: usize = 6 << 16;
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
    spread: u32,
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
            spread: 0,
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
#[cfg_attr(feature = "verify-caches", derive(Clone))]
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
const _: () = assert!(core::mem::size_of::<Heap<'_>>() == 1528);
#[cfg(all(not(test), target_pointer_width = "64"))]
const _: () = assert!(core::mem::size_of::<super::state::Core<'_>>() == 5664);
#[cfg(all(not(test), target_pointer_width = "32"))]
const _: () = assert!(core::mem::size_of::<Heap<'_>>() == 800);
#[cfg(all(not(test), target_pointer_width = "32"))]
const _: () = assert!(core::mem::size_of::<super::state::Core<'_>>() == 3024);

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
    pub fn both_flat(&self, left: Val, right: Val, count: usize) -> bool {
        self.args(left).len() == count && self.args(right).len() == count
    }

    #[inline]
    pub fn last_apart(
        &self,
        left: Val,
        right: Val,
        until: usize,
    ) -> Result<Option<(usize, Val, Val)>, Code> {
        let own = self.args(left).get(..until).ok_or(Fail::Invalid)?;
        let other = self.args(right).get(..until).ok_or(Fail::Invalid)?;
        let pairs = own.iter().zip(other).enumerate().rev();
        let mut apart = pairs.filter(|(_, (x, y))| x != y);
        Ok(apart.next().map(|(at, (&x, &y))| (at, x, y)))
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
}

#[cfg(test)]
mod keys_test;
#[cfg(test)]
mod local_reuse_test;
#[cfg(test)]
mod tests;
