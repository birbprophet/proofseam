#[cfg(feature = "verify-caches")]
pub mod audit;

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
use super::machine::ProjFrame;
use super::recall::{Fixed, Found, Key, QuoteMap, Recall, Sights};
use super::table::{Kept, Memo, Paged, hash1, index, pair, stacked, try_box};
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{self, Cell, EPOCH, Heap, Reach, VAST_EPOCH, Val, WIDE_EPOCH};
use super::words::Word;

const MEMO_LIMIT: usize = 1 << 17;
const EQUAL_LEVELS: u32 = 1 << 31;
const QUOTE_MAP_LIMIT: usize = 1 << 22;
const RECENT_BUCKETS: usize = 512;
const MAX_RECENT_ENTRIES: usize = 4096;
const MAX_RECENT_LIMBS: usize = 1 << 20;
const INITIAL_RECENT_ENTRIES: usize = 16;
const NONE_ENTRY: u32 = u32::MAX;
pub(super) const STRIDE_BITS: u32 = 3;
const MOST_SPARED: usize = 1 << 22;
const FLAG_PERSIST: u8 = 1;
const FLAG_ERASE: u8 = 2;
const FLAG_WIDE: u8 = 4;
const FLAG_VAST: u8 = 8;
#[cfg(feature = "verify-caches")]
const FLAG_SHADOW: u8 = 16;
#[cfg(all(test, feature = "verify-caches"))]
const FLAG_KEEN: u8 = 32;
const REMOVABLE: [u32; 3] = [13, 12, 11];

#[derive(Clone, Debug)]
struct RecentNatEntry {
    at: Val,
    value: Nat,
    limbs_cap: usize,
    prev: u32,
    next: u32,
    recent: bool,
}

#[derive(Clone, Debug)]
struct RecentNatInner {
    buckets: Box<[u32]>,
    entries: Vec<RecentNatEntry>,
    free_head: u32,
    clock: usize,
    limbs_cap_total: usize,
}

fn try_clone_nat_with(
    value: &Nat,
    mut reserve: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
) -> Option<(Nat, usize)> {
    let src = value.as_limbs();
    if let [single] = src {
        return Some((Nat::from_u64(*single), 0));
    }
    let mut limbs = Vec::new();
    reserve(&mut limbs, src.len())?;
    if limbs.capacity() < src.len() {
        return None;
    }
    limbs.extend_from_slice(src);
    let raw_cap = limbs.capacity();
    let cloned = Nat::from_limbs(limbs);
    let cap = if cloned.to_u64().is_some() {
        0
    } else {
        raw_cap
    };
    Some((cloned, cap))
}

impl RecentNatInner {
    fn bucket(at: Val) -> usize {
        index(hash1(u64::from(at.0))) & RECENT_BUCKETS.wrapping_sub(1)
    }

    fn try_new_with(
        reserve_inner: &mut impl FnMut(&mut Vec<Self>, usize) -> Option<()>,
        reserve_buckets: &mut impl FnMut(&mut Vec<u32>, usize) -> Option<()>,
        reserve_entries: &mut impl FnMut(&mut Vec<RecentNatEntry>, usize) -> Option<()>,
    ) -> Option<Box<[Self; 1]>> {
        let mut buckets = Vec::new();
        reserve_buckets(&mut buckets, RECENT_BUCKETS)?;
        if buckets.capacity() != RECENT_BUCKETS {
            return None;
        }
        buckets.resize(RECENT_BUCKETS, NONE_ENTRY);
        let mut entries = Vec::new();
        reserve_entries(&mut entries, INITIAL_RECENT_ENTRIES)?;
        if entries.capacity() < INITIAL_RECENT_ENTRIES {
            return None;
        }
        let mut boxed = Vec::new();
        reserve_inner(&mut boxed, 1)?;
        if boxed.capacity() != 1 {
            return None;
        }
        boxed.push(Self {
            buckets: buckets.into_boxed_slice(),
            entries,
            free_head: NONE_ENTRY,
            clock: 0,
            limbs_cap_total: 0,
        });
        boxed.into_boxed_slice().try_into().ok()
    }

    const fn size(&self) -> usize {
        size_of::<Self>()
            .saturating_add(self.buckets.len().saturating_mul(size_of::<u32>()))
            .saturating_add(
                self.entries
                    .capacity()
                    .saturating_mul(size_of::<RecentNatEntry>()),
            )
            .saturating_add(self.limbs_cap_total.saturating_mul(size_of::<u64>()))
    }

    fn find_slot(&self, at: Val) -> Option<usize> {
        let mut cur = *self.buckets.get(Self::bucket(at))?;
        for _ in 0..self.entries.len() {
            if cur == NONE_ENTRY {
                return None;
            }
            let slot = index(cur);
            let entry = self.entries.get(slot)?;
            if entry.at == at {
                return Some(slot);
            }
            cur = entry.next;
        }
        None
    }

    fn unlink(&mut self, at: Val, prev: u32, next: u32) {
        if prev == NONE_ENTRY {
            if let Some(head) = self.buckets.get_mut(Self::bucket(at)) {
                *head = next;
            }
        } else if let Some(prev_entry) = self.entries.get_mut(index(prev)) {
            prev_entry.next = next;
        }
        if next != NONE_ENTRY
            && let Some(next_entry) = self.entries.get_mut(index(next))
        {
            next_entry.prev = prev;
        }
    }

    fn link_head(&mut self, at: Val, slot: u32) {
        let Some(head) = self.buckets.get_mut(Self::bucket(at)) else {
            return;
        };
        let old_head = *head;
        *head = slot;
        if let Some(entry) = self.entries.get_mut(index(slot)) {
            entry.prev = NONE_ENTRY;
            entry.next = old_head;
        }
        if old_head != NONE_ENTRY
            && let Some(old_entry) = self.entries.get_mut(index(old_head))
        {
            old_entry.prev = slot;
        }
    }

    fn evict_one(&mut self, len: &mut usize, limbs: &mut usize) -> bool {
        if *len == 0 || self.entries.is_empty() {
            return false;
        }
        let total = self.entries.len();
        let limit = total.saturating_mul(2);
        let mut scanned = 0_usize;
        while scanned < limit {
            if self.clock >= total {
                self.clock = 0;
            }
            let slot = self.clock;
            self.clock = self.clock.wrapping_add(1);
            if self.clock >= total {
                self.clock = 0;
            }
            scanned = scanned.saturating_add(1);
            let Some(entry) = self.entries.get_mut(slot) else {
                return false;
            };
            if entry.at == Val::NONE {
                continue;
            }
            if entry.recent {
                entry.recent = false;
                continue;
            }
            let Ok(slot_u32) = u32::try_from(slot) else {
                return false;
            };
            let at = entry.at;
            let prev = entry.prev;
            let next = entry.next;
            let entry_limbs = entry.value.as_limbs().len();
            let entry_cap = entry.limbs_cap;
            entry.at = Val::NONE;
            entry.value = Nat::ZERO;
            entry.limbs_cap = 0;
            entry.recent = false;
            entry.prev = NONE_ENTRY;
            entry.next = self.free_head;
            self.free_head = slot_u32;
            self.unlink(at, prev, next);
            *len = len.saturating_sub(1);
            *limbs = limbs.saturating_sub(entry_limbs);
            self.limbs_cap_total = self.limbs_cap_total.saturating_sub(entry_cap);
            return true;
        }
        false
    }

    fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.entries.clear();
            self.buckets.fill(NONE_ENTRY);
        }
        self.free_head = NONE_ENTRY;
        self.clock = 0;
        self.limbs_cap_total = 0;
    }
}

#[derive(Clone, Debug)]
struct RecentNatCache {
    inner: Option<Box<[RecentNatInner; 1]>>,
    len: usize,
    limbs: usize,
}

const _: () = assert!(size_of::<RecentNatCache>() == size_of::<Vec<(Val, Nat)>>());
const _: () = assert!(align_of::<RecentNatCache>() == align_of::<Vec<(Val, Nat)>>());

impl RecentNatCache {
    const fn new() -> Self {
        Self {
            inner: None,
            len: 0,
            limbs: 0,
        }
    }

    #[cfg(test)]
    const fn len(&self) -> usize {
        self.len
    }

    const fn size(&self) -> usize {
        match &self.inner {
            Some(boxed) => {
                let [inner] = &**boxed;
                inner.size()
            }
            None => 0,
        }
    }

    fn clear(&mut self) {
        if let Some([inner]) = self.inner.as_deref_mut() {
            inner.clear();
        }
        self.len = 0;
        self.limbs = 0;
    }

    #[cfg(test)]
    fn get(&mut self, at: Val) -> Option<&Nat> {
        if at == Val::NONE {
            return None;
        }
        let [inner] = self.inner.as_deref_mut()?;
        let slot = inner.find_slot(at)?;
        let entry = inner.entries.get_mut(slot)?;
        entry.recent = true;
        Some(&entry.value)
    }

    fn get_owned(&mut self, at: Val) -> Option<Nat> {
        self.get_owned_with(at, |v, n| v.try_reserve_exact(n).ok())
    }

    fn get_owned_with(
        &mut self,
        at: Val,
        reserve_limbs: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
    ) -> Option<Nat> {
        if at == Val::NONE {
            return None;
        }
        let [inner] = self.inner.as_deref_mut()?;
        let slot = inner.find_slot(at)?;
        let entry = inner.entries.get_mut(slot)?;
        let (cloned, _) = try_clone_nat_with(&entry.value, reserve_limbs)?;
        entry.recent = true;
        Some(cloned)
    }

    fn insert(&mut self, at: Val, value: &Nat) {
        let _ = self.insert_with(
            at,
            value,
            |v, n| v.try_reserve_exact(n).ok(),
            |v, n| v.try_reserve_exact(n).ok(),
            |v, n| v.try_reserve_exact(n).ok(),
            |v, n| v.try_reserve_exact(n).ok(),
        );
    }

    fn place_entry(&mut self, at: Val, value: Nat, limbs_cap: usize) -> Option<usize> {
        let [inner] = self.inner.as_deref_mut()?;
        if inner.free_head == NONE_ENTRY {
            if inner.entries.len() >= MAX_RECENT_ENTRIES
                || inner.entries.len() == inner.entries.capacity()
            {
                return None;
            }
            let created = inner.entries.len();
            u32::try_from(created).ok()?;
            inner.entries.push(RecentNatEntry {
                at,
                value,
                limbs_cap,
                prev: NONE_ENTRY,
                next: NONE_ENTRY,
                recent: false,
            });
            Some(created)
        } else {
            let reused = index(inner.free_head);
            let entry = inner.entries.get_mut(reused)?;
            inner.free_head = entry.next;
            entry.at = at;
            entry.value = value;
            entry.limbs_cap = limbs_cap;
            entry.recent = false;
            entry.prev = NONE_ENTRY;
            entry.next = NONE_ENTRY;
            Some(reused)
        }
    }

    fn insert_with(
        &mut self,
        at: Val,
        value: &Nat,
        mut reserve_inner: impl FnMut(&mut Vec<RecentNatInner>, usize) -> Option<()>,
        mut reserve_buckets: impl FnMut(&mut Vec<u32>, usize) -> Option<()>,
        mut reserve_entries: impl FnMut(&mut Vec<RecentNatEntry>, usize) -> Option<()>,
        reserve_limbs: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
    ) -> bool {
        if at == Val::NONE {
            return false;
        }
        let new_limbs = value.as_limbs().len();
        if new_limbs == 0 || new_limbs > MAX_RECENT_LIMBS {
            return false;
        }
        if let Some([inner]) = self.inner.as_deref_mut()
            && let Some(slot) = inner.find_slot(at)
        {
            if let Some(entry) = inner.entries.get_mut(slot) {
                entry.recent = true;
                return true;
            }
            return false;
        }
        let Some((cloned, new_cap)) = try_clone_nat_with(value, reserve_limbs) else {
            return false;
        };
        if new_cap > MAX_RECENT_LIMBS {
            return false;
        }
        let cloned_limbs = cloned.as_limbs().len();
        if self.inner.is_none() {
            let Some(created) = RecentNatInner::try_new_with(
                &mut reserve_inner,
                &mut reserve_buckets,
                &mut reserve_entries,
            ) else {
                return false;
            };
            self.inner = Some(created);
        }
        let Some([inner]) = self.inner.as_deref_mut() else {
            return false;
        };
        let will_evict = self.len >= MAX_RECENT_ENTRIES
            || self.limbs.saturating_add(cloned_limbs) > MAX_RECENT_LIMBS
            || inner.limbs_cap_total.saturating_add(new_cap) > MAX_RECENT_LIMBS;
        if !will_evict
            && inner.free_head == NONE_ENTRY
            && inner.entries.len() == inner.entries.capacity()
        {
            let remaining = MAX_RECENT_ENTRIES.saturating_sub(inner.entries.len());
            if remaining == 0 {
                return false;
            }
            let grow = inner
                .entries
                .len()
                .max(INITIAL_RECENT_ENTRIES)
                .min(remaining);
            if reserve_entries(&mut inner.entries, grow).is_none()
                || inner.entries.capacity() <= inner.entries.len()
            {
                return false;
            }
        }
        while self.len >= MAX_RECENT_ENTRIES
            || self.limbs.saturating_add(cloned_limbs) > MAX_RECENT_LIMBS
            || inner.limbs_cap_total.saturating_add(new_cap) > MAX_RECENT_LIMBS
        {
            if !inner.evict_one(&mut self.len, &mut self.limbs) {
                return false;
            }
        }
        let Some(slot) = self.place_entry(at, cloned, new_cap) else {
            return false;
        };
        let (Ok(slot_u32), Some([inner])) = (u32::try_from(slot), self.inner.as_deref_mut()) else {
            return false;
        };
        inner.link_head(at, slot_u32);
        self.len = self.len.saturating_add(1);
        self.limbs = self.limbs.saturating_add(cloned_limbs);
        inner.limbs_cap_total = inner.limbs_cap_total.saturating_add(new_cap);
        true
    }
}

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
    Inferred,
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
    fn slot(self, at: Val) -> Option<usize> {
        match self {
            Self::Type | Self::Inferred => Paged::partition(index(at.0), self == Self::Inferred),
            _ => Some(index(at.0)),
        }
    }

    const fn meta(self) -> (usize, u32) {
        match self {
            Self::Type | Self::Inferred => (0, 0),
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
    ranked: Memo,
    pub(super) rooted: Memo,
    pub(super) recall: Recall,
    pub(super) sights: Sights,
    pub(super) infer_pi: InferPiCache,
    spare: (Memo, Memo, Memo),
    pub(super) stuck: Memo,
    recent: RecentNatCache,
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
            ranked: on.memo(5),
            rooted: on.memo(7),
            recall: Recall::new(),
            sights: Sights::new(),
            infer_pi: InferPiCache::new(),
            spare: (on.memo(4), on.memo(0), on.memo(0)),
            stuck: on.memo(2),
            recent: RecentNatCache::new(),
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
        let other = [
            &self.levels,
            &self.lists,
            &self.ranked,
            &self.rooted,
            &self.stuck,
        ];
        let (a, b, c) = &self.spare;
        active.into_iter().chain(other).chain([a, b, c])
    }

    fn tables_size(&self) -> usize {
        self.memos()
            .map(Memo::size)
            .chain(self.far.iter().flatten().map(Far::size))
            .chain([
                self.recent.size(),
                self.recall.tables_size(),
                self.sights.size(),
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
            .and_then(|l| l.get(side.slot(at)?))
            .unwrap_or(0))
    }

    #[inline]
    pub(super) fn inferred(&self, at: Val) -> Val {
        self.get(Side::Type, at)
            .some()
            .unwrap_or_else(|| self.get(Side::Inferred, at))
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
        if let Some(list) = self.sides.get_mut(side.meta().0)
            && let Some(slot) = side.slot(at)
        {
            list.set_growing(slot, value.0);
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
        self.ranked.clear();
        self.rooted.clear();
        let (a, b, c) = &mut self.spare;
        [a, b, c].into_iter().for_each(Memo::clear);
        self.far.iter_mut().flatten().for_each(Far::clear);
        self.recall.clear();
        self.sights.clear();
        self.infer_pi.clear();
        self.telescopes.clear();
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

    fn forget_numbers(&mut self) {
        self.stuck.empty();
        self.recent.clear();
    }

    #[cfg(test)]
    pub(super) fn recent(&mut self, at: Val) -> Option<&Nat> {
        self.recent.get(at)
    }

    pub(super) fn recent_owned(&mut self, at: Val) -> Option<Nat> {
        self.recent.get_owned(at)
    }

    #[cfg(test)]
    pub(super) fn recent_owned_with(
        &mut self,
        at: Val,
        reserve_limbs: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
    ) -> Option<Nat> {
        self.recent.get_owned_with(at, reserve_limbs)
    }

    pub(super) fn remember(&mut self, at: Val, value: &Nat) {
        if !self.enabled(Side::Full.meta().1) {
            return;
        }
        self.recent.insert(at, value);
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
    pub(super) fresh_level: Reach,
    flags: u8,
    pub(super) list_buffer: Vec<LevelId>,
    pub(super) quote_map: QuoteMap,
    pub(super) import_cache: QuoteMap,
    pub(super) proj_pool: Vec<Vec<ProjFrame>>,
}

impl<'a> Core<'a> {
    pub(super) fn new(
        tables: &'a Tables,
        library: &'a Library,
        limits: Limits,
        on: Switches,
        v320: bool,
        spare: Option<Box<[Spare; 1]>>,
    ) -> Self {
        let spare = spare.map_or_else(
            || Spare::new(on),
            |spare| {
                let [spare] = *spare;
                if spare.caches.switches == on {
                    spare
                } else {
                    Spare::new(on)
                }
            },
        );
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
            heap: Heap::over(terms, nodes, [5, 8, 11].map(|bit| on.has(bit)), spare.heap),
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
            fresh_level: Reach::EMPTY,
            flags: if on.has(9) { FLAG_PERSIST } else { 0 },
            list_buffer: spare.list_buffer,
            quote_map: spare.quote_map,
            import_cache: spare.import_cache,
            proj_pool: Vec::new(),
        };
        core.own.clear();
        core.forget_values();
        core.caches.recall.widen(false);
        core.fixed.fit(terms.base_len());
        core
    }

    pub(super) fn afresh(&self) -> Self {
        let on = self.caches.switches;
        let dropped = REMOVABLE.into_iter().find(|&bit| on.has(bit));
        self.switched(Switches(
            on.0 & !dropped.map_or(0, |bit| 1_u32.wrapping_shl(bit)),
        ))
    }

    pub(super) const fn switches(&self) -> Switches {
        self.caches.switches
    }

    pub(super) fn switched(&self, on: Switches) -> Self {
        Self::new(self.tables, self.library, self.limits, on, self.v320, None)
    }

    pub(super) fn retire(self) -> Option<Box<[Spare; 1]>> {
        let (a, b) = (self.heap.tables_size(), self.caches.tables_size());
        let (c, d) = (self.quote_map.size(), self.import_cache.size());
        let size = a.saturating_add(b).saturating_add(c).saturating_add(d);
        if self.caches.pending.is_some() || size > MOST_SPARED {
            return None;
        }
        try_box(Spare {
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
        })
    }

    pub(super) fn renew(&mut self, terms: Range<usize>, kept: Kept) {
        if self.wear != Wear::Fresh {
            self.reset();
            self.visible = 0;
            self.levels.clone_from(&self.tables.levels);
            self.heap.terms.forget();
            self.wear = Wear::Fresh;
        }
        if self.caches.enabled(12) {
            self.flags |= FLAG_WIDE;
        }
        if self.caches.enabled(13) {
            self.flags |= FLAG_VAST;
            self.caches.recall.widen(true);
        }
        if self.caches.enabled(10) {
            let exact = self.caches.enabled(13);
            self.heap.terms.note_copies(terms, kept, exact);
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

    #[inline]
    pub(super) const fn hurried(&self) -> bool {
        self.flags & FLAG_VAST != 0 && self.caches.pending.is_none()
    }

    #[inline]
    pub(super) const fn erase(&self) -> bool {
        self.flags & FLAG_ERASE != 0
    }

    #[inline]
    pub(super) const fn set_erase(&mut self, on: bool) {
        if on {
            self.flags |= FLAG_ERASE;
        } else {
            self.flags &= !FLAG_ERASE;
        }
    }

    #[inline]
    pub(super) fn pmask(&self, name: NameId) -> u64 {
        if !self.erase()
            || self.own.constants.is_empty() && !self.library.may_mask(name)
            || self.caches.pending.is_some()
        {
            return 0;
        }
        self.constant(name).map_or(0, |c| c.pmask)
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
        self.caches.telescopes.settle();
        let epoch = if self.flags & FLAG_VAST != 0 {
            VAST_EPOCH
        } else if self.flags & FLAG_WIDE != 0 {
            WIDE_EPOCH
        } else {
            EPOCH
        };
        let kept = (self.flags & FLAG_PERSIST != 0) && self.heap.size() <= epoch;
        if used && !kept {
            self.reset();
        }
    }

    #[inline]
    pub(super) const fn tick(&mut self) -> Res<()> {
        if self.steps < self.ceiling {
            self.steps = self.steps.wrapping_add(1);
            Ok(())
        } else {
            self.last_tick()
        }
    }

    #[cold]
    #[inline(never)]
    const fn last_tick(&mut self) -> Res<()> {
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

    const fn ranks(&self, a: LevelId, b: LevelId) -> bool {
        self.hurried() && (a.0 | b.0) & EQUAL_LEVELS == 0
    }

    pub(super) fn levels_equal(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        if !self.ranks(a, b) {
            let equal = self.levels.is_equiv(a, b);
            return self.level_res(equal);
        }
        let key = pair(a.0.min(b.0) | EQUAL_LEVELS, a.0.max(b.0));
        if let Some(known) = self.caches.ranked.find(key) {
            #[cfg(feature = "verify-caches")]
            self.audit(
                audit::Site::Ranked,
                &audit::Claim::LevelEq(a, b, known != 0),
            );
            return Ok(known != 0);
        }
        let equal = self.levels.is_equiv(a, b);
        let equal = self.level_res(equal)?;
        self.caches.ranked.keep(key, u32::from(equal));
        Ok(equal)
    }

    pub(super) fn level_imax(&mut self, domain: LevelId, level: LevelId) -> Res<LevelId> {
        if !self.ranks(domain, level) {
            return self
                .levels
                .mk_imax(domain, level)
                .ok_or_else(|| Fail::Nodes.into());
        }
        let key = pair(domain.0, level.0);
        if let Some(known) = self.caches.ranked.find(key) {
            #[cfg(feature = "verify-caches")]
            self.audit(
                audit::Site::Ranked,
                &audit::Claim::LevelImax(domain, level, LevelId(known)),
            );
            return Ok(LevelId(known));
        }
        let made = self.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        if !self.levels.exhausted() {
            self.caches.ranked.keep(key, made.0);
        }
        Ok(made)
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
mod epoch_test;
#[cfg(test)]
mod recent_nat_test;
#[cfg(test)]
mod retire_test;
