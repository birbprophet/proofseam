mod memo;

use alloc::vec;
use alloc::vec::Vec;

pub use self::memo::Memo;
#[cfg(test)]
use self::memo::MemoSlot;

const EMPTY: u64 = 0;
const START: usize = 1 << 6;
const LARGE: usize = 1 << 22;
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
const SECOND: u64 = 0xd6e8_feb8_6659_fd93;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Val(pub(super) u32);

impl Val {
    pub const NONE: Self = Self(0);

    #[must_use]
    pub const fn some(self) -> Option<Self> {
        if self.0 == 0 { None } else { Some(self) }
    }
}

#[must_use]
pub fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

#[must_use]
#[inline]
pub fn stacked<'t, T>(below: &'t [T], own: &'t [T], at: usize) -> Option<&'t T> {
    below
        .get(at)
        .or_else(|| own.get(at.wrapping_sub(below.len())))
}

#[must_use]
#[inline]
pub fn same_words<T: PartialEq>(left: &[T], right: &[T]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a == b)
}

#[must_use]
#[inline]
pub fn pair(high: u32, low: u32) -> u64 {
    u64::from(high).wrapping_shl(32) | u64::from(low)
}

#[must_use]
#[inline]
pub fn split(key: u64) -> (u32, u32) {
    let low = u32::try_from(key & u64::from(u32::MAX)).unwrap_or(0);
    let high = u32::try_from(key.wrapping_shr(32)).unwrap_or(0);
    (high, low)
}

#[must_use]
#[inline]
pub fn hash1(key: u64) -> u32 {
    let mixed = (key ^ key.wrapping_shr(32)).wrapping_mul(MULTIPLIER);
    split(mixed ^ mixed.wrapping_shr(29)).0
}

#[must_use]
#[inline]
pub fn ranks(all: u32, left: u32, right: u32) -> u64 {
    if (left == 0 || left == all) && (right == 0 || right == all) {
        let whole = u32::MAX.wrapping_shr(all.count_zeros());
        return pair(
            if left == 0 { 0 } else { whole },
            if right == 0 { 0 } else { whole },
        );
    }
    let start = all.trailing_zeros();
    let run = all.wrapping_shr(start);
    if run & run.wrapping_add(1) == 0 {
        return pair(left.wrapping_shr(start), right.wrapping_shr(start));
    }
    squeeze(
        run,
        pair(left.wrapping_shr(start), right.wrapping_shr(start)),
    )
}

#[inline(never)]
fn squeeze(mut run: u32, mut both: u64) -> u64 {
    loop {
        let gap = run.trailing_ones();
        let above = run.wrapping_shr(gap);
        if above == 0 {
            return both;
        }
        let width = above.trailing_zeros();
        let low = 1_u32.wrapping_shl(gap).wrapping_sub(1);
        run = run & low | above.wrapping_shr(width).wrapping_shl(gap);
        let kept = both & pair(low, low);
        both = kept | (both ^ kept).wrapping_shr(width);
    }
}

#[must_use]
#[inline]
pub fn hash2(first: u64, second: u64) -> u32 {
    let mixed = first.wrapping_mul(MULTIPLIER).rotate_left(23) ^ second;
    split(mixed.wrapping_mul(SECOND)).0
}

#[must_use]
#[inline]
pub fn hash_pair(a: u32, b: u32) -> u32 {
    split(
        u64::from(a)
            .wrapping_mul(MULTIPLIER)
            .wrapping_add(u64::from(b))
            .wrapping_mul(SECOND),
    )
    .0
}

#[must_use]
#[inline]
pub fn hash_tagged_pair(kind: u32, a: u32, b: u32) -> u32 {
    hash_pair(a ^ kind.wrapping_mul(HASH_MULT_32), b)
}

#[must_use]
#[inline]
pub fn hash_triple(a: u32, b: u32, c: u32) -> u32 {
    let first = u64::from(a)
        .wrapping_mul(MULTIPLIER)
        .wrapping_add(u64::from(b));
    let second = u64::from(c).wrapping_mul(SECOND).rotate_left(23) ^ first;
    split(second.wrapping_mul(MULTIPLIER)).0
}

const fn map_room(size: usize, large: usize) -> usize {
    if size > large {
        size.saturating_sub(size.wrapping_shr(2))
    } else {
        size.wrapping_shr(1)
    }
}

const PAIR_LARGE: usize = 1 << 21;
const TAG_STEP: u32 = 1 << 4;
const COMPACT_LARGE: usize = 1 << 22;
const COMPACT_WINDOW: usize = 1 << 18;
const MEMO_WINDOW: usize = 1 << 15;

fn replace_retaining_capacity<T: Copy>(slots: &mut Vec<T>, size: usize, empty: T) -> Vec<T> {
    let mut next = Vec::with_capacity(slots.capacity().max(size));
    next.resize(size, empty);
    core::mem::replace(slots, next)
}

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct TagId {
    tag: u32,
    id: u32,
}

impl TagId {
    const EMPTY: Self = Self { tag: 0, id: 0 };
}

const _: () = assert!(core::mem::size_of::<TagId>() == 8);

#[derive(Clone, Debug)]
pub struct CompactInterner {
    entries: Vec<TagId>,
    gens: Vec<u8>,
    len: usize,
    #[cfg(test)]
    pub(super) epoch: u8,
    #[cfg(not(test))]
    epoch: u8,
}

impl Default for CompactInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl CompactInterner {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            gens: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.entries.capacity()
    }

    #[inline]
    pub fn seek(&self, hash: u32, same: impl Fn(u32) -> bool) -> Result<u32, usize> {
        let gens = self.gens.as_slice();
        let epoch = self.epoch;
        let mask = gens.len().wrapping_sub(1);
        let mut at = index(hash) & mask;
        loop {
            let Some(&g) = gens.get(at) else {
                return Err(at);
            };
            if g != epoch {
                return Err(at);
            }
            if let Some(&entry) = self.entries.get(at)
                && entry.tag == hash
                && same(entry.id)
            {
                return Ok(entry.id);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub fn put(&mut self, at: usize, hash: u32, id: u32) {
        self.len = self.len.saturating_add(1);
        if self.len <= map_room(self.entries.len(), COMPACT_LARGE) {
            if let (Some(entry_slot), Some(gen_slot)) =
                (self.entries.get_mut(at), self.gens.get_mut(at))
            {
                *entry_slot = TagId { tag: hash, id };
                *gen_slot = self.epoch;
            }
        } else {
            self.grow(hash, id);
        }
    }

    #[cold]
    fn grow(&mut self, hash: u32, id: u32) {
        let size = self.entries.len().wrapping_mul(2).max(START);
        let old_entries = replace_retaining_capacity(&mut self.entries, size, TagId::EMPTY);
        let old_gens = core::mem::replace(&mut self.gens, vec![0; size]);
        let epoch = self.epoch;
        for (old_entry, old_g) in old_entries.into_iter().zip(old_gens) {
            if old_g == epoch {
                self.place(old_entry);
            }
        }
        self.place(TagId { tag: hash, id });
    }

    #[inline]
    fn place(&mut self, value: TagId) {
        let epoch = self.epoch;
        let mask = self.gens.len().wrapping_sub(1);
        let mut at = index(value.tag) & mask;
        while let Some(&g) = self.gens.get(at) {
            if g != epoch {
                if let (Some(entry_slot), Some(gen_slot)) =
                    (self.entries.get_mut(at), self.gens.get_mut(at))
                {
                    *entry_slot = value;
                    *gen_slot = epoch;
                }
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub fn clear<const MOST_KEPT: usize>(&mut self) {
        if self.size() > MOST_KEPT {
            self.entries = Vec::new();
            self.gens = Vec::new();
            self.len = 0;
            self.epoch = 1;
            return;
        }
        if self.len == 0 {
            return;
        }
        if self.len <= COMPACT_WINDOW >> 2 {
            self.entries.truncate(COMPACT_WINDOW);
            self.gens.truncate(COMPACT_WINDOW);
        }
        self.len = 0;
        if let Some(next) = self.epoch.checked_add(1) {
            self.epoch = next;
        } else {
            self.gens.fill(0);
            self.epoch = 1;
        }
    }
}

#[derive(Clone, Debug)]
pub struct PairL1<const CAP: usize> {
    slots: Vec<PairSlot>,
    dirty: bool,
    #[cfg(test)]
    pub(super) stamp: u32,
    #[cfg(not(test))]
    stamp: u32,
}

impl<const CAP: usize> Default for PairL1<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> PairL1<CAP> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            dirty: false,
            stamp: 1,
        }
    }

    #[inline]
    pub fn get(&self, hash: u32, a: u32, b: u32) -> Option<u32> {
        let slots = self.slots.as_slice();
        let slot = slots.get(index(hash) & CAP.wrapping_sub(1))?;
        if slot.stamp == self.stamp && slot.a == a && slot.b == b {
            Some(slot.id)
        } else {
            None
        }
    }

    #[inline]
    pub fn set(&mut self, hash: u32, a: u32, b: u32, id: u32) {
        if self.slots.is_empty() {
            self.allocate();
        }
        if let Some(slot) = self.slots.get_mut(index(hash) & CAP.wrapping_sub(1)) {
            *slot = PairSlot {
                a,
                b,
                id,
                stamp: self.stamp,
            };
            self.dirty = true;
        }
    }

    #[cold]
    fn allocate(&mut self) {
        if let Some(slots) = try_vec(CAP, PairSlot::EMPTY) {
            self.slots = slots;
        }
    }

    pub fn clear(&mut self) {
        if !self.dirty {
            return;
        }
        self.dirty = false;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(PairSlot::EMPTY);
            self.stamp = 1;
        }
    }
}

#[derive(Clone, Debug)]
pub struct TaggedPairL1<const CAP: usize> {
    slots: Vec<TaggedPairSlot>,
    dirty: bool,
    #[cfg(test)]
    pub(super) tag_base: u32,
    #[cfg(not(test))]
    tag_base: u32,
}

impl<const CAP: usize> Default for TaggedPairL1<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> TaggedPairL1<CAP> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            dirty: false,
            tag_base: TAG_STEP,
        }
    }

    #[inline]
    pub fn get(&self, hash: u32, kind: u32, a: u32, b: u32) -> Option<u32> {
        let slots = self.slots.as_slice();
        let wanted = self.tag_base | kind;
        let slot = slots.get(index(hash) & CAP.wrapping_sub(1))?;
        if slot.tag == wanted && slot.a == a && slot.b == b {
            Some(slot.id)
        } else {
            None
        }
    }

    #[inline]
    pub fn set(&mut self, hash: u32, kind: u32, a: u32, b: u32, id: u32) {
        if self.slots.is_empty() {
            self.allocate();
        }
        let tag = self.tag_base | kind;
        if let Some(slot) = self.slots.get_mut(index(hash) & CAP.wrapping_sub(1)) {
            *slot = TaggedPairSlot { a, b, id, tag };
            self.dirty = true;
        }
    }

    #[cold]
    fn allocate(&mut self) {
        if let Some(slots) = try_vec(CAP, TaggedPairSlot::EMPTY) {
            self.slots = slots;
        }
    }

    pub fn clear(&mut self) {
        if !self.dirty {
            return;
        }
        self.dirty = false;
        if let Some(next) = self.tag_base.checked_add(TAG_STEP) {
            self.tag_base = next;
        } else {
            self.slots.fill(TaggedPairSlot::EMPTY);
            self.tag_base = TAG_STEP;
        }
    }
}

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct PairSlot {
    a: u32,
    b: u32,
    id: u32,
    stamp: u32,
}

impl PairSlot {
    const EMPTY: Self = Self {
        a: 0,
        b: 0,
        id: 0,
        stamp: 0,
    };
}

const _: () = assert!(core::mem::size_of::<PairSlot>() == 16);

#[derive(Clone, Debug)]
pub struct PairMap<const MOST_KEPT: usize> {
    slots: Vec<PairSlot>,
    len: usize,
    #[cfg(test)]
    pub(super) stamp: u32,
    #[cfg(not(test))]
    stamp: u32,
}

impl<const MOST_KEPT: usize> Default for PairMap<MOST_KEPT> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const MOST_KEPT: usize> PairMap<MOST_KEPT> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            stamp: 1,
        }
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub fn seek(&self, a: u32, b: u32) -> Result<u32, usize> {
        let slots = self.slots.as_slice();
        let mask = slots.len().wrapping_sub(1);
        let mut at = index(hash_pair(a, b)) & mask;
        loop {
            let Some(&slot) = slots.get(at) else {
                return Err(at);
            };
            if slot.stamp != self.stamp {
                return Err(at);
            }
            if slot.a == a && slot.b == b {
                return Ok(slot.id);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub fn try_put(&mut self, at: usize, a: u32, b: u32, id: u32) -> bool {
        self.try_put_inner(at, a, b, id, |size| try_vec(size, PairSlot::EMPTY))
    }

    #[inline]
    pub fn try_reserve_for(&mut self, extra: usize) -> Option<bool> {
        self.try_reserve_for_inner(extra, |size| try_vec(size, PairSlot::EMPTY))
    }

    #[cfg(test)]
    pub(super) fn try_put_with(
        &mut self,
        at: usize,
        a: u32,
        b: u32,
        id: u32,
        try_alloc: impl FnOnce(usize) -> bool,
    ) -> bool {
        self.try_put_inner(at, a, b, id, |size| {
            if try_alloc(size) {
                try_vec(size, PairSlot::EMPTY)
            } else {
                None
            }
        })
    }

    #[cfg(test)]
    pub(super) fn try_reserve_for_with(
        &mut self,
        extra: usize,
        try_alloc: impl FnOnce(usize) -> bool,
    ) -> Option<bool> {
        self.try_reserve_for_inner(extra, |size| {
            if try_alloc(size) {
                try_vec(size, PairSlot::EMPTY)
            } else {
                None
            }
        })
    }

    #[cfg(test)]
    pub(super) const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn try_put_inner(
        &mut self,
        at: usize,
        a: u32,
        b: u32,
        id: u32,
        alloc: impl FnOnce(usize) -> Option<Vec<PairSlot>>,
    ) -> bool {
        let Some(next_len) = self.len.checked_add(1) else {
            return false;
        };
        if next_len <= map_room(self.slots.len(), PAIR_LARGE) {
            if let Some(slot) = self.slots.get_mut(at) {
                *slot = PairSlot {
                    a,
                    b,
                    id,
                    stamp: self.stamp,
                };
                self.len = next_len;
                return true;
            }
            return false;
        }
        self.try_grow_with(a, b, id, alloc)
    }

    #[cold]
    fn try_reserve_for_inner(
        &mut self,
        extra: usize,
        alloc: impl FnOnce(usize) -> Option<Vec<PairSlot>>,
    ) -> Option<bool> {
        let need = self.len.checked_add(extra)?;
        if need <= map_room(self.slots.len(), PAIR_LARGE) {
            return Some(false);
        }
        let mut size = self.slots.len().max(START);
        while need > map_room(size, PAIR_LARGE) {
            size = size.checked_mul(2)?;
        }
        self.rehash_into(size, alloc).then_some(true)
    }

    #[cold]
    fn rehash_into(
        &mut self,
        size: usize,
        alloc: impl FnOnce(usize) -> Option<Vec<PairSlot>>,
    ) -> bool {
        if !size.is_power_of_two() || size <= self.slots.len() {
            return false;
        }
        let Some(fresh) = alloc(size) else {
            return false;
        };
        if fresh.len() != size {
            return false;
        }
        let old = core::mem::replace(&mut self.slots, fresh);
        let mut count = 0_usize;
        for slot in old {
            if slot.stamp == self.stamp {
                self.place(slot);
                count = count.saturating_add(1);
            }
        }
        self.len = count;
        true
    }

    #[cold]
    fn try_grow_with(
        &mut self,
        a: u32,
        b: u32,
        id: u32,
        alloc: impl FnOnce(usize) -> Option<Vec<PairSlot>>,
    ) -> bool {
        let size = if self.slots.is_empty() {
            START
        } else {
            let Some(next) = self.slots.len().checked_mul(2) else {
                return false;
            };
            next
        };
        if !self.rehash_into(size, alloc) {
            return false;
        }
        self.place(PairSlot {
            a,
            b,
            id,
            stamp: self.stamp,
        });
        self.len = self.len.saturating_add(1);
        true
    }

    #[inline]
    fn place(&mut self, value: PairSlot) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash_pair(value.a, value.b)) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if slot.stamp != self.stamp {
                *slot = value;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub fn clear(&mut self) {
        if self.slots.len() > MOST_KEPT {
            self.slots = Vec::new();
            self.len = 0;
            self.stamp = 1;
            return;
        }
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(PairSlot::EMPTY);
            self.stamp = 1;
        }
    }
}

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct TaggedPairSlot {
    a: u32,
    b: u32,
    id: u32,
    tag: u32,
}

impl TaggedPairSlot {
    const EMPTY: Self = Self {
        a: 0,
        b: 0,
        id: 0,
        tag: 0,
    };
}

const _: () = assert!(core::mem::size_of::<TaggedPairSlot>() == 16);

const MOST_KEPT: usize = 1 << 22;
const FAR_START: usize = 1 << 10;
const FAR_WINDOW: usize = 1 << 12;
const FAR_MOST_KEPT: usize = 1 << 18;
const SLOTS_MOST_KEPT: usize = 1 << 16;
const ENTRIES_MOST_KEPT: usize = 1 << 15;
const ENTRIES_CLEAR_KEPT: usize = 1 << 10;
const OUTLINE_INDEX_MASK: u32 = (1 << 24) - 1;
const OUTLINE_MAX_ENTRIES: usize = (1 << 24) - 1;
const OUTLINE_MAX_PROBE: usize = 32;
const ROOMY: usize = 1 << 16;
const NEARBY: u32 = 3;
const FAR_STRIDE: usize = (1 << NEARBY) + 1;
const HASH_MULT_32: u32 = 0x9e37_79b1;
const PAGE_BITS: u32 = 8;
const PAGE: usize = 1 << PAGE_BITS;

#[derive(Clone, Copy, Debug)]
#[repr(C, packed(4))]
struct OutlineEntry {
    head: u64,
    tail: u64,
    id: u32,
}

const _: () = assert!(core::mem::size_of::<OutlineEntry>() == 20);

pub(super) fn try_vec_with<T: Copy>(
    len: usize,
    value: T,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) -> Option<Vec<T>> {
    let mut out = Vec::new();
    if !reserve(&mut out, len) || out.capacity() < len {
        return None;
    }
    out.resize(len, value);
    Some(out)
}

pub(super) fn try_vec<T: Copy>(len: usize, value: T) -> Option<Vec<T>> {
    try_vec_with(len, value, |buf, n| buf.try_reserve_exact(n).is_ok())
}

pub(super) fn try_box<T>(value: T) -> Option<alloc::boxed::Box<[T; 1]>> {
    let mut out = Vec::new();
    out.try_reserve_exact(1).ok()?;
    if out.capacity() != 1 {
        return None;
    }
    out.push(value);
    out.into_boxed_slice().try_into().ok()
}

pub(super) fn try_shrink_to_with<T>(
    buf: &mut Vec<T>,
    min_capacity: usize,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) {
    let target = buf.len().max(min_capacity);
    if buf.capacity() <= target {
        return;
    }
    if target == 0 {
        drop(core::mem::take(buf));
        return;
    }
    let mut fresh = Vec::new();
    if reserve(&mut fresh, target) && fresh.capacity() == target {
        fresh.append(buf);
        *buf = fresh;
    }
}

#[cold]
#[inline(never)]
pub(super) fn try_shrink_to<T>(buf: &mut Vec<T>, min_capacity: usize) {
    try_shrink_to_with(buf, min_capacity, |fresh, len| {
        fresh.try_reserve_exact(len).is_ok()
    });
}

#[cfg(test)]
pub(super) fn try_shrink_to_fit_with<T>(
    buf: &mut Vec<T>,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) {
    try_shrink_to_with(buf, 0, reserve);
}

#[cold]
#[inline(never)]
pub(super) fn try_shrink_to_fit<T>(buf: &mut Vec<T>) {
    try_shrink_to(buf, 0);
}

#[cold]
#[inline(never)]
fn reserve_entries(entries: &mut Vec<OutlineEntry>) -> bool {
    let grow = entries.len().max(1);
    entries.try_reserve_exact(grow).is_ok()
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Kept {
    #[default]
    Every,
    Latest,
}

#[derive(Clone, Debug, Default)]
pub struct OutlineTable {
    slots: Vec<u32>,
    entries: Vec<OutlineEntry>,
    mask: usize,
    room: u32,
    kept: Kept,
    grow_failed: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<OutlineTable>() == 64);

impl OutlineTable {
    pub fn clear(&mut self) {
        (self.grow_failed, self.room) = (false, 0);
        self.entries.clear();
        if self.entries.capacity() > ENTRIES_CLEAR_KEPT {
            self.entries = Vec::new();
        }
        if self.slots.len() > SLOTS_MOST_KEPT {
            self.slots = Vec::new();
            self.mask = 0;
            return;
        }
        self.slots.fill(0);
    }

    pub fn reset(&mut self, len: usize, kept: Kept) {
        (self.grow_failed, self.room) = (false, 0);
        let spare = if kept == Kept::Every && len > ROOMY {
            0
        } else {
            len
        };
        let size = len.saturating_add(spare).next_power_of_two();
        self.entries.clear();
        if self.entries.capacity() > ENTRIES_MOST_KEPT {
            self.entries = Vec::new();
        }
        if self.slots.len() > SLOTS_MOST_KEPT
            && (size <= SLOTS_MOST_KEPT || self.slots.len() >= size.saturating_mul(4))
        {
            self.slots = Vec::new();
            self.mask = 0;
        }
        self.kept = kept;
        if !self.try_resize(size) {
            self.slots = Vec::new();
            self.mask = 0;
        }
    }

    fn try_resize(&mut self, size: usize) -> bool {
        if self.slots.len() < size {
            let Some(slots) = try_vec(size, 0_u32) else {
                return false;
            };
            self.slots = slots;
        } else if let Some(slots) = self.slots.get_mut(..size) {
            slots.fill(0);
        }
        self.mask = size.wrapping_sub(1);
        true
    }

    #[inline]
    pub fn probe(&mut self, id: u32, head: u64, tail: u64) -> Option<u32> {
        match self.kept {
            Kept::Every => self.probe_kept::<true>(id, head, tail),
            Kept::Latest => self.probe_kept::<false>(id, head, tail),
        }
    }

    #[inline]
    pub fn probe_kept<const EVERY: bool>(&mut self, id: u32, head: u64, tail: u64) -> Option<u32> {
        self.probe_with::<EVERY>(id, head, tail, Self::grow)
    }

    #[inline]
    fn probe_with<const EVERY: bool>(
        &mut self,
        id: u32,
        head: u64,
        tail: u64,
        grow: impl FnOnce(&mut Self),
    ) -> Option<u32> {
        let hash = hash2(head, tail);
        let tag = hash & !OUTLINE_INDEX_MASK;
        let mut place = index(hash) & self.mask;
        for _ in 0..OUTLINE_MAX_PROBE {
            let slot = self.slots.get_mut(place)?;
            let at = *slot & OUTLINE_INDEX_MASK;
            if at == 0 {
                let (next, entry) = (self.entries.len(), OutlineEntry { head, tail, id });
                if next < index(self.room)
                    && next < self.entries.capacity()
                    && let Ok(encoded) = u32::try_from(next.wrapping_add(1))
                {
                    *slot = tag | encoded;
                    self.entries.push(entry);
                } else {
                    self.insert::<EVERY>(place, tag, entry, grow);
                }
                return None;
            }
            if *slot ^ tag == at
                && let Some(entry) = self.entries.get(index(at).wrapping_sub(1))
                && entry.head == head
                && entry.tail == tail
                && entry.id != 0
            {
                return Some(entry.id).filter(|&known| known != id);
            }
            if !EVERY {
                *slot = tag | at;
                *self.entries.get_mut(index(at).wrapping_sub(1))? = OutlineEntry { head, tail, id };
                return None;
            }
            place = place.wrapping_add(1) & self.mask;
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn insert<const EVERY: bool>(
        &mut self,
        place: usize,
        tag: u32,
        entry: OutlineEntry,
        grow: impl FnOnce(&mut Self),
    ) {
        let next = self.entries.len();
        if self.grow_failed
            || next >= OUTLINE_MAX_ENTRIES
            || next == self.entries.capacity() && !reserve_entries(&mut self.entries)
        {
            return;
        }
        let Ok(encoded) = u32::try_from(next.wrapping_add(1)) else {
            return;
        };
        if let Some(slot) = self.slots.get_mut(place) {
            *slot = tag | encoded;
        }
        self.entries.push(entry);
        if EVERY && self.entries.len() > map_room(self.mask.wrapping_add(1), START) {
            grow(self);
        }
        self.room = self.vacancy::<EVERY>();
    }

    fn vacancy<const EVERY: bool>(&self) -> u32 {
        if self.grow_failed {
            return 0;
        }
        let most = self.entries.capacity().min(OUTLINE_MAX_ENTRIES);
        let most = if EVERY {
            most.min(map_room(self.mask.wrapping_add(1), START))
        } else {
            most
        };
        u32::try_from(most).unwrap_or(0)
    }

    #[cold]
    fn grow(&mut self) {
        self.grow_with(|size| try_vec(size, 0_u32));
    }

    fn grow_with(&mut self, alloc_slots: impl FnOnce(usize) -> Option<Vec<u32>>) {
        if self.grow_failed {
            return;
        }
        let Some(size) = self
            .mask
            .checked_add(1)
            .and_then(|size| size.checked_mul(2))
        else {
            self.grow_failed = true;
            return;
        };
        let Some(slots) = alloc_slots(size) else {
            self.grow_failed = true;
            return;
        };
        self.slots = slots;
        self.mask = size.wrapping_sub(1);
        let window = OUTLINE_MAX_PROBE.min(size);
        for (at, entry) in (1_u32..).zip(&self.entries) {
            if entry.id == 0 {
                continue;
            }
            let hash = hash2(entry.head, entry.tail);
            let mut place = index(hash) & self.mask;
            for _ in 0..window {
                let Some(slot) = self.slots.get_mut(place) else {
                    break;
                };
                if *slot == 0 {
                    *slot = (hash & !OUTLINE_INDEX_MASK) | at;
                    break;
                }
                place = place.wrapping_add(1) & self.mask;
            }
        }
    }

    #[cfg(test)]
    pub(super) fn try_probe_with(
        &mut self,
        id: u32,
        head: u64,
        tail: u64,
        grow: impl FnOnce(&mut Self),
    ) -> Option<u32> {
        match self.kept {
            Kept::Every => self.probe_with::<true>(id, head, tail, grow),
            Kept::Latest => self.probe_with::<false>(id, head, tail, grow),
        }
    }

    #[cfg(test)]
    pub(super) fn try_grow_with(&mut self, alloc_slots: impl FnOnce(usize) -> Option<Vec<u32>>) {
        self.grow_with(alloc_slots);
    }

    #[cfg(test)]
    pub(super) const fn grow_failed(&self) -> bool {
        self.grow_failed
    }

    #[cfg(test)]
    pub(super) const fn capacity(&self) -> usize {
        self.mask.wrapping_add(1)
    }

    #[cfg(test)]
    pub(super) const fn entry_count(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    pub(super) const fn retained_bytes(&self) -> usize {
        self.slots
            .capacity()
            .saturating_mul(core::mem::size_of::<u32>())
            .saturating_add(
                self.entries
                    .capacity()
                    .saturating_mul(core::mem::size_of::<OutlineEntry>()),
            )
    }
}

#[inline]
const fn hash_id(id: u32) -> u32 {
    let mixed = id.wrapping_shr(NEARBY).wrapping_mul(HASH_MULT_32);
    let mixed = mixed ^ mixed.wrapping_shr(16);
    mixed.wrapping_shl(NEARBY) | id & ((1 << NEARBY) - 1)
}

#[derive(Clone, Debug)]
pub struct FarMap {
    slots: Vec<u64>,
    len: usize,
}

impl Default for FarMap {
    fn default() -> Self {
        Self::new()
    }
}

impl FarMap {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    fn seek(&self, term: u32) -> Result<u32, usize> {
        let slots = self.slots.as_slice();
        let mask = slots.len().wrapping_sub(1);
        let mut at = index(hash_id(term)) & mask;
        loop {
            let (stored, first_plus_one) = split(slots.get(at).copied().unwrap_or(0));
            if first_plus_one == 0 {
                return Err(at);
            }
            if stored == term {
                return Ok(first_plus_one.wrapping_sub(1));
            }
            at = at.wrapping_add(FAR_STRIDE) & mask;
        }
    }

    #[must_use]
    #[inline]
    pub fn get(&self, term: u32) -> Option<u32> {
        self.seek(term).ok()
    }

    #[inline]
    pub fn claim(&mut self, term: u32) -> Result<u32, usize> {
        let at = match self.seek(term) {
            Ok(first) => return Ok(first),
            Err(at) => at,
        };
        if self.len >= far_room(self.slots.len()) {
            self.grow();
            return Err(self.hold(term, term));
        }
        self.len = self.len.wrapping_add(1);
        if let Some(slot) = self.slots.get_mut(at) {
            *slot = pair(term, term.wrapping_add(1));
        }
        Err(at)
    }

    #[inline]
    pub fn settle(&mut self, at: usize, term: u32, first: u32) {
        let held = pair(term, term.wrapping_add(1));
        match self.slots.get_mut(at) {
            Some(slot) if *slot == held => *slot = pair(term, first.wrapping_add(1)),
            _ => self.resettle(term, first),
        }
    }

    #[cold]
    fn resettle(&mut self, term: u32, first: u32) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash_id(term)) & mask;
        while let Some(slot) = self.slots.get_mut(at).filter(|slot| **slot != 0) {
            if split(*slot).0 == term {
                *slot = pair(term, first.wrapping_add(1));
                return;
            }
            at = at.wrapping_add(FAR_STRIDE) & mask;
        }
    }

    fn hold(&mut self, term: u32, first: u32) -> usize {
        self.len = self.len.wrapping_add(1);
        let mask = self.slots.len().wrapping_sub(1);
        self.place(pair(term, first.wrapping_add(1)), mask)
    }

    #[cold]
    fn grow(&mut self) {
        let size = self.slots.len().wrapping_mul(2).max(FAR_START);
        let mask = size.wrapping_sub(1);
        let old = core::mem::replace(&mut self.slots, vec![0; size]);
        for raw in old {
            if raw != 0 {
                self.place(raw, mask);
            }
        }
    }

    #[inline]
    fn place(&mut self, raw: u64, mask: usize) -> usize {
        let mut at = index(hash_id(split(raw).0)) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if *slot == 0 {
                *slot = raw;
                break;
            }
            at = at.wrapping_add(FAR_STRIDE) & mask;
        }
        at
    }

    pub fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        if self.slots.len() > FAR_WINDOW && self.len < self.slots.len().wrapping_shr(3) {
            self.slots = try_vec(self.slots.len().wrapping_shr(1), 0).unwrap_or_default();
        } else {
            self.slots.fill(0);
        }
        self.len = 0;
    }

    pub fn empty(&mut self) {
        if self.slots.len() > FAR_MOST_KEPT {
            self.slots = Vec::new();
            self.len = 0;
        }
        self.clear();
    }
}

const fn far_room(size: usize) -> usize {
    size.wrapping_shr(1)
}

pub fn widen(list: &mut Vec<u32>, len: usize) {
    while let Some(missing) = len.checked_sub(list.len()).filter(|&missing| missing != 0) {
        list.extend_from_slice([0; PAGE].get(..missing).unwrap_or(&[0; PAGE]));
    }
}

#[derive(Clone, Debug, Default)]
pub struct Paged {
    places: Vec<u32>,
    pages: Vec<u32>,
    opened: Vec<usize>,
}

impl Paged {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            places: Vec::new(),
            pages: Vec::new(),
            opened: Vec::new(),
        }
    }

    pub fn fit(&mut self, len: usize) {
        self.clear();
        widen(&mut self.pages, PAGE);
        let places = len.wrapping_shr(PAGE_BITS).saturating_add(1);
        self.places.truncate(places);
        widen(&mut self.places, places);
    }

    #[must_use]
    #[inline]
    pub fn get(&self, at: usize) -> Option<u32> {
        let &page = self.places.get(at.wrapping_shr(PAGE_BITS))?;
        self.pages.get(index(page) | at & (PAGE - 1)).copied()
    }

    pub fn set(&mut self, at: usize, value: u32) {
        let place = at.wrapping_shr(PAGE_BITS);
        let Some(page) = self.places.get_mut(place) else {
            return;
        };
        if *page == 0 {
            let Ok(next) = u32::try_from(self.pages.len()) else {
                return;
            };
            *page = next;
            self.opened.push(place);
            self.pages.extend_from_slice(&[0; PAGE]);
        }
        if let Some(slot) = self.pages.get_mut(index(*page) | at & (PAGE - 1)) {
            *slot = value;
        }
    }

    pub fn set_growing(&mut self, at: usize, value: u32) {
        if self.pages.is_empty() {
            widen(&mut self.pages, PAGE);
        }
        let place = at.wrapping_shr(PAGE_BITS);
        if self.places.len() <= place {
            let len = place
                .saturating_add(1)
                .saturating_add(place.wrapping_shr(1))
                .max(16);
            widen(&mut self.places, len);
        }
        self.set(at, value);
    }

    #[cfg(test)]
    #[must_use]
    pub fn held(&self) -> usize {
        self.pages
            .get(PAGE..)
            .unwrap_or_default()
            .iter()
            .filter(|&&at| at != 0)
            .count()
    }

    pub fn clear(&mut self) {
        for place in self.opened.drain(..) {
            if let Some(page) = self.places.get_mut(place) {
                *page = 0;
            }
        }
        self.pages.truncate(PAGE);
    }

    pub fn reset_bounded(&mut self) {
        self.clear();
        let max_pages = PAGE.wrapping_shl(12);
        try_shrink_to(&mut self.pages, max_pages);
        let max_places = 1 << 13;
        if self.places.capacity() > max_places {
            self.places.truncate(max_places);
            try_shrink_to(&mut self.places, max_places);
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct InternSlot {
    tag: u32,
    id: u32,
    stamp: u32,
}

impl InternSlot {
    const EMPTY: Self = Self {
        tag: 0,
        id: 0,
        stamp: 0,
    };
}

#[derive(Clone, Debug)]
pub struct Interner {
    slots: Vec<InternSlot>,
    len: usize,
    stamp: u32,
}

impl Default for Interner {
    fn default() -> Self {
        Self::new()
    }
}

impl Interner {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            stamp: 1,
        }
    }

    #[inline]
    pub fn find(&self, hash: u32, same: impl Fn(u32) -> bool) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        self.seek(hash, same).ok()
    }

    #[inline]
    pub fn seek(&self, hash: u32, same: impl Fn(u32) -> bool) -> Result<u32, usize> {
        if self.len == 0 {
            return Err(index(hash) & self.slots.len().wrapping_sub(1));
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash) & mask;
        loop {
            let Some(&slot) = self.slots.get(at) else {
                return Err(at);
            };
            if slot.stamp != self.stamp {
                return Err(at);
            }
            if slot.tag == hash && same(slot.id) {
                return Ok(slot.id);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[must_use]
    pub fn free(&self, hash: u32) -> usize {
        self.seek(hash, |_| false).err().unwrap_or(usize::MAX)
    }

    #[inline]
    pub fn put(&mut self, at: usize, hash: u32, id: u32) {
        self.len = self.len.saturating_add(1);
        if self.len <= self.room() {
            if let Some(slot) = self.slots.get_mut(at) {
                *slot = InternSlot {
                    tag: hash,
                    id,
                    stamp: self.stamp,
                };
            }
        } else {
            self.grow(hash, id);
        }
    }

    pub fn add(&mut self, hash: u32, id: u32) {
        let at = self.free(hash);
        self.put(at, hash, id);
    }

    #[cold]
    fn grow(&mut self, hash: u32, id: u32) {
        self.rebuild(self.slots.len().wrapping_mul(2).max(START));
        self.place(InternSlot {
            tag: hash,
            id,
            stamp: self.stamp,
        });
        self.len = self.len.saturating_add(1);
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.len()
    }

    const fn room(&self) -> usize {
        let size = self.slots.len();
        if size > LARGE {
            size.saturating_sub(size.wrapping_shr(3))
        } else {
            size.wrapping_shr(1)
        }
    }

    fn rebuild(&mut self, size: usize) {
        let old = core::mem::replace(&mut self.slots, vec![InternSlot::EMPTY; size]);
        self.len = 0;
        for slot in old {
            if slot.stamp == self.stamp {
                self.place(slot);
                self.len = self.len.saturating_add(1);
            }
        }
    }

    #[inline]
    fn place(&mut self, value: InternSlot) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(value.tag) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if slot.stamp != self.stamp {
                *slot = value;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub fn clear(&mut self) {
        if self.slots.len() > MOST_KEPT {
            self.slots = Vec::new();
            self.len = 0;
            self.stamp = 1;
            return;
        }
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(InternSlot::EMPTY);
            self.stamp = 1;
        }
    }
}

#[cfg(test)]
mod empty_probe_test;
#[cfg(test)]
mod memo_words_test;
#[cfg(test)]
mod tests;
