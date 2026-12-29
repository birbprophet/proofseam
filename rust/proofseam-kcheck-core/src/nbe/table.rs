use alloc::vec;
use alloc::vec::Vec;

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
    let start = all.trailing_zeros();
    let run = all.wrapping_shr(start);
    if run & run.wrapping_add(1) == 0 {
        return pair(left.wrapping_shr(start), right.wrapping_shr(start));
    }
    let mut both = pair(left.wrapping_shr(start), right.wrapping_shr(start));
    let mut run = run;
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
        if self.len == 0 || gens.is_empty() {
            return Err(index(hash) & gens.len().wrapping_sub(1));
        }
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
        if !self.dirty || slots.is_empty() {
            return None;
        }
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
        if !self.dirty || slots.is_empty() {
            return None;
        }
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
        if self.len == 0 || slots.is_empty() {
            return Err(index(hash_pair(a, b)) & slots.len().wrapping_sub(1));
        }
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
const NEARBY: u32 = 3;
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
        *buf = Vec::new();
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
    used: Vec<u64>,
    slots: Vec<u32>,
    entries: Vec<OutlineEntry>,
    mask: usize,
    kept: Kept,
    grow_failed: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<OutlineTable>() == 88);

impl OutlineTable {
    pub fn clear(&mut self) {
        self.grow_failed = false;
        self.entries.clear();
        if self.entries.capacity() > ENTRIES_CLEAR_KEPT {
            self.entries = Vec::new();
        }
        if self.slots.len() > SLOTS_MOST_KEPT {
            self.used = Vec::new();
            self.slots = Vec::new();
            self.mask = 0;
            return;
        }
        self.used.fill(0);
    }

    pub fn reset(&mut self, len: usize, kept: Kept) {
        self.grow_failed = false;
        let size = len.saturating_mul(2).next_power_of_two();
        self.entries.clear();
        if self.entries.capacity() > ENTRIES_MOST_KEPT {
            self.entries = Vec::new();
        }
        if self.slots.len() > SLOTS_MOST_KEPT
            && (size <= SLOTS_MOST_KEPT || self.slots.len() >= size.saturating_mul(4))
        {
            self.used = Vec::new();
            self.slots = Vec::new();
            self.mask = 0;
        }
        self.kept = kept;
        if !self.try_resize(size) {
            self.used = Vec::new();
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
        }
        let words = size.div_ceil(64);
        if self.used.len() < words {
            let Some(used) = try_vec(words, 0_u64) else {
                return false;
            };
            self.used = used;
        } else if let Some(used) = self.used.get_mut(..words) {
            used.fill(0);
        }
        self.mask = size.wrapping_sub(1);
        true
    }

    #[inline]
    pub fn probe(&mut self, id: u32, head: u64, tail: u64) -> Option<u32> {
        self.probe_with(id, head, tail, Self::grow)
    }

    #[inline]
    fn probe_with(
        &mut self,
        id: u32,
        head: u64,
        tail: u64,
        grow: impl FnOnce(&mut Self),
    ) -> Option<u32> {
        let size = self.mask.wrapping_add(1);
        let window = OUTLINE_MAX_PROBE.min(size);
        let hash = hash2(head, tail);
        let tag = hash & !OUTLINE_INDEX_MASK;
        let mut place = index(hash) & self.mask;
        for _ in 0..window {
            let word = self.used.get_mut(place.wrapping_shr(6))?;
            let bit = 1_u64.rotate_left(u32::try_from(place & 63).unwrap_or(0));
            let slot = self.slots.get_mut(place)?;
            if *word & bit == 0 {
                if self.grow_failed {
                    return None;
                }
                let next = self.entries.len();
                if next > OUTLINE_MAX_ENTRIES {
                    return None;
                }
                if next == self.entries.capacity() && !reserve_entries(&mut self.entries) {
                    return None;
                }
                let encoded = u32::try_from(next).ok()?;
                *word |= bit;
                *slot = tag | encoded;
                self.entries.push(OutlineEntry { head, tail, id });
                if self.kept == Kept::Every && self.entries.len() > map_room(size, START) {
                    grow(self);
                }
                return None;
            }
            let at = *slot & OUTLINE_INDEX_MASK;
            if *slot ^ tag == at
                && let Some(entry) = self.entries.get(index(at))
                && entry.head == head
                && entry.tail == tail
                && entry.id != 0
            {
                return Some(entry.id).filter(|&known| known != id);
            }
            if self.kept == Kept::Latest {
                *slot = tag | at;
                *self.entries.get_mut(index(at))? = OutlineEntry { head, tail, id };
                return None;
            }
            place = place.wrapping_add(1) & self.mask;
        }
        None
    }

    #[cold]
    fn grow(&mut self) {
        self.grow_with(|words| try_vec(words, 0_u64), |size| try_vec(size, 0_u32));
    }

    fn grow_with(
        &mut self,
        alloc_used: impl FnOnce(usize) -> Option<Vec<u64>>,
        alloc_slots: impl FnOnce(usize) -> Option<Vec<u32>>,
    ) {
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
        let Some(used) = alloc_used(size.div_ceil(64)) else {
            self.grow_failed = true;
            return;
        };
        let Some(slots) = alloc_slots(size) else {
            self.grow_failed = true;
            return;
        };
        self.slots = slots;
        self.used = used;
        self.mask = size.wrapping_sub(1);
        let window = OUTLINE_MAX_PROBE.min(size);
        for (at, entry) in (0_u32..).zip(&self.entries) {
            if entry.id == 0 {
                continue;
            }
            let hash = hash2(entry.head, entry.tail);
            let mut place = index(hash) & self.mask;
            for _ in 0..window {
                let Some(word) = self.used.get_mut(place.wrapping_shr(6)) else {
                    break;
                };
                let bit = 1_u64.rotate_left(u32::try_from(place & 63).unwrap_or(0));
                if *word & bit == 0 {
                    *word |= bit;
                    if let Some(slot) = self.slots.get_mut(place) {
                        *slot = (hash & !OUTLINE_INDEX_MASK) | at;
                    }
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
        self.probe_with(id, head, tail, grow)
    }

    #[cfg(test)]
    pub(super) fn try_grow_with(
        &mut self,
        alloc_used: impl FnOnce(usize) -> Option<Vec<u64>>,
        alloc_slots: impl FnOnce(usize) -> Option<Vec<u32>>,
    ) {
        self.grow_with(alloc_used, alloc_slots);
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
        self.used
            .capacity()
            .saturating_mul(core::mem::size_of::<u64>())
            .saturating_add(
                self.slots
                    .capacity()
                    .saturating_mul(core::mem::size_of::<u32>()),
            )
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
            at = at.wrapping_add(1) & mask;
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
            at = at.wrapping_add(1) & mask;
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
            at = at.wrapping_add(1) & mask;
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

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct MemoSlot {
    key: u64,
    value: u32,
    stamp: u32,
}

const _: () = assert!(core::mem::size_of::<MemoSlot>() == 16);

impl MemoSlot {
    const EMPTY: Self = Self {
        key: 0,
        value: 0,
        stamp: 0,
    };
}

#[derive(Clone, Debug)]
pub struct Memo {
    slots: Vec<MemoSlot>,
    high: Vec<u32>,
    len: usize,
    limit: usize,
    stamp: u32,
    enabled: bool,
}

impl Memo {
    #[must_use]
    pub const fn new(limit: usize, enabled: bool) -> Self {
        Self {
            slots: Vec::new(),
            high: Vec::new(),
            len: 0,
            limit,
            stamp: 1,
            enabled,
        }
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.capacity()
    }

    #[must_use]
    pub const fn byte_size(&self) -> usize {
        self.slots
            .capacity()
            .saturating_mul(core::mem::size_of::<MemoSlot>())
            .saturating_add(
                self.high
                    .capacity()
                    .saturating_mul(core::mem::size_of::<u32>()),
            )
    }

    #[must_use]
    #[inline]
    pub fn get(&self, key: u64) -> Option<u64> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(key)) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.key == key {
                let hi = self.high.get(at).copied().unwrap_or(0);
                return Some(pair(hi, slot.value));
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[must_use]
    #[inline]
    pub fn find(&self, key: u64) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(key)) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.key == key {
                return Some(slot.value);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub fn keep(&mut self, key: u64, value: u32) {
        let room = self.len.wrapping_mul(2) < self.slots.len();
        if !room || !self.high.is_empty() || !self.enabled || key == EMPTY {
            return self.set(key, pair(0, value));
        }
        if place(&mut self.slots, &mut [], self.stamp, key, value, 0) {
            self.len = self.len.wrapping_add(1);
        }
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.stamp == self.stamp)
            .count()
    }

    #[inline]
    pub fn set(&mut self, key: u64, value: u64) {
        let _ = self.try_set(key, value);
    }

    #[inline]
    pub fn try_set(&mut self, key: u64, value: u64) -> bool {
        self.try_set_with(
            key,
            value,
            |buf, n| buf.try_reserve_exact(n).is_ok(),
            |buf, n| buf.try_reserve_exact(n).is_ok(),
            |buf, n| buf.try_reserve_exact(n).is_ok(),
        )
    }

    #[inline]
    fn try_set_with(
        &mut self,
        key: u64,
        value: u64,
        reserve_slots: impl FnOnce(&mut Vec<MemoSlot>, usize) -> bool,
        reserve_high: impl FnOnce(&mut Vec<u32>, usize) -> bool,
        reserve_high_grow: impl FnOnce(&mut Vec<u32>, usize) -> bool,
    ) -> bool {
        if !self.enabled || key == EMPTY {
            return false;
        }
        let (hi, lo) = split(value);
        if self.len.wrapping_mul(2) >= self.slots.len() {
            let need_high = hi != 0 || !self.high.is_empty();
            if !self.try_grow_with(need_high, reserve_slots, reserve_high, reserve_high_grow) {
                return self.update_existing(key, value);
            }
        } else if hi != 0
            && self.high.len() < self.slots.len()
            && !self.try_grow_high(reserve_high_grow)
        {
            return false;
        }
        let high = if self.high.is_empty() {
            &mut []
        } else {
            self.high.as_mut_slice()
        };
        if place(&mut self.slots, high, self.stamp, key, lo, hi) {
            self.len = self.len.saturating_add(1);
        }
        true
    }

    #[cold]
    fn try_grow_high(
        &mut self,
        reserve_high_grow: impl FnOnce(&mut Vec<u32>, usize) -> bool,
    ) -> bool {
        let need = self.slots.len().saturating_sub(self.high.len());
        if self.high.capacity() < self.slots.len()
            && (!reserve_high_grow(&mut self.high, need) || self.high.capacity() < self.slots.len())
        {
            return false;
        }
        self.high.resize(self.slots.len(), 0);
        true
    }

    #[cold]
    fn update_existing(&mut self, key: u64, value: u64) -> bool {
        if self.len == 0 || self.slots.is_empty() {
            return false;
        }
        let (hi, lo) = split(value);
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(key)) & mask;
        for _ in 0..self.slots.len() {
            let Some(slot) = self.slots.get_mut(at) else {
                return false;
            };
            if slot.stamp != self.stamp {
                return false;
            }
            if slot.key == key {
                if hi != 0 && self.high.len() <= at {
                    return false;
                }
                slot.value = lo;
                if let Some(hi_slot) = self.high.get_mut(at) {
                    *hi_slot = hi;
                }
                return true;
            }
            at = at.wrapping_add(1) & mask;
        }
        false
    }

    #[cold]
    fn try_grow_with(
        &mut self,
        need_high: bool,
        reserve_slots: impl FnOnce(&mut Vec<MemoSlot>, usize) -> bool,
        reserve_high: impl FnOnce(&mut Vec<u32>, usize) -> bool,
        reserve_high_grow: impl FnOnce(&mut Vec<u32>, usize) -> bool,
    ) -> bool {
        if self.len >= self.limit {
            if self.slots.is_empty() {
                return false;
            }
            if need_high
                && self.high.len() < self.slots.len()
                && !self.try_grow_high(reserve_high_grow)
            {
                return false;
            }
            self.clear();
            return true;
        }
        let size = if self.slots.is_empty() {
            START
        } else {
            let Some(next) = self.slots.len().checked_mul(2) else {
                return false;
            };
            next
        };
        if !size.is_power_of_two() || size <= self.slots.len() {
            return false;
        }
        let cap = self.slots.capacity().max(size);
        let mut next_slots = Vec::new();
        if !reserve_slots(&mut next_slots, cap) || next_slots.capacity() < size {
            return false;
        }
        next_slots.resize(size, MemoSlot::EMPTY);
        let next_high = if !need_high {
            Vec::new()
        } else if self.high.is_empty() {
            let Some(fresh) = try_vec_with(size, 0, reserve_high_grow) else {
                return false;
            };
            fresh
        } else {
            let Some(fresh) = try_vec_with(size, 0, reserve_high) else {
                return false;
            };
            fresh
        };
        let old = core::mem::replace(&mut self.slots, next_slots);
        let old_high = core::mem::replace(&mut self.high, next_high);
        for (at, slot) in old.into_iter().enumerate() {
            if slot.stamp == self.stamp {
                let hi = old_high.get(at).copied().unwrap_or(0);
                let high = if self.high.is_empty() {
                    &mut []
                } else {
                    self.high.as_mut_slice()
                };
                place(&mut self.slots, high, self.stamp, slot.key, slot.value, hi);
            }
        }
        true
    }

    pub fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        if self.len <= MEMO_WINDOW >> 2 {
            self.slots.truncate(MEMO_WINDOW);
            self.high.truncate(MEMO_WINDOW);
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(MemoSlot::EMPTY);
            self.high.fill(0);
            self.stamp = 1;
        }
    }

    pub fn empty(&mut self) {
        self.clear();
    }
}

fn place(
    slots: &mut [MemoSlot],
    high: &mut [u32],
    stamp: u32,
    key: u64,
    value: u32,
    hi: u32,
) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.stamp != stamp || slot.key == key {
            let fresh = slot.stamp != stamp;
            *slot = MemoSlot { key, value, stamp };
            if let Some(hi_slot) = high.get_mut(at) {
                *hi_slot = hi;
            }
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec;
    use alloc::vec::Vec;

    use super::{Interner, Memo, hash1, index, pair};

    fn xorshift(state: &mut u64) -> u32 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        u32::try_from(*state >> 32).unwrap_or(0)
    }

    #[test]
    fn interner_generation_wraparound_matches_model() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut intern = Interner::new();
        let mut keys: Vec<u64> = Vec::new();
        let mut model: BTreeMap<u64, u32> = BTreeMap::new();
        intern.stamp = u32::MAX.wrapping_sub(2);
        for round in 0..8_u32 {
            let ops = if round == 2 { 600 } else { 140 };
            for _ in 0..ops {
                let key = pair(xorshift(&mut state) & 0xff, xorshift(&mut state) & 0xff);
                let hash = hash1(key);
                let got = intern.find(hash, |id| keys.get(index(id)) == Some(&key));
                assert_eq!(got, model.get(&key).copied(), "round {round} key {key}");
                if got.is_none() {
                    let id = u32::try_from(keys.len()).unwrap_or(u32::MAX);
                    keys.push(key);
                    intern.add(hash, id);
                    model.insert(key, id);
                }
            }
            intern.clear();
            model.clear();
            keys.clear();
            for probe in 0..64_u32 {
                let key = pair(probe, round);
                assert_eq!(intern.find(hash1(key), |_| true), None);
            }
        }
        assert!(intern.stamp >= 1 && intern.stamp < 16);
    }

    #[test]
    fn sparse_generations_after_growth_match_fresh_tables() -> Result<(), &'static str> {
        use super::{COMPACT_WINDOW, CompactInterner, MEMO_WINDOW};

        let mut compact = CompactInterner::new();
        let mut memo = Memo::new(COMPACT_WINDOW << 1, true);
        let mut random = 0x27bc_451d_c932_e06e;
        compact.epoch = u8::MAX.wrapping_sub(1);
        memo.stamp = u32::MAX.wrapping_sub(1);
        let large = (COMPACT_WINDOW >> 1).saturating_add(1);
        let mut previous = BTreeMap::new();
        let mut round = 0_u32;
        for count in [COMPACT_WINDOW.saturating_add(1), 17, large, 127, large, 33] {
            let mut model = BTreeMap::new();
            let retained = (compact.size(), memo.size());
            round = round.wrapping_add(1);
            for id in 1..=u32::try_from(count).map_err(|_| "count")? {
                let key = pair(id, if id <= 8 { 0 } else { round });
                let high = if (id ^ round) & 1 == 0 {
                    0
                } else {
                    xorshift(&mut random) | 1
                };
                let mut value = pair(high, id);
                let hash = hash1(key);
                let vacant = compact.seek(hash, |got| got == id).err().ok_or("stale")?;
                assert_eq!(memo.get(key), None);
                compact.put(vacant, hash, id);
                memo.set(key, value);
                if high != 0 && id & 6 == 4 {
                    assert_eq!(memo.get(key), Some(value));
                    value = pair(0, !id);
                    memo.set(key, value);
                }
                model.insert(key, (id, value));
            }
            assert!(compact.size() >= retained.0 && memo.size() >= retained.1);
            assert_eq!((compact.len, memo.len, memo.held()), (count, count, count));
            for (&key, &(id, value)) in &model {
                assert_eq!(compact.seek(hash1(key), |got| got == id), Ok(id));
                assert_eq!(memo.get(key), Some(value));
            }
            for (&key, &(id, _)) in &previous {
                let expected = model.get(&key);
                assert_eq!(memo.get(key), expected.map(|entry| entry.1));
                assert_eq!(
                    compact.seek(hash1(key), |got| got == id).ok(),
                    expected.map(|entry| entry.0)
                );
            }
            let capacity = (compact.size(), memo.size());
            compact.clear::<{ 1 << 22 }>();
            memo.clear();
            assert_eq!((compact.size(), memo.size()), capacity);
            assert_eq!((compact.len, memo.len, memo.held()), (0, 0, 0));
            assert_eq!(compact.gens.len(), compact.entries.len());
            assert_eq!(memo.high.len(), memo.slots.len());
            if count < large {
                assert_eq!(compact.entries.len(), COMPACT_WINDOW);
                assert_eq!(memo.slots.len(), MEMO_WINDOW);
            }
            for (&key, &(id, _)) in &model {
                assert!(compact.seek(hash1(key), |got| got == id).is_err());
                assert_eq!(memo.get(key), None);
            }
            previous = model;
        }
        Ok(())
    }

    #[test]
    fn sparse_regrowth_matches_full_width_inner_admission_and_eviction() {
        const LIMIT: usize = 1 << 17;
        const INNER_LIMIT: usize = 1 << 18;
        let mut full = Memo::new(LIMIT, true);
        for key in 1..=65_537 {
            full.set(key, key);
        }
        full.clear();
        assert_eq!(full.slots.len(), INNER_LIMIT);
        let mut sparse = full.clone();
        sparse.set(1, 1);
        sparse.clear();
        assert_eq!(sparse.slots.len(), 32_768);
        assert_eq!(sparse.size(), full.size());
        for key in 1..=131_072 {
            full.set(key, key);
            sparse.set(key, key);
            if key == 16_385 {
                assert_eq!(sparse.slots.len(), 65_536);
                for memo in [&mut full, &mut sparse] {
                    if memo.size() < INNER_LIMIT {
                        memo.set(u64::MAX, 1);
                    }
                }
            }
            assert_eq!(sparse.size(), full.size());
            assert_eq!(sparse.len, full.len);
        }
        for memo in [&mut full, &mut sparse] {
            assert_eq!(memo.held(), LIMIT);
            assert_eq!(memo.get(u64::MAX), None);
            assert_eq!(memo.get(1), Some(1));
            memo.set(131_073, 1);
            assert_eq!(memo.held(), 1);
            assert_eq!(memo.get(1), None);
            assert_eq!(memo.get(131_073), Some(1));
        }
    }

    #[test]
    fn memo_generation_wraparound_and_empty_match_model() {
        let mut state = 0xd6e8_feb8_6659_fd93_u64;
        let mut memo = Memo::new(1 << 10, true);
        let mut disabled = Memo::new(1 << 10, false);
        let mut model: BTreeMap<u64, u64> = BTreeMap::new();
        memo.stamp = u32::MAX.wrapping_sub(2);
        for round in 0..8_u32 {
            let count = if round == 3 { 1_200_u32 } else { 200_u32 };
            let mut cleared_by_limit = false;
            for step in 0..count {
                let raw = u64::from(xorshift(&mut state) & 0x7ff);
                let key = if raw == 0 { 0 } else { raw };
                let val = pair(round.wrapping_add(1), step.wrapping_add(1));
                let before = memo.held();
                memo.set(key, val);
                disabled.set(key, val);
                assert_eq!(disabled.get(key), None);
                if key == 0 {
                    assert_eq!(memo.get(0), None);
                    continue;
                }
                if memo.held() < before {
                    model.clear();
                    cleared_by_limit = true;
                }
                model.insert(key, val);
                assert_eq!(memo.get(key), Some(val));
            }
            if !cleared_by_limit {
                for (&k, &v) in &model {
                    assert_eq!(memo.get(k), Some(v));
                }
            }
            if round & 1 == 0 {
                memo.clear();
            } else {
                memo.empty();
            }
            model.clear();
            assert_eq!(memo.held(), 0);
            for probe in 1..256_u64 {
                assert_eq!(memo.get(probe), None);
            }
        }
        assert!(memo.stamp >= 1 && memo.stamp < 16);
    }

    #[test]
    fn compact_interner_pair_map_and_l1_caches_wrap_without_stale_leaks() {
        use super::{CompactInterner, PairL1, PairMap, TAG_STEP, TaggedPairL1};

        let mut state = 0x94d0_49bb_1331_11eb_u64;
        let mut compact = CompactInterner::new();
        let mut compact_keys: Vec<u64> = Vec::new();
        let mut compact_model: BTreeMap<u64, u32> = BTreeMap::new();
        compact.epoch = u8::MAX.wrapping_sub(2);

        let mut pair_map: PairMap<256> = PairMap::new();
        let mut pair_model: BTreeMap<(u32, u32), u32> = BTreeMap::new();
        pair_map.stamp = u32::MAX.wrapping_sub(2);

        let mut app_l1: PairL1<64> = PairL1::new();
        app_l1.stamp = u32::MAX.wrapping_sub(2);

        let mut cell_l1: TaggedPairL1<64> = TaggedPairL1::new();
        cell_l1.tag_base = (!(TAG_STEP - 1)).wrapping_sub(TAG_STEP.wrapping_mul(2));

        for round in 0..8_u32 {
            let ops = if round == 2 { 512_u32 } else { 128_u32 };
            for step in 0..ops {
                let a = xorshift(&mut state) & 0x3f;
                let b = xorshift(&mut state) & 0x3f;
                let kind = (xorshift(&mut state) % 10).wrapping_add(1);
                let id = round
                    .wrapping_mul(10_000)
                    .wrapping_add(step)
                    .wrapping_add(1);

                let ckey = pair(a, b);
                let chash = hash1(ckey);
                let got_compact =
                    compact.seek(chash, |idx| compact_keys.get(index(idx)) == Some(&ckey));
                assert_eq!(got_compact.ok(), compact_model.get(&ckey).copied());
                if let Err(at) = got_compact {
                    let cid = u32::try_from(compact_keys.len()).unwrap_or(u32::MAX);
                    compact_keys.push(ckey);
                    compact.put(at, chash, cid);
                    compact_model.insert(ckey, cid);
                }

                let got_pair = pair_map.seek(a, b);
                assert_eq!(got_pair.ok(), pair_model.get(&(a, b)).copied());
                if let Err(at) = got_pair {
                    assert!(pair_map.try_put(at, a, b, id));
                    pair_model.insert((a, b), id);
                }

                let ah = super::hash_pair(a, b);
                if let Some(hit) = app_l1.get(ah, a, b) {
                    assert_eq!(Some(hit), pair_model.get(&(a, b)).copied());
                } else if let Some(&expected) = pair_model.get(&(a, b)) {
                    app_l1.set(ah, a, b, expected);
                    assert_eq!(app_l1.get(ah, a, b), Some(expected));
                }

                let th = super::hash_tagged_pair(kind, a, b);
                cell_l1.set(th, kind, a, b, id);
                assert_eq!(cell_l1.get(th, kind, a, b), Some(id));
                let other_kind = if kind == 10 { 1 } else { kind.wrapping_add(1) };
                if let Some(other) = cell_l1.get(th, other_kind, a, b) {
                    assert_ne!(other, id);
                }
            }
            compact.clear::<256>();
            compact_keys.clear();
            compact_model.clear();
            pair_map.clear();
            pair_model.clear();
            app_l1.clear();
            cell_l1.clear();
            for probe in 0..32_u32 {
                assert!(compact.seek(hash1(pair(probe, round)), |_| true).is_err());
                assert!(pair_map.seek(probe, round).is_err());
                assert_eq!(
                    app_l1.get(super::hash_pair(probe, round), probe, round),
                    None
                );
                assert_eq!(
                    cell_l1.get(super::hash_tagged_pair(1, probe, round), 1, probe, round),
                    None
                );
            }
        }
        assert!(compact.epoch >= 1 && compact.epoch < 16);
        assert!(pair_map.stamp >= 1 && pair_map.stamp < 16);
        assert!(app_l1.stamp >= 1 && app_l1.stamp < 16);
        assert!(cell_l1.tag_base >= TAG_STEP && cell_l1.tag_base < TAG_STEP.wrapping_mul(16));
    }

    fn far_set(far: &mut super::FarMap, term: u32, first: u32) {
        match far.claim(term) {
            Ok(_) => far.settle(usize::MAX, term, first),
            Err(at) => {
                assert_eq!(far.get(term), Some(term));
                far.settle(at, term, first);
            }
        }
    }

    #[test]
    fn outline_table_matches_reference_in_both_modes() -> Result<(), &'static str> {
        use super::{ENTRIES_MOST_KEPT, Kept, OutlineTable, SLOTS_MOST_KEPT, hash2};

        let mut state = 0x517c_c1b7_2722_0a95_u64;
        let mut outline = OutlineTable::default();
        let (mut displaced, mut grown) = (0_usize, 0_usize);
        for batch in [0_usize, 1, 17, 4_000, 40_000, 16, 40_000, 96] {
            for kept in [Kept::Latest, Kept::Every] {
                outline.reset(batch, kept);
                let size = outline.mask.saturating_add(1);
                let mut latest: Vec<Option<(u64, u64, u32)>> = vec![None; size];
                let mut every: BTreeMap<(u64, u64), u32> = BTreeMap::new();
                for id in 1..=u32::try_from(batch.clamp(200, 12_000)).map_err(|_| "id")? {
                    let head = pair(xorshift(&mut state) & 0x3f, xorshift(&mut state) & 0x3f);
                    let tail = pair(xorshift(&mut state) & 1, xorshift(&mut state) & 1);
                    let expected = if kept == Kept::Every {
                        let first = *every.entry((head, tail)).or_insert(id);
                        Some(first).filter(|&first| first != id)
                    } else {
                        let place = index(hash2(head, tail)) & size.wrapping_sub(1);
                        let cell = latest.get_mut(place).ok_or("place")?;
                        let known = cell.filter(|known| (known.0, known.1) == (head, tail));
                        if known.is_none() {
                            displaced = displaced.saturating_add(usize::from(cell.is_some()));
                            *cell = Some((head, tail, id));
                        }
                        known.map(|known| known.2)
                    };
                    assert_eq!(outline.probe(id, head, tail), expected, "{batch} {kept:?}");
                    let first = expected.unwrap_or(id);
                    assert_eq!(outline.probe(first, head, tail), None);
                    assert_eq!(outline.probe(u32::MAX, head, tail), Some(first));
                }
                if kept == Kept::Every {
                    for (&(head, tail), &first) in &every {
                        assert_eq!(outline.probe(u32::MAX, head, tail), Some(first));
                    }
                    grown = grown.saturating_add(usize::from(outline.mask >= size));
                } else {
                    assert_eq!(outline.mask.saturating_add(1), size);
                }
            }
            outline.clear();
            assert!(outline.entries.capacity() <= ENTRIES_MOST_KEPT);
            assert!(outline.slots.len() <= SLOTS_MOST_KEPT);
        }
        assert!(displaced > 0 && grown > 0);
        Ok(())
    }

    #[test]
    fn far_map_claims_survive_growth_and_drop_large_tables() {
        use super::{FAR_MOST_KEPT, FarMap};

        let mut far = FarMap::new();
        let mut model: BTreeMap<u32, u32> = BTreeMap::new();
        let count = u32::try_from(FAR_MOST_KEPT).unwrap_or(0);
        let early = far.claim(7).err().unwrap_or(usize::MAX);
        for key in (0..count).filter(|&key| key != 7) {
            let val = key.wrapping_mul(3).wrapping_add(1);
            far_set(&mut far, key, val);
            model.insert(key, val);
        }
        assert_eq!(far.get(7), Some(7));
        far.settle(early, 7, 99);
        model.insert(7, 99);
        for (&k, &v) in model.iter().step_by(7) {
            assert_eq!((far.get(k), far.claim(k)), (Some(v), Ok(v)));
        }
        assert!(far.slots.len() > FAR_MOST_KEPT);
        far.empty();
        assert_eq!(far.slots.len(), 0);
        assert_eq!(far.get(0), None);
        for round in 0..5_u32 {
            far_set(&mut far, round, round.wrapping_add(100));
            assert_eq!(far.get(round), Some(round.wrapping_add(100)));
            far.clear();
            assert_eq!(far.get(round), None);
        }
    }

    #[test]
    fn far_map_window_shrink_and_reexpand_matches_model() {
        use super::{FAR_WINDOW, FarMap};

        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut far = FarMap::new();
        let mut model: BTreeMap<u32, u32> = BTreeMap::new();
        for round in 0..6_u32 {
            let count = match round {
                0 | 3 => 12_000_u32,
                1 | 4 => 300_u32,
                _ => 5_000_u32,
            };
            let base = round.wrapping_mul(20_000);
            for step in 0..count {
                let key = base.wrapping_add(xorshift(&mut state) & 0x7fff);
                let val = step.wrapping_mul(7).wrapping_add(round);
                far_set(&mut far, key, val);
                model.insert(key, val);
                if step.trailing_zeros() >= 5 {
                    assert_eq!(far.get(key), Some(val));
                }
            }
            for (&k, &v) in &model {
                assert_eq!(far.get(k), Some(v));
            }
            let before = far.slots.len();
            let few = before.wrapping_shr(3);
            let sparse = before > FAR_WINDOW && model.len() < few;
            far.clear();
            let after = if sparse {
                before.wrapping_shr(1)
            } else {
                before
            };
            assert_eq!(far.slots.len(), after);
            for &k in model.keys().step_by(17) {
                assert_eq!(far.get(k), None);
            }
            model.clear();
        }
    }

    #[test]
    fn fallible_memo_shrink_and_box_preserve_state_on_oom() {
        use super::{START, try_box, try_shrink_to_fit_with};

        let mut memo = Memo::new(1 << 10, true);
        assert!(!memo.try_set_with(
            1,
            pair(1, 2),
            |_, _| false,
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
        ));
        assert_eq!((memo.held(), memo.get(1), memo.slots.len()), (0, None, 0));

        assert!(memo.try_set(1, pair(0, 11)));
        assert_eq!(memo.slots.len(), START);
        assert!(!memo.try_set_with(
            2,
            pair(9, 22),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |_, _| false,
        ));
        assert_eq!(memo.get(1), Some(pair(0, 11)));
        assert_eq!(memo.get(2), None);
        assert_eq!(memo.high.len(), 0);

        assert!(memo.try_set(2, pair(9, 22)));
        assert_eq!(memo.high.len(), START);
        let fill_to = START.wrapping_shr(1);
        for key in 3..=u64::try_from(fill_to).unwrap_or(0) {
            assert!(memo.try_set(key, pair(7, u32::try_from(key).unwrap_or(0))));
        }
        let fresh_key = u64::try_from(fill_to.saturating_add(1)).unwrap_or(0);
        assert!(!memo.try_set_with(
            fresh_key,
            pair(5, 99),
            |_, _| false,
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
        ));
        assert_eq!(memo.slots.len(), START);
        assert_eq!(memo.get(fresh_key), None);
        assert_eq!(memo.get(2), Some(pair(9, 22)));

        assert!(!memo.try_set_with(
            fresh_key,
            pair(5, 99),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |_, _| false,
            |b, n| b.try_reserve_exact(n).is_ok(),
        ));
        assert_eq!(memo.slots.len(), START);
        assert_eq!(memo.high.len(), START);
        assert_eq!(memo.get(fresh_key), None);
        assert_eq!(memo.get(2), Some(pair(9, 22)));

        assert!(memo.try_set_with(
            1,
            pair(0, 77),
            |_, _| false,
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
        ));
        assert_eq!(memo.get(1), Some(pair(0, 77)));

        let mut buf: Vec<u32> = Vec::new();
        assert!(buf.try_reserve_exact(64).is_ok());
        buf.extend_from_slice(&[1, 2, 3, 4]);
        let before_cap = buf.capacity();
        try_shrink_to_fit_with(&mut buf, |_, _| false);
        assert_eq!(buf.as_slice(), &[1, 2, 3, 4]);
        assert_eq!(buf.capacity(), before_cap);
        try_shrink_to_fit_with(&mut buf, |fresh, len| fresh.try_reserve_exact(len).is_ok());
        assert_eq!(buf.as_slice(), &[1, 2, 3, 4]);
        assert_eq!(buf.capacity(), 4);
        buf.clear();
        try_shrink_to_fit_with(&mut buf, |_, _| false);
        assert_eq!(buf.capacity(), 0);

        let boxed = try_box(123_u32);
        assert_eq!(boxed.as_deref(), Some(&[123_u32]));

        let mut capped_buf: Vec<u32> = Vec::new();
        assert!(capped_buf.try_reserve_exact(64).is_ok());
        capped_buf.extend_from_slice(&[5, 6]);
        super::try_shrink_to_with(&mut capped_buf, 16, |_, _| false);
        assert_eq!(capped_buf.as_slice(), &[5, 6]);
        assert_eq!(capped_buf.capacity(), 64);
        super::try_shrink_to_with(&mut capped_buf, 16, |fresh, len| {
            fresh.try_reserve_exact(len).is_ok()
        });
        assert_eq!(capped_buf.as_slice(), &[5, 6]);
        assert_eq!(capped_buf.capacity(), 16);

        let mut pairs: super::PairMap<64> = super::PairMap::new();
        assert!(!pairs.try_put_with(0, 1, 2, 10, |_| false));
        assert_eq!(pairs.len(), 0);
        assert_eq!(pairs.try_reserve_for_with(2, |_| false), None);
        assert_eq!(pairs.len(), 0);
        assert_eq!(pairs.try_reserve_for_with(2, |_| true), Some(true));
        assert_eq!(pairs.try_reserve_for_with(2, |_| false), Some(false));
        let at1 = pairs.seek(1, 2).err().unwrap_or(usize::MAX);
        assert!(at1 < usize::MAX);
        assert!(pairs.try_put_with(at1, 1, 2, 10, |_| false));
        let at2 = pairs.seek(3, 4).err().unwrap_or(usize::MAX);
        assert!(at2 < usize::MAX);
        assert!(pairs.try_put_with(at2, 3, 4, 20, |_| false));
        assert_eq!(pairs.seek(1, 2), Ok(10));
        assert_eq!(pairs.seek(3, 4), Ok(20));
    }

    #[test]
    fn memo_first_high_word_oom_preserves_entries_at_and_below_cap() {
        use super::START;

        let mut capped = Memo::new(32, true);
        for key in 1..=32_u64 {
            assert!(capped.try_set(key, pair(0, u32::try_from(key).unwrap_or(0))));
        }
        assert_eq!(capped.slots.len(), START);
        assert_eq!(capped.high.len(), 0);
        assert_eq!(capped.held(), 32);
        assert!(!capped.try_set_with(
            1,
            pair(1, 1),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |_, _| false,
        ));
        assert_eq!(capped.slots.len(), START);
        assert_eq!(capped.high.len(), 0);
        assert_eq!(capped.held(), 32);
        for key in 1..=32_u64 {
            assert_eq!(
                capped.get(key),
                Some(pair(0, u32::try_from(key).unwrap_or(0)))
            );
        }

        let mut growing = Memo::new(1 << 10, true);
        for key in 1..=32_u64 {
            assert!(growing.try_set(key, pair(0, u32::try_from(key).unwrap_or(0))));
        }
        assert_eq!(growing.slots.len(), START);
        assert_eq!(growing.high.len(), 0);
        assert_eq!(growing.held(), 32);
        assert!(!growing.try_set_with(
            33,
            pair(1, 33),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |b, n| b.try_reserve_exact(n).is_ok(),
            |_, _| false,
        ));
        assert_eq!(growing.slots.len(), START);
        assert_eq!(growing.high.len(), 0);
        assert_eq!(growing.held(), 32);
        assert_eq!(growing.get(33), None);
        for key in 1..=32_u64 {
            assert_eq!(
                growing.get(key),
                Some(pair(0, u32::try_from(key).unwrap_or(0)))
            );
        }
    }
}

#[cfg(test)]
mod memo_words_test;
