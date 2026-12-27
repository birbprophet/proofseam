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
    let (mut left, mut right) = (left.wrapping_shr(start), right.wrapping_shr(start));
    let mut run = run;
    loop {
        let gap = run.trailing_ones();
        let above = run.wrapping_shr(gap);
        if above == 0 {
            return pair(left, right);
        }
        let width = above.trailing_zeros();
        let low = 1_u32.wrapping_shl(gap).wrapping_sub(1);
        run = run & low | run.wrapping_shr(width) & !low;
        left = left & low | left.wrapping_shr(width) & !low;
        right = right & low | right.wrapping_shr(width) & !low;
    }
}

#[must_use]
#[inline]
pub fn hash2(first: u64, second: u64) -> u32 {
    let mixed = first.wrapping_mul(MULTIPLIER).rotate_left(23) ^ second;
    split(mixed.wrapping_mul(SECOND)).0
}

const MOST_KEPT: usize = 1 << 22;
const FAR_START: usize = 1 << 8;
const FAR_MOST_KEPT: usize = 1 << 20;
const SLOTS_MOST_KEPT: usize = 1 << 20;
const HASH_MULT_32: u32 = 0x9e37_79b1;
const PAGE_BITS: u32 = 8;
const PAGE: usize = 1 << PAGE_BITS;

#[derive(Clone, Copy, Debug)]
struct OutlineSlot {
    head: u64,
    tail: u64,
    id: u32,
    stamp: u32,
}

impl OutlineSlot {
    const EMPTY: Self = Self {
        head: 0,
        tail: 0,
        id: 0,
        stamp: 0,
    };
}

#[derive(Clone, Debug)]
pub struct OutlineTable {
    slots: Vec<OutlineSlot>,
    mask: usize,
    #[cfg(test)]
    pub(super) stamp: u32,
    #[cfg(not(test))]
    stamp: u32,
}

impl Default for OutlineTable {
    fn default() -> Self {
        Self::new()
    }
}

impl OutlineTable {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            mask: 0,
            stamp: 1,
        }
    }

    pub fn reset(&mut self, len: usize) {
        let size = len.saturating_mul(2).next_power_of_two();
        if self.slots.len() > SLOTS_MOST_KEPT && size <= SLOTS_MOST_KEPT {
            self.slots = Vec::new();
            self.stamp = 1;
        }
        if self.slots.len() < size {
            self.slots.resize(size, OutlineSlot::EMPTY);
        }
        self.mask = size.wrapping_sub(1);
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(OutlineSlot::EMPTY);
            self.stamp = 1;
        }
    }

    #[inline]
    pub fn probe(&mut self, id: u32, head: u64, tail: u64) -> Option<u32> {
        let hash = hash2(head, tail);
        let entry = self.slots.get_mut(index(hash) & self.mask)?;
        if entry.stamp == self.stamp
            && entry.id != 0
            && entry.id != id
            && entry.head == head
            && entry.tail == tail
        {
            return Some(entry.id);
        }
        *entry = OutlineSlot {
            head,
            tail,
            id,
            stamp: self.stamp,
        };
        None
    }
}

#[derive(Clone, Copy, Debug)]
struct FarSlot {
    term: u32,
    first: u32,
    stamp: u32,
}

impl FarSlot {
    const EMPTY: Self = Self {
        term: 0,
        first: 0,
        stamp: 0,
    };
}

#[inline]
const fn hash_id(id: u32) -> u32 {
    let mixed = id.wrapping_mul(HASH_MULT_32);
    mixed ^ mixed.wrapping_shr(16)
}

#[derive(Clone, Debug)]
pub struct FarMap {
    slots: Vec<FarSlot>,
    len: usize,
    #[cfg(test)]
    pub(super) stamp: u32,
    #[cfg(not(test))]
    stamp: u32,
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
            stamp: 1,
        }
    }

    #[must_use]
    #[inline]
    pub fn get(&self, term: u32) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash_id(term)) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.term == term {
                return Some(slot.first);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub fn set(&mut self, term: u32, first: u32) {
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash_id(term)) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if slot.stamp != self.stamp {
                *slot = FarSlot {
                    term,
                    first,
                    stamp: self.stamp,
                };
                self.len = self.len.saturating_add(1);
                return;
            }
            if slot.term == term {
                slot.first = first;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let size = self.slots.len().wrapping_mul(2).max(FAR_START);
        let old = core::mem::replace(&mut self.slots, vec![FarSlot::EMPTY; size]);
        let mask = size.wrapping_sub(1);
        for slot in old {
            if slot.stamp == self.stamp {
                self.place(slot, mask);
            }
        }
    }

    #[inline]
    fn place(&mut self, value: FarSlot, mask: usize) {
        let mut at = index(hash_id(value.term)) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if slot.stamp != self.stamp {
                *slot = value;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub fn clear(&mut self) {
        if self.slots.len() > FAR_MOST_KEPT {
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
            self.slots.fill(FarSlot::EMPTY);
            self.stamp = 1;
        }
    }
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
        if self.pages.capacity() > max_pages {
            self.pages.shrink_to(max_pages);
        }
        let max_places = 1 << 13;
        if self.places.capacity() > max_places {
            self.places.truncate(max_places);
            self.places.shrink_to(max_places);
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
struct MemoSlot {
    key: u64,
    value: u64,
    stamp: u32,
}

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
            len: 0,
            limit,
            stamp: 1,
            enabled,
        }
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.len()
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
                return Some(slot.value);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.stamp == self.stamp)
            .count()
    }

    pub fn set(&mut self, key: u64, value: u64) {
        if !self.enabled || key == EMPTY {
            return;
        }
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        if place(&mut self.slots, self.stamp, key, value) {
            self.len = self.len.saturating_add(1);
        }
    }

    fn grow(&mut self) {
        if self.len >= self.limit {
            self.clear();
            return;
        }
        let size = self.slots.len().wrapping_mul(2).max(START);
        let old = core::mem::replace(&mut self.slots, vec![MemoSlot::EMPTY; size]);
        for slot in old {
            if slot.stamp == self.stamp {
                place(&mut self.slots, self.stamp, slot.key, slot.value);
            }
        }
    }

    pub fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(MemoSlot::EMPTY);
            self.stamp = 1;
        }
    }

    pub fn empty(&mut self) {
        self.clear();
    }
}

fn place(slots: &mut [MemoSlot], stamp: u32, key: u64, value: u64) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.stamp != stamp || slot.key == key {
            let fresh = slot.stamp != stamp;
            *slot = MemoSlot { key, value, stamp };
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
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
}
