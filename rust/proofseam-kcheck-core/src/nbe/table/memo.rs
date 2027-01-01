use alloc::vec::Vec;

use super::{EMPTY, MEMO_WINDOW, START, hash1, index, pair, split, try_vec_with};

#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub(super) struct MemoSlot {
    pub(super) key: u64,
    pub(super) value: u32,
    pub(super) stamp: u32,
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
    pub(super) slots: Vec<MemoSlot>,
    pub(super) high: Vec<u32>,
    pub(super) len: usize,
    pub(super) limit: usize,
    pub(super) stamp: u32,
    pub(super) enabled: bool,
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
    pub(super) fn try_set_with(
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
