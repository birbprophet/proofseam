use alloc::vec;
use alloc::vec::Vec;

const EMPTY: u64 = u64::MAX;
const START: usize = 1 << 6;
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
const SECOND: u64 = 0xd6e8_feb8_6659_fd93;

pub(super) fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

pub(super) const fn pair(high: u32, low: u32) -> u64 {
    let [a, b, c, d] = high.to_le_bytes();
    let [e, f, g, h] = low.to_le_bytes();
    u64::from_le_bytes([e, f, g, h, a, b, c, d])
}

pub(super) const fn split(key: u64) -> (u32, u32) {
    let [e, f, g, h, a, b, c, d] = key.to_le_bytes();
    (
        u32::from_le_bytes([a, b, c, d]),
        u32::from_le_bytes([e, f, g, h]),
    )
}

pub(super) const fn hash1(key: u64) -> u32 {
    let mixed = (key ^ key.wrapping_shr(32)).wrapping_mul(MULTIPLIER);
    split(mixed ^ mixed.wrapping_shr(29)).0
}

pub(super) const fn hash2(first: u64, second: u64) -> u32 {
    let mixed = first.wrapping_mul(MULTIPLIER).rotate_left(23) ^ second;
    hash1(mixed.wrapping_mul(SECOND))
}

#[derive(Clone, Debug, Default)]
pub(super) struct Interner {
    slots: Vec<u32>,
    len: usize,
}

impl Interner {
    pub(super) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    pub(super) fn find(&self, hash: u32, same: impl Fn(u32) -> bool) -> Option<u32> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash) & mask;
        loop {
            let &slot = self.slots.get(at)?;
            let id = slot.checked_sub(1)?;
            if same(id) {
                return Some(id);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub(super) fn add(&mut self, hash: u32, id: u32, hash_of: impl Fn(u32) -> u32) {
        if self.len.wrapping_mul(2) >= self.slots.len() {
            let size = self.slots.len().wrapping_mul(2).max(START);
            let old = core::mem::replace(&mut self.slots, vec![0; size]);
            for slot in old {
                if let Some(known) = slot.checked_sub(1) {
                    self.place(hash_of(known), slot);
                }
            }
        }
        self.place(hash, id.wrapping_add(1));
        self.len = self.len.wrapping_add(1);
    }

    fn place(&mut self, hash: u32, value: u32) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if *slot == 0 {
                *slot = value;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }
}

#[derive(Clone, Debug)]
pub(super) struct Memo {
    slots: Vec<(u64, u64)>,
    len: usize,
    limit: usize,
    enabled: bool,
}

impl Memo {
    pub(super) const fn new(limit: usize, enabled: bool) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit,
            enabled,
        }
    }

    #[inline]
    pub(super) fn get(&self, key: u64) -> Option<u64> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(key)) & mask;
        loop {
            let &(found, value) = self.slots.get(at)?;
            if found == key {
                return Some(value);
            }
            if found == EMPTY {
                return None;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub(super) fn set(&mut self, key: u64, value: u64) {
        if !self.enabled || key == EMPTY {
            return;
        }
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        if place(&mut self.slots, key, value) {
            self.len = self.len.wrapping_add(1);
        }
    }

    fn grow(&mut self) {
        if self.len >= self.limit {
            self.clear();
        }
        let size = self.slots.len().wrapping_mul(2).max(START);
        let old = core::mem::replace(&mut self.slots, vec![(EMPTY, 0); size]);
        for (key, value) in old {
            if key != EMPTY {
                place(&mut self.slots, key, value);
            }
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }
}

fn place(slots: &mut [(u64, u64)], key: u64, value: u64) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.0 == key || slot.0 == EMPTY {
            let fresh = slot.0 == EMPTY;
            *slot = (key, value);
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}

#[derive(Clone, Debug)]
pub(super) struct PairMemo {
    slots: Vec<(u64, u64, bool)>,
    len: usize,
    limit: usize,
    enabled: bool,
}

impl PairMemo {
    pub(super) const fn new(limit: usize, enabled: bool) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit,
            enabled,
        }
    }

    #[inline]
    pub(super) fn get(&self, first: u64, second: u64) -> Option<bool> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash2(first, second)) & mask;
        loop {
            let &(a, b, value) = self.slots.get(at)?;
            if a == first && b == second {
                return Some(value);
            }
            if a == EMPTY {
                return None;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub(super) fn set(&mut self, first: u64, second: u64, value: bool) {
        if !self.enabled || first == EMPTY {
            return;
        }
        if self.len.wrapping_mul(2) >= self.slots.len() {
            if self.len >= self.limit {
                self.clear();
            }
            let size = self.slots.len().wrapping_mul(2).max(START);
            let old = core::mem::replace(&mut self.slots, vec![(EMPTY, 0, false); size]);
            for entry in old {
                if entry.0 != EMPTY {
                    self.place(entry);
                }
            }
        }
        if self.place((first, second, value)) {
            self.len = self.len.wrapping_add(1);
        }
    }

    fn place(&mut self, entry: (u64, u64, bool)) -> bool {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash2(entry.0, entry.1)) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if slot.0 == EMPTY || (slot.0, slot.1) == (entry.0, entry.1) {
                let fresh = slot.0 == EMPTY;
                *slot = entry;
                return fresh;
            }
            at = at.wrapping_add(1) & mask;
        }
        false
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }
}
