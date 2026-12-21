use alloc::vec;
use alloc::vec::Vec;

const EMPTY_SLOT: u32 = u32::MAX;
const INITIAL_CAPACITY: usize = 64;

pub fn can_allocate_id(current_len: usize) -> bool {
    let Ok(id) = u32::try_from(current_len) else {
        return false;
    };
    id != EMPTY_SLOT
}

#[derive(Clone, Debug)]
pub struct HashMixer {
    state: u64,
}

impl HashMixer {
    pub(crate) const fn new(seed: u64) -> Self {
        Self {
            state: 0xcbf2_9ce4_8422_2325_u64.wrapping_add(seed),
        }
    }

    pub(crate) fn mix_u8(&mut self, byte: u8) {
        self.state ^= u64::from(byte);
        self.state = self.state.wrapping_mul(0x0100_0000_01b3_u64);
    }

    pub(crate) fn mix_u32(&mut self, value: u32) {
        let [b0, b1, b2, b3] = value.to_le_bytes();
        self.mix_u8(b0);
        self.mix_u8(b1);
        self.mix_u8(b2);
        self.mix_u8(b3);
    }

    pub(crate) fn mix_u64(&mut self, value: u64) {
        let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_le_bytes();
        self.mix_u8(b0);
        self.mix_u8(b1);
        self.mix_u8(b2);
        self.mix_u8(b3);
        self.mix_u8(b4);
        self.mix_u8(b5);
        self.mix_u8(b6);
        self.mix_u8(b7);
    }

    pub(crate) fn mix_bytes(&mut self, bytes: &[u8]) {
        self.mix_u64(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
        for &b in bytes {
            self.mix_u8(b);
        }
    }

    pub(crate) const fn finish(mut self) -> u64 {
        self.state ^= self.state.wrapping_shr(30);
        self.state = self.state.wrapping_mul(0xbf58_476d_1ce4_e5b9_u64);
        self.state ^= self.state.wrapping_shr(27);
        self.state = self.state.wrapping_mul(0x94d0_49bb_1331_11eb_u64);
        self.state ^= self.state.wrapping_shr(31);
        self.state
    }
}

#[derive(Clone, Debug)]
pub struct InternTable {
    slots: Vec<u32>,
    count: usize,
}

impl Default for InternTable {
    fn default() -> Self {
        Self::new()
    }
}

impl InternTable {
    pub(crate) fn new() -> Self {
        Self {
            slots: vec![EMPTY_SLOT; INITIAL_CAPACITY],
            count: 0,
        }
    }

    pub(crate) fn find<F>(&self, hash: u64, mut matches: F) -> Option<u32>
    where
        F: FnMut(u32) -> bool,
    {
        let len = self.slots.len();
        if len == 0 {
            return None;
        }
        let mask = len.wrapping_sub(1);
        let mut idx = hash_to_slot(hash, mask);
        let mut probed = 0_usize;
        while probed < len {
            let &entry = self.slots.get(idx)?;
            if entry == EMPTY_SLOT {
                return None;
            }
            if matches(entry) {
                return Some(entry);
            }
            idx = idx.wrapping_add(1) & mask;
            probed = probed.saturating_add(1);
        }
        None
    }

    pub(crate) fn insert<F>(&mut self, id: u32, hash: u64, hash_of: F) -> bool
    where
        F: Fn(u32) -> u64,
    {
        if id == EMPTY_SLOT {
            return false;
        }
        if self.count.saturating_mul(2) >= self.slots.len() && !self.grow(hash_of) {
            return false;
        }
        let len = self.slots.len();
        if len == 0 {
            return false;
        }
        let mask = len.wrapping_sub(1);
        let mut idx = hash_to_slot(hash, mask);
        let mut probed = 0_usize;
        while probed < len {
            let Some(slot) = self.slots.get_mut(idx) else {
                return false;
            };
            if *slot == EMPTY_SLOT {
                *slot = id;
                self.count = self.count.saturating_add(1);
                return true;
            }
            idx = idx.wrapping_add(1) & mask;
            probed = probed.saturating_add(1);
        }
        false
    }

    fn grow<F>(&mut self, hash_of: F) -> bool
    where
        F: Fn(u32) -> u64,
    {
        let Some(new_len) = self.slots.len().checked_mul(2) else {
            return false;
        };
        if !new_len.is_power_of_two() {
            return false;
        }
        let mut next = vec![EMPTY_SLOT; new_len];
        let mask = new_len.wrapping_sub(1);
        for &entry in &self.slots {
            if entry == EMPTY_SLOT {
                continue;
            }
            let h = hash_of(entry);
            let mut idx = hash_to_slot(h, mask);
            let mut placed = false;
            let mut probed = 0_usize;
            while probed < new_len {
                let Some(slot) = next.get_mut(idx) else {
                    return false;
                };
                if *slot == EMPTY_SLOT {
                    *slot = entry;
                    placed = true;
                    break;
                }
                idx = idx.wrapping_add(1) & mask;
                probed = probed.saturating_add(1);
            }
            if !placed {
                return false;
            }
        }
        self.slots = next;
        true
    }
}

fn hash_to_slot(hash: u64, mask: usize) -> usize {
    let mask_u64 = u64::try_from(mask).unwrap_or(u64::MAX);
    usize::try_from(hash & mask_u64).unwrap_or(0)
}
