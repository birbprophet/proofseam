use alloc::vec::Vec;
use core::borrow::Borrow;

const EMPTY_SLOT: u32 = u32::MAX;
const INITIAL_CAPACITY: usize = 16;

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
        self.mix_u64(u64::from(value));
    }

    pub(crate) const fn mix_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(17) ^ value).wrapping_mul(0x9e37_79b1_85eb_ca87);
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

#[derive(Clone, Debug, Default)]
pub struct InternTable {
    slots: Vec<u32>,
}

pub enum Entry {
    Occupied(u32),
    Vacant(usize),
}

impl InternTable {
    pub(crate) const fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub(crate) fn clear(&mut self) {
        self.slots.truncate(256);
        self.slots.fill(EMPTY_SLOT);
    }

    fn probe(slots: &[u32], hash: u64, matches: impl Fn(u32) -> bool) -> Option<Entry> {
        let mask = slots.len().checked_sub(1)?;
        let mut idx = hash_to_slot(hash, mask);
        for _ in 0..slots.len() {
            let &id = slots.get(idx)?;
            if id == EMPTY_SLOT {
                return Some(Entry::Vacant(idx));
            }
            if matches(id) {
                return Some(Entry::Occupied(id));
            }
            idx = idx.wrapping_add(1) & mask;
        }
        None
    }

    pub(crate) fn find(&self, hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        match Self::probe(&self.slots, hash, matches)? {
            Entry::Occupied(id) => Some(id),
            Entry::Vacant(_) => None,
        }
    }

    pub(crate) fn entry<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &[T],
        key: &Q,
        hash_of: impl Fn(&Q) -> u64,
    ) -> Option<Entry> {
        let hash = hash_of(key);
        if !self.slots.is_empty() {
            let entry = Self::probe(&self.slots, hash, |id| {
                usize::try_from(id)
                    .ok()
                    .and_then(|i| items.get(i))
                    .is_some_and(|v| v.borrow() == key)
            })?;
            if matches!(entry, Entry::Occupied(_)) || items.len() < self.slots.len().wrapping_shr(1)
            {
                return Some(entry);
            }
        }
        let size = self.slots.len().checked_mul(2)?.max(INITIAL_CAPACITY);
        self.slots.clear();
        self.slots.resize(size, EMPTY_SLOT);
        for (i, item) in items.iter().enumerate() {
            let Entry::Vacant(slot) = Self::probe(&self.slots, hash_of(item.borrow()), |_| false)?
            else {
                return None;
            };
            *self.slots.get_mut(slot)? = u32::try_from(i).ok()?;
        }
        Self::probe(&self.slots, hash, |_| false)
    }

    pub(crate) fn insert<T>(&mut self, slot: usize, items: &mut Vec<T>, value: T) -> Option<u32> {
        let id = u32::try_from(items.len()).ok()?;
        let dest = self.slots.get_mut(slot)?;
        if id == EMPTY_SLOT || *dest != EMPTY_SLOT {
            return None;
        }
        items.push(value);
        *dest = id;
        Some(id)
    }
}

fn hash_to_slot(hash: u64, mask: usize) -> usize {
    let mask_u64 = u64::try_from(mask).unwrap_or(u64::MAX);
    usize::try_from(hash & mask_u64).unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::{Entry, InternTable};

    #[test]
    fn colliding_ids_survive_wraparound_growth_and_reset() -> Result<(), &'static str> {
        let mut items = Vec::new();
        let mut table = InternTable::new();
        for round in 0..2 {
            for id in 0..300_u32 {
                let key = (round, id);
                let Entry::Vacant(slot) = table.entry(&items, &key, |_| u64::MAX).ok_or("probe")?
                else {
                    return Err("false match");
                };
                assert_eq!(table.insert(slot, &mut items, key), Some(id));
            }
            for &key in &items {
                assert!(
                    matches!(table.entry(&items, &key, |_| u64::MAX), Some(Entry::Occupied(id)) if id == key.1)
                );
            }
            items.clear();
            table.clear();
        }
        Ok(())
    }
}
