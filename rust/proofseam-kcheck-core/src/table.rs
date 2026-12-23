use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

const EMPTY_SLOT: u64 = u64::MAX;
const MAX_ID: u32 = u32::MAX - 1;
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
    slots: Vec<u64>,
}

#[derive(Clone, Copy, Debug)]
pub struct Slot {
    at: usize,
    tag: u64,
}

pub enum Entry {
    Occupied(u32),
    Vacant(Slot),
}

const fn tag_of(hash: u64) -> u64 {
    hash.wrapping_shr(32).wrapping_shl(32)
}

fn id_of(slot: u64) -> u32 {
    u32::try_from(slot & u64::from(u32::MAX)).unwrap_or(u32::MAX)
}

fn home(tag: u64, mask: usize) -> usize {
    hash_to_slot(tag.wrapping_shr(32), mask)
}

impl InternTable {
    pub(crate) const fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub(crate) fn clear(&mut self, used: usize) {
        if used == 0 {
            return;
        }
        self.slots
            .truncate(used.saturating_mul(4).next_power_of_two().max(64));
        self.slots.fill(EMPTY_SLOT);
    }

    pub(crate) fn rollback<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &mut Vec<T>,
        len: usize,
        hash_of: impl Fn(&Q) -> u64,
    ) -> Option<()> {
        while items.len() > len {
            let item = items.pop()?;
            let id = u32::try_from(items.len()).ok()?;
            let tag = tag_of(hash_of(item.borrow()));
            let mask = self.slots.len().checked_sub(1)?;
            let mut idx = home(tag, mask);
            while *self.slots.get(idx)? != tag | u64::from(id) {
                if *self.slots.get(idx)? == EMPTY_SLOT {
                    return None;
                }
                idx = idx.wrapping_add(1) & mask;
            }
            *self.slots.get_mut(idx)? = EMPTY_SLOT;
        }
        Some(())
    }

    #[inline]
    fn probe(slots: &[u64], tag: u64, matches: impl Fn(u32) -> bool) -> Option<Entry> {
        let mask = slots.len().checked_sub(1)?;
        let mut at = home(tag, mask);
        for _ in 0..slots.len() {
            let &slot = slots.get(at)?;
            if slot == EMPTY_SLOT {
                return Some(Entry::Vacant(Slot { at, tag }));
            }
            if tag_of(slot) == tag && matches(id_of(slot)) {
                return Some(Entry::Occupied(id_of(slot)));
            }
            at = at.wrapping_add(1) & mask;
        }
        None
    }

    pub(crate) fn find(&self, hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        match Self::probe(&self.slots, tag_of(hash), matches)? {
            Entry::Occupied(id) => Some(id),
            Entry::Vacant(_) => None,
        }
    }

    #[inline]
    pub(crate) fn entry<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &[T],
        key: &Q,
        hash_of: impl Fn(&Q) -> u64,
    ) -> Option<Entry> {
        let tag = tag_of(hash_of(key));
        if !self.slots.is_empty() {
            let entry = Self::probe(&self.slots, tag, |id| {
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
        self.grow()?;
        Self::probe(&self.slots, tag, |_| false)
    }

    fn grow(&mut self) -> Option<()> {
        let size = self.slots.len().checked_mul(2)?.max(INITIAL_CAPACITY);
        let old = core::mem::replace(&mut self.slots, vec![EMPTY_SLOT; size]);
        let mut ordered = vec![EMPTY_SLOT; old.len().wrapping_shr(1)];
        for slot in old {
            if slot != EMPTY_SLOT {
                *ordered.get_mut(usize::try_from(id_of(slot)).ok()?)? = slot;
            }
        }
        for slot in ordered {
            if slot != EMPTY_SLOT {
                let Entry::Vacant(free) = Self::probe(&self.slots, tag_of(slot), |_| false)? else {
                    return None;
                };
                *self.slots.get_mut(free.at)? = slot;
            }
        }
        Some(())
    }

    pub(crate) fn insert<T>(&mut self, slot: Slot, items: &mut Vec<T>, value: T) -> Option<u32> {
        let id = u32::try_from(items.len()).ok()?;
        self.occupy(slot, id)?;
        items.push(value);
        Some(id)
    }

    pub(crate) fn occupy(&mut self, slot: Slot, id: u32) -> Option<()> {
        let dest = self.slots.get_mut(slot.at)?;
        if id > MAX_ID || *dest != EMPTY_SLOT {
            return None;
        }
        *dest = slot.tag | u64::from(id);
        Some(())
    }
}

pub fn pair_key(a: u32, b: u32) -> u64 {
    u64::from(a).wrapping_shl(32) | u64::from(b)
}

const EMPTY_KEY: u64 = u64::MAX;
const CACHE_LIMIT: usize = 1 << 21;

#[derive(Clone, Debug, Default)]
pub struct Cache {
    slots: Vec<(u64, u32)>,
    len: usize,
}

impl Cache {
    pub(crate) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn slot(&self, key: u64) -> Option<(usize, bool)> {
        let mask = self.slots.len().checked_sub(1)?;
        let mut mixer = HashMixer::new(0);
        mixer.mix_u64(key);
        let mut idx = hash_to_slot(mixer.finish(), mask);
        loop {
            let &(found, _) = self.slots.get(idx)?;
            if found == key {
                return Some((idx, true));
            }
            if found == EMPTY_KEY {
                return Some((idx, false));
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    pub(crate) fn get(&self, key: u64) -> Option<u32> {
        let (idx, true) = self.slot(key)? else {
            return None;
        };
        self.slots.get(idx).map(|&(_, value)| value)
    }

    pub(crate) fn insert(&mut self, key: u64, value: u32) {
        if key == EMPTY_KEY {
            return;
        }
        if self.len >= CACHE_LIMIT {
            self.clear();
        }
        if self.len >= self.slots.len().wrapping_shr(1) {
            let size = self.slots.len().saturating_mul(2).max(INITIAL_CAPACITY);
            let old = core::mem::replace(&mut self.slots, vec![(EMPTY_KEY, 0); size]);
            for entry in old {
                if entry.0 != EMPTY_KEY {
                    self.store(entry);
                }
            }
        }
        if self.store((key, value)) {
            self.len = self.len.saturating_add(1);
        }
    }

    fn store(&mut self, entry: (u64, u32)) -> bool {
        let Some((idx, found)) = self.slot(entry.0) else {
            return false;
        };
        if let Some(slot) = self.slots.get_mut(idx) {
            *slot = entry;
        }
        !found
    }

    pub(crate) fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        let keep = self.len.saturating_mul(8).next_power_of_two();
        self.slots.truncate(keep.min(1 << 16));
        self.slots.fill((EMPTY_KEY, 0));
        self.len = 0;
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(u64) -> bool) {
        if self.len == 0 {
            return;
        }
        let size = self.slots.len();
        let old = core::mem::replace(&mut self.slots, vec![(EMPTY_KEY, 0); size]);
        self.len = 0;
        for entry in old {
            if entry.0 != EMPTY_KEY && keep(entry.0) && self.store(entry) {
                self.len = self.len.saturating_add(1);
            }
        }
    }
}

fn hash_to_slot(hash: u64, mask: usize) -> usize {
    let mask_u64 = u64::try_from(mask).unwrap_or(u64::MAX);
    usize::try_from(hash & mask_u64).unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{Cache, Entry, HashMixer, InternTable};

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
            table.clear(items.len());
            items.clear();
        }
        Ok(())
    }
    #[test]
    fn rollback_restores_the_sequential_table_across_growth() -> Result<(), &'static str> {
        let spread = |key: &u32| {
            let mut mixer = HashMixer::new(0);
            mixer.mix_u32(*key);
            mixer.finish()
        };
        let wrapping = |key: &u32| u64::MAX.wrapping_sub(u64::from(key % 3).wrapping_shl(32));
        for hash in [
            |_: &u32| 7_u64,
            |key: &u32| u64::from(*key),
            spread,
            wrapping,
        ] {
            for keep in [0_usize, 5, 40, 129, 190] {
                let mut items = Vec::new();
                let mut table = InternTable::new();
                for key in 0..200_u32 {
                    let Entry::Vacant(slot) = table.entry(&items, &key, hash).ok_or("probe")?
                    else {
                        return Err("false match");
                    };
                    table.insert(slot, &mut items, key).ok_or("insert")?;
                }
                table.rollback(&mut items, keep, hash).ok_or("rollback")?;
                assert_eq!(items.len(), keep);
                for key in 0..200_u32 {
                    let present = matches!(
                        table.entry(&items, &key, hash),
                        Some(Entry::Occupied(id)) if id == key
                    );
                    assert_eq!(present, usize::try_from(key).is_ok_and(|key| key < keep));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn cache_agrees_with_an_ordered_map() {
        let mut cache = Cache::new();
        let mut model = BTreeMap::new();
        let mut state = 1_u64;
        for step in 0..4_000_u32 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            let key = state.wrapping_shr(52);
            assert_eq!(cache.get(key), model.get(&key).copied());
            cache.insert(key, step);
            model.insert(key, step);
            if step == 1_500 || step == 3_000 {
                let keep_even = step == 1_500;
                cache.retain(|k| (k & 1 == 0) == keep_even);
                model.retain(|&k, _| (k & 1 == 0) == keep_even);
                for probe in 0..4_096_u64 {
                    assert_eq!(cache.get(probe), model.get(&probe).copied());
                }
            }
        }
        for (&key, &value) in &model {
            assert_eq!(cache.get(key), Some(value));
        }
    }
}
