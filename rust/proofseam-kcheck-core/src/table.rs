use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

const EMPTY_SLOT: u64 = u64::MAX;
const INITIAL_CAPACITY: usize = 16;
const INTERN_CAPACITY: usize = 64;
const SMALL_CAPACITY: usize = 1024;
const SPREAD: u64 = 0x9e37_79b1_85eb_ca87;
const SETTLE: u64 = 0x94d0_49bb_1331_11eb;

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

    pub(crate) fn mix_u32(&mut self, value: u32) {
        self.mix_u64(u64::from(value));
    }

    pub(crate) const fn mix_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(17) ^ value).wrapping_mul(SPREAD);
    }

    pub(crate) fn mix_bytes(&mut self, bytes: &[u8]) {
        self.mix_u64(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
        let (words, tail) = bytes.as_chunks();
        for &word in words {
            self.mix_u64(u64::from_le_bytes(word));
        }
        let last = tail
            .iter()
            .fold(0_u64, |last, &b| last.wrapping_shl(8) | u64::from(b));
        self.mix_u64(last);
    }

    pub(crate) const fn finish(self) -> u64 {
        settle(self.state)
    }
}

const fn settle(state: u64) -> u64 {
    state.rotate_left(32).wrapping_mul(SETTLE)
}

pub const fn hash_words(low: u64, high: u64) -> u64 {
    settle(low.wrapping_mul(SPREAD) ^ high.wrapping_mul(SETTLE))
}

#[derive(Clone, Debug, Default)]
pub struct InternTable {
    slots: Vec<u64>,
}

pub enum Entry {
    Occupied(u32),
    Vacant(Slot),
}

#[derive(Clone, Copy)]
pub struct Slot {
    index: usize,
    tag: u64,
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
            self.remove(tag_of(hash_of(item.borrow())) | u64::from(id))?;
        }
        Some(())
    }

    fn remove(&mut self, entry: u64) -> Option<()> {
        let mask = self.slots.len().checked_sub(1)?;
        let mut hole = home(entry, mask);
        loop {
            let found = *self.slots.get(hole)?;
            if found == entry {
                break;
            }
            if found == EMPTY_SLOT {
                return None;
            }
            hole = hole.wrapping_add(1) & mask;
        }
        let mut next = hole;
        loop {
            next = next.wrapping_add(1) & mask;
            let moved = *self.slots.get(next)?;
            if moved == EMPTY_SLOT || next == hole {
                *self.slots.get_mut(hole)? = EMPTY_SLOT;
                return Some(());
            }
            let reach = next.wrapping_sub(home(moved, mask)) & mask;
            if reach >= next.wrapping_sub(hole) & mask {
                *self.slots.get_mut(hole)? = moved;
                hole = next;
            }
        }
    }

    fn probe(slots: &[u64], tag: u64, matches: impl Fn(u32) -> bool) -> Option<Entry> {
        let mask = slots.len().checked_sub(1)?;
        let mut index = home(tag, mask);
        for _ in 0..slots.len() {
            let found = *slots.get(index)?;
            if found == EMPTY_SLOT {
                return Some(Entry::Vacant(Slot { index, tag }));
            }
            if found & TAG_BITS == tag {
                let id = id_of(found);
                if matches(id) {
                    return Some(Entry::Occupied(id));
                }
            }
            index = index.wrapping_add(1) & mask;
        }
        None
    }

    pub(crate) fn find(&self, hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        match Self::probe(&self.slots, tag_of(hash), matches)? {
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
        self.entry_hashed(items, key, hash_of(key))
    }

    pub(crate) fn entry_hashed<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &[T],
        key: &Q,
        hash: u64,
    ) -> Option<Entry> {
        self.entry_by(items.len(), hash, |id| {
            usize::try_from(id)
                .ok()
                .and_then(|i| items.get(i))
                .is_some_and(|v| v.borrow() == key)
        })
    }

    pub(crate) fn entry_by(
        &mut self,
        len: usize,
        hash: u64,
        matches: impl Fn(u32) -> bool,
    ) -> Option<Entry> {
        let tag = tag_of(hash);
        if !self.slots.is_empty() {
            let entry = Self::probe(&self.slots, tag, matches)?;
            if matches!(entry, Entry::Occupied(_)) || len < self.slots.len().wrapping_shr(1) {
                return Some(entry);
            }
        }
        self.grow()?;
        Self::probe(&self.slots, tag, |_| false)
    }

    fn grow(&mut self) -> Option<()> {
        let factor = if self.slots.len() < SMALL_CAPACITY {
            4
        } else {
            2
        };
        let size = self.slots.len().checked_mul(factor)?.max(INTERN_CAPACITY);
        let old = core::mem::replace(&mut self.slots, vec![EMPTY_SLOT; size]);
        for entry in old {
            if entry != EMPTY_SLOT {
                let Entry::Vacant(slot) = Self::probe(&self.slots, entry & TAG_BITS, |_| false)?
                else {
                    return None;
                };
                *self.slots.get_mut(slot.index)? = entry;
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
        let dest = self.slots.get_mut(slot.index)?;
        if id == u32::MAX || *dest != EMPTY_SLOT {
            return None;
        }
        *dest = slot.tag | u64::from(id);
        Some(())
    }
}

const TAG_BITS: u64 = 0xffff_ffff_0000_0000;

const fn tag_of(hash: u64) -> u64 {
    hash & TAG_BITS
}

fn id_of(entry: u64) -> u32 {
    u32::try_from(entry & !TAG_BITS).unwrap_or(u32::MAX)
}

fn home(entry: u64, mask: usize) -> usize {
    usize::try_from(entry.wrapping_shr(32)).unwrap_or(usize::MAX) & mask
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
        let mut idx = home(settle(key.wrapping_mul(SPREAD)), mask);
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

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{Cache, Entry, InternTable};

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
        for hash in [|_: &u32| 7_u64, |key: &u32| u64::from(*key)] {
            for keep in [0_usize, 5, 40] {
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
