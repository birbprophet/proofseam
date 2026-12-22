use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

use crate::expr::hash_expr;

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
    touched: Vec<u32>,
}

pub enum Entry {
    Occupied(u32),
    Vacant(usize),
}

impl InternTable {
    pub(crate) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            touched: Vec::new(),
        }
    }

    pub(crate) fn clear_tracked(&mut self) -> Option<()> {
        for &slot in &self.touched {
            let idx = usize::try_from(slot).ok()?;
            *self.slots.get_mut(idx)? = EMPTY_SLOT;
        }
        self.touched.clear();
        Some(())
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
            let mask = self.slots.len().checked_sub(1)?;
            let mut idx = hash_to_slot(hash_of(item.borrow()), mask);
            while *self.slots.get(idx)? != id {
                if *self.slots.get(idx)? == EMPTY_SLOT {
                    return None;
                }
                idx = idx.wrapping_add(1) & mask;
            }
            *self.slots.get_mut(idx)? = EMPTY_SLOT;
        }
        Some(())
    }

    #[inline(always)]
    fn probe(slots: &[u32], hash: u64, matches: impl Fn(u32) -> bool) -> Option<Entry> {
        let mask = slots.len().checked_sub(1)?;
        let mut idx = hash_to_slot(hash, mask);
        loop {
            let &id = slots.get(idx)?;
            if id == EMPTY_SLOT {
                return Some(Entry::Vacant(idx));
            }
            if matches(id) {
                return Some(Entry::Occupied(id));
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    #[inline(always)]
    pub(crate) fn find(&self, hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        match Self::probe(&self.slots, hash, matches)? {
            Entry::Occupied(id) => Some(id),
            Entry::Vacant(_) => None,
        }
    }

    #[inline(always)]
    pub(crate) fn entry<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &[T],
        key: &Q,
        hash_of: impl Fn(&Q) -> u64,
    ) -> Option<Entry> {
        let hash = hash_of(key);
        self.entry_hashed(items, key, hash, hash_of)
    }

    #[inline(always)]
    pub(crate) fn entry_hashed<T: Borrow<Q>, Q: Eq + ?Sized>(
        &mut self,
        items: &[T],
        key: &Q,
        hash: u64,
        hash_of: impl Fn(&Q) -> u64,
    ) -> Option<Entry> {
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

    #[inline(always)]
    pub(crate) fn find_expr(
        &self,
        nodes: &[crate::expr::Expr],
        hash: u64,
        node: crate::expr::Expr,
    ) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len().checked_sub(1)?;
        let mut idx = hash_to_slot(hash, mask);
        loop {
            let &id = self.slots.get(idx)?;
            if id == EMPTY_SLOT {
                return None;
            }
            let abs = usize::try_from(id).ok()?;
            if let Some(&known) = nodes.get(abs)
                && known == node
            {
                return Some(id);
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    #[inline(always)]
    pub(crate) fn entry_expr(
        &mut self,
        nodes: &[crate::expr::Expr],
        base: usize,
        hash: u64,
        node: crate::expr::Expr,
        track: bool,
    ) -> Option<Entry> {
        if !self.slots.is_empty() {
            let mask = self.slots.len().checked_sub(1)?;
            let mut idx = hash_to_slot(hash, mask);
            let limit = self.slots.len().wrapping_shr(1);
            loop {
                let &id = self.slots.get(idx)?;
                if id == EMPTY_SLOT {
                    if nodes.len().saturating_sub(base) < limit {
                        return Some(Entry::Vacant(idx));
                    }
                    return self.grow_expr(nodes, base, hash, track);
                }
                let abs = usize::try_from(id).ok()?;
                if let Some(&known) = nodes.get(abs)
                    && known == node
                {
                    return Some(Entry::Occupied(id));
                }
                idx = idx.wrapping_add(1) & mask;
            }
        }
        self.grow_expr(nodes, base, hash, track)
    }

    #[cold]
    #[inline(never)]
    fn grow_expr(
        &mut self,
        nodes: &[crate::expr::Expr],
        base: usize,
        hash: u64,
        track: bool,
    ) -> Option<Entry> {
        let size = self.slots.len().checked_mul(2)?.max(INITIAL_CAPACITY);
        self.slots.clear();
        self.slots.resize(size, EMPTY_SLOT);
        self.touched.clear();
        let items = nodes.get(base..)?;
        let mask = size.checked_sub(1)?;
        for (i, item) in items.iter().enumerate() {
            let item_hash = hash_expr(*item);
            let mut idx = hash_to_slot(item_hash, mask);
            loop {
                let slot = self.slots.get_mut(idx)?;
                if *slot == EMPTY_SLOT {
                    *slot = u32::try_from(base.checked_add(i)?).ok()?;
                    if track {
                        self.touched.push(u32::try_from(idx).ok()?);
                    }
                    break;
                }
                idx = idx.wrapping_add(1) & mask;
            }
        }
        let mut idx = hash_to_slot(hash, mask);
        loop {
            let &id = self.slots.get(idx)?;
            if id == EMPTY_SLOT {
                return Some(Entry::Vacant(idx));
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    pub(crate) fn insert_existing_node(
        &mut self,
        nodes: &[crate::expr::Expr],
        hash: u64,
    ) -> Option<()> {
        let mask = if self.slots.is_empty() || nodes.len() >= self.slots.len().wrapping_shr(1) {
            let mut size = self.slots.len().checked_mul(2)?.max(INITIAL_CAPACITY);
            while nodes.len() >= size.wrapping_shr(1) {
                size = size.checked_mul(2)?;
            }
            self.slots.clear();
            self.slots.resize(size, EMPTY_SLOT);
            self.touched.clear();
            let mask = size.checked_sub(1)?;
            for (i, item) in nodes.iter().enumerate() {
                let id = u32::try_from(i).ok()?;
                let h = hash_expr(*item);
                let mut idx = hash_to_slot(h, mask);
                loop {
                    let slot = self.slots.get_mut(idx)?;
                    if *slot == EMPTY_SLOT {
                        *slot = id;
                        break;
                    }
                    idx = idx.wrapping_add(1) & mask;
                }
            }
            return Some(());
        } else {
            self.slots.len().checked_sub(1)?
        };
        let id = u32::try_from(nodes.len().checked_sub(1)?).ok()?;
        let mut idx = hash_to_slot(hash, mask);
        loop {
            let slot = self.slots.get_mut(idx)?;
            if *slot == EMPTY_SLOT {
                *slot = id;
                return Some(());
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    pub(crate) fn insert<T>(&mut self, slot: usize, items: &mut Vec<T>, value: T) -> Option<u32> {
        let id = u32::try_from(items.len()).ok()?;
        self.occupy(slot, id)?;
        items.push(value);
        Some(id)
    }

    #[inline(always)]
    pub(crate) fn occupy_tracked(&mut self, slot: usize, id: u32) -> Option<()> {
        let tracked = u32::try_from(slot).ok()?;
        self.occupy(slot, id)?;
        self.touched.push(tracked);
        Some(())
    }

    #[inline(always)]
    pub(crate) fn occupy(&mut self, slot: usize, id: u32) -> Option<()> {
        let dest = self.slots.get_mut(slot)?;
        if id == EMPTY_SLOT || *dest != EMPTY_SLOT {
            return None;
        }
        *dest = id;
        Some(())
    }
}

#[inline(always)]
pub fn pair_key(a: u32, b: u32) -> u64 {
    u64::from(a).wrapping_shl(32) | u64::from(b)
}

const CACHE_LIMIT: usize = 1 << 21;
const CACHE_MULT: u64 = 0x9e37_79b9_7f4a_7c15;


#[derive(Clone, Copy, Debug)]
struct CacheSlot {
    key: u64,
    value: u32,
    tag: u32,
}

impl CacheSlot {
    const EMPTY: Self = Self {
        key: 0,
        value: 0,
        tag: 0,
    };
}

#[derive(Clone, Debug)]
pub struct Cache {
    slots: Vec<CacheSlot>,
    len: usize,
    generation: u32,
}

impl Default for Cache {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            generation: 1,
        }
    }
}

impl Cache {
    pub(crate) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            generation: 1,
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<u32> {
        let len = self.slots.len();
        if len == 0 {
            return None;
        }
        let shift = 64_u32.wrapping_sub(len.trailing_zeros());
        let mask = len.wrapping_sub(1);
        let mut idx = usize::try_from(key.wrapping_mul(CACHE_MULT).wrapping_shr(shift))
            .unwrap_or(0);
        loop {
            let slot = self.slots.get(idx)?;
            if slot.tag != self.generation {
                return None;
            }
            if slot.key == key {
                return Some(slot.value);
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, key: u64, value: u32) {
        if self.len >= CACHE_LIMIT {
            self.clear();
        }
        if self.slots.is_empty() || self.len >= self.slots.len().wrapping_shr(1) {
            self.grow();
        }
        if self.store(key, value) {
            self.len = self.len.saturating_add(1);
        }
    }

    fn grow(&mut self) {
        let size = self.slots.len().saturating_mul(2).max(INITIAL_CAPACITY);
        let old = core::mem::replace(&mut self.slots, vec![CacheSlot::EMPTY; size]);
        let old_len = self.len;
        self.len = 0;
        for slot in old {
            if slot.tag == self.generation && self.store(slot.key, slot.value) {
                self.len = self.len.saturating_add(1);
            }
        }
        if self.len < old_len {
            self.len = old_len;
        }
    }

    #[inline(always)]
    fn store(&mut self, key: u64, value: u32) -> bool {
        let len = self.slots.len();
        if len == 0 {
            return false;
        }
        let shift = 64_u32.wrapping_sub(len.trailing_zeros());
        let mask = len.wrapping_sub(1);
        let mut idx = usize::try_from(key.wrapping_mul(CACHE_MULT).wrapping_shr(shift))
            .unwrap_or(0);
        loop {
            let Some(slot) = self.slots.get_mut(idx) else {
                return false;
            };
            if slot.tag != self.generation {
                *slot = CacheSlot {
                    key,
                    value,
                    tag: self.generation,
                };
                return true;
            }
            if slot.key == key {
                slot.value = value;
                return false;
            }
            idx = idx.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill(CacheSlot::EMPTY);
            self.generation = 1;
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
        }
        for (&key, &value) in &model {
            assert_eq!(cache.get(key), Some(value));
        }
    }
}
