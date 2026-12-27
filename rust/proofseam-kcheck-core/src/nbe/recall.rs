use alloc::vec;
use alloc::vec::Vec;

use super::table::{Memo, Paged, Val, hash1, index, pair, split};
use super::term::TermId;

#[derive(Clone, Debug, Default)]
pub(super) struct Fixed {
    base: Paged,
    scratch: Vec<u32>,
    noted: Option<Vec<TermId>>,
}

impl Fixed {
    pub(super) fn fit(&mut self, terms: usize) {
        self.base.fit(terms);
        self.scratch.clear();
        self.noted = None;
    }

    pub(super) fn begin_speculative(&mut self) {
        self.noted = Some(Vec::new());
    }

    pub(super) fn commit_speculative(&mut self) {
        self.noted = None;
    }

    pub(super) fn rollback_speculative(&mut self) {
        let Some(noted) = self.noted.take() else {
            return;
        };
        for term in noted {
            self.set(term, Val::NONE);
        }
    }

    #[inline]
    pub(super) fn get(&self, term: TermId) -> Val {
        if let Some(known) = self.base.get(index(term.0)) {
            return Val(known);
        }
        self.outside(term)
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, term: TermId) -> Val {
        let known = term.scratch_index().and_then(|at| self.scratch.get(at));
        Val(known.copied().unwrap_or(0))
    }

    pub(super) fn set(&mut self, term: TermId, value: Val) {
        let Some(at) = term.scratch_index() else {
            if let Some(noted) = &mut self.noted
                && self.base.get(index(term.0)).is_none_or(|v| v == 0)
                && value.0 != 0
            {
                noted.push(term);
            }
            self.base.set(index(term.0), value.0);
            return;
        };
        if self.scratch.len() <= at {
            self.scratch.resize(at.saturating_add(1), 0);
        }
        if let Some(slot) = self.scratch.get_mut(at) {
            if let Some(noted) = &mut self.noted
                && *slot == 0
                && value.0 != 0
            {
                noted.push(term);
            }
            *slot = value.0;
        }
    }

    pub(super) fn clear(&mut self) {
        self.base.clear();
        self.scratch.clear();
        self.noted = None;
    }
}

const QUOTE_START: usize = 1 << 6;

const START: usize = 1 << 8;
const MOST: usize = 1 << 18;
const TINY: usize = 4;
const TINY_START: usize = 1 << 10;
const TINY_PROMOTE: usize = 1 << 12;
const TINY_CAP: usize = 1 << 14;
const NEAR: usize = 8;
pub const WIDE: usize = 16;

#[derive(Clone, Copy, Debug)]
pub struct Key {
    pub words: [u32; WIDE],
    pub hash: u32,
    pub used: usize,
    pub cell: Val,
}

impl Key {
    pub const EMPTY: Self = Self {
        words: [0; WIDE],
        hash: 0,
        used: 0,
        cell: Val::NONE,
    };
}

#[derive(Clone, Copy, Debug)]
pub struct Found {
    pub value: Val,
    pub ty: Val,
}

pub const NOTHING: Found = Found {
    value: Val::NONE,
    ty: Val::NONE,
};

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Entry<const N: usize> {
    epoch: u32,
    hash: u32,
    found: Found,
    key: [u32; N],
}

#[derive(Clone, Copy, Debug)]
#[repr(C, align(32))]
struct TinyEntry {
    epoch: u32,
    hash: u32,
    found: Found,
    key: [u32; TINY],
}

impl TinyEntry {
    const EMPTY: Self = Self {
        epoch: 0,
        hash: 0,
        found: NOTHING,
        key: [0; TINY],
    };
}

const _: () = assert!(core::mem::size_of::<TinyEntry>() == 32);
const _: () = assert!(core::mem::size_of::<Entry<NEAR>>() == 48);
const _: () = assert!(core::mem::size_of::<Entry<WIDE>>() == 80);

#[derive(Clone, Copy, Debug)]
struct QuoteSlot {
    key: u64,
    value: u32,
    stamp: u32,
}

impl QuoteSlot {
    const EMPTY: Self = Self {
        key: 0,
        value: 0,
        stamp: 0,
    };
}

#[derive(Clone, Debug)]
pub(super) struct QuoteMap {
    slots: Vec<QuoteSlot>,
    len: usize,
    limit: usize,
    pub(super) stamp: u32,
}

impl QuoteMap {
    pub(super) const fn new(limit: usize) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit,
            stamp: 1,
        }
    }

    pub(super) fn begin(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(QuoteSlot::EMPTY);
            self.stamp = 1;
        }
    }

    pub(super) fn clear(&mut self) {
        self.begin();
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.stamp == self.stamp)
            .count()
    }

    #[inline]
    pub(super) fn find(&self, term: TermId, place: u32) -> Option<TermId> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len().wrapping_sub(1);
        let key = pair(place, term.0);
        let mut at = index(hash1(key)) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.key == key {
                return Some(TermId(slot.value));
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub(super) fn note(&mut self, term: TermId, place: u32, result: TermId) {
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        let key = pair(place, term.0);
        if place_slot(&mut self.slots, self.stamp, key, result.0) {
            self.len = self.len.saturating_add(1);
        }
    }

    #[cold]
    fn grow(&mut self) {
        if self.len >= self.limit && !self.slots.is_empty() {
            self.begin();
            return;
        }
        let size = self.slots.len().wrapping_mul(2).max(QUOTE_START);
        let old = core::mem::replace(&mut self.slots, vec![QuoteSlot::EMPTY; size]);
        for slot in old {
            if slot.stamp == self.stamp {
                place_slot(&mut self.slots, self.stamp, slot.key, slot.value);
            }
        }
    }
}

fn place_slot(slots: &mut [QuoteSlot], stamp: u32, key: u64, value: u32) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.stamp != stamp || slot.key == key {
            let fresh = slot.stamp != stamp;
            *slot = QuoteSlot { key, value, stamp };
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}

#[derive(Clone, Debug)]
struct TinyTable {
    entries: Vec<TinyEntry>,
    size: usize,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl TinyTable {
    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        if self.size == 0 {
            return NOTHING;
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<TINY>()) {
            (Some(entry), Some(words))
                if entry.epoch == self.epoch && entry.hash == key.hash && entry.key == *words =>
            {
                entry.found
            }
            _ => NOTHING,
        }
    }

    #[inline]
    fn collides(&self, key: &Key) -> bool {
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<TINY>()) {
            (Some(entry), Some(words)) => {
                entry.epoch == self.epoch && (entry.hash != key.hash || entry.key != *words)
            }
            _ => false,
        }
    }

    #[inline]
    fn store(&mut self, key: &Key, found: Found, pending: bool) {
        if self.size < TINY_CAP && (self.stored >= self.size || self.collides(key)) {
            self.grow_for(key);
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        let (Some(entry), Some(words)) =
            (self.entries.get_mut(slot), key.words.first_chunk::<TINY>())
        else {
            return;
        };
        if entry.epoch == self.epoch && entry.hash == key.hash && entry.key == *words {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *entry = TinyEntry {
                epoch: self.epoch,
                hash: key.hash,
                found,
                key: *words,
            };
            self.stored = self.stored.saturating_add(1);
        }
        if pending && let Ok(slot) = u32::try_from(slot) {
            self.noted.push(slot);
        }
    }

    #[cold]
    fn grow_for(&mut self, key: &Key) {
        while self.size < TINY_CAP && (self.stored >= self.size || self.collides(key)) {
            self.grow();
        }
    }

    #[cold]
    fn grow(&mut self) {
        let old = self.size;
        let next = if old == 0 {
            TINY_START
        } else if old >= TINY_PROMOTE {
            TINY_CAP
        } else {
            old.wrapping_mul(4).min(TINY_CAP)
        };
        self.size = next;
        if self.entries.len() < self.size {
            self.entries.resize(self.size, TinyEntry::EMPTY);
        }
        let mask = self.size.wrapping_sub(1);
        let epoch = self.epoch;
        let entries = self.entries.as_slice();
        self.noted.retain_mut(|slot| {
            let Some(entry) = entries.get(index(*slot)) else {
                return false;
            };
            if entry.epoch != epoch {
                return false;
            }
            let Ok(mapped) = u32::try_from(index(entry.hash) & mask) else {
                return false;
            };
            *slot = mapped;
            true
        });
        for at in 0..old {
            let Some((found_epoch, hash)) = self.entries.get(at).map(|own| (own.epoch, own.hash))
            else {
                continue;
            };
            if found_epoch == epoch {
                let slot = index(hash) & mask;
                if slot != at {
                    self.entries.swap(at, slot);
                }
            }
        }
    }

    #[cfg(test)]
    fn held(&self) -> usize {
        self.entries
            .iter()
            .filter(|own| own.epoch == self.epoch)
            .count()
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.entries.get_mut(index(slot)) {
                entry.epoch = 0;
            }
        }
    }

    fn clear(&mut self) {
        self.noted.clear();
        if self.stored == 0 {
            return;
        }
        self.stored = 0;
        self.size = 0;
        if let Some(next) = self.epoch.checked_add(1) {
            self.epoch = next;
        } else {
            self.entries.fill(TinyEntry::EMPTY);
            self.epoch = 1;
        }
    }
}

#[derive(Clone, Debug)]
struct Table<const N: usize> {
    entries: Vec<Entry<N>>,
    size: usize,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl<const N: usize> Table<N> {
    const EMPTY: Entry<N> = Entry {
        epoch: 0,
        hash: 0,
        found: NOTHING,
        key: [0; N],
    };

    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        if self.size == 0 {
            return NOTHING;
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<N>()) {
            (Some(entry), Some(words))
                if entry.epoch == self.epoch && entry.hash == key.hash && entry.key == *words =>
            {
                entry.found
            }
            _ => NOTHING,
        }
    }

    #[inline]
    fn store(&mut self, key: &Key, found: Found, pending: bool) {
        if self.stored >= self.size && self.size < MOST {
            self.grow();
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        let (Some(entry), Some(words)) = (self.entries.get_mut(slot), key.words.first_chunk::<N>())
        else {
            return;
        };
        if entry.epoch == self.epoch && entry.hash == key.hash && entry.key == *words {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *entry = Entry {
                epoch: self.epoch,
                hash: key.hash,
                found,
                key: *words,
            };
            self.stored = self.stored.saturating_add(1);
        }
        if pending && let Ok(slot) = u32::try_from(slot) {
            self.noted.push(slot);
        }
    }

    #[cold]
    fn grow(&mut self) {
        self.forget_noted();
        let old = self.size;
        self.size = old.wrapping_mul(2).max(START);
        if self.entries.len() < self.size {
            self.entries.resize(self.size, Self::EMPTY);
        }
        let mask = self.size.wrapping_sub(1);
        for at in 0..old {
            let Some((epoch, hash)) = self.entries.get(at).map(|own| (own.epoch, own.hash)) else {
                continue;
            };
            if epoch == self.epoch {
                let slot = index(hash) & mask;
                if slot != at {
                    self.entries.swap(at, slot);
                }
            }
        }
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.entries.get_mut(index(slot)) {
                entry.epoch = 0;
            }
        }
    }

    fn clear(&mut self) {
        self.noted.clear();
        if self.stored == 0 {
            return;
        }
        self.stored = 0;
        self.size = 0;
        if let Some(next) = self.epoch.checked_add(1) {
            self.epoch = next;
        } else {
            self.entries.fill(Self::EMPTY);
            self.epoch = 1;
        }
    }
}

#[derive(Clone, Debug)]
pub struct Recall {
    tiny: TinyTable,
    near: Table<NEAR>,
    wide: Table<WIDE>,
    soft_tiny: TinyTable,
    soft_near: Table<NEAR>,
    soft_wide: Table<WIDE>,
    cells: Memo,
    noted: Vec<u64>,
}

impl Default for Recall {
    fn default() -> Self {
        Self::new()
    }
}

impl Recall {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tiny: TinyTable::new(),
            near: Table::new(),
            wide: Table::new(),
            soft_tiny: TinyTable::new(),
            soft_near: Table::new(),
            soft_wide: Table::new(),
            cells: Memo::new(MOST, true),
            noted: Vec::new(),
        }
    }

    #[must_use]
    #[inline]
    pub fn find(&self, key: &Key) -> Found {
        if key.used == 0 {
            self.find_cell(key.cell)
        } else if key.used <= TINY {
            self.tiny.find(key)
        } else if key.used <= NEAR {
            self.near.find(key)
        } else {
            self.wide.find(key)
        }
    }

    fn find_cell(&self, at: Val) -> Found {
        self.cells.get(u64::from(at.0)).map_or(NOTHING, |known| {
            let (value, ty) = split(known);
            Found {
                value: Val(value),
                ty: Val(ty),
            }
        })
    }

    #[must_use]
    #[inline]
    pub fn find_soft(&self, key: &Key) -> Val {
        let soft = if key.used == 0 {
            NOTHING
        } else if key.used <= TINY {
            self.soft_tiny.find(key)
        } else if key.used <= NEAR {
            self.soft_near.find(key)
        } else {
            self.soft_wide.find(key)
        };
        if soft.value == Val::NONE {
            self.find(key).value
        } else {
            soft.value
        }
    }

    #[inline]
    pub fn store_soft(&mut self, key: &Key, value: Val, pending: bool) {
        if key.used == 0 || value == Val::NONE {
            return;
        }
        let found = Found {
            value,
            ty: Val::NONE,
        };
        if key.used <= TINY {
            self.soft_tiny.store(key, found, pending);
        } else if key.used <= NEAR {
            self.soft_near.store(key, found, pending);
        } else {
            self.soft_wide.store(key, found, pending);
        }
    }

    #[inline]
    pub fn store(&mut self, key: &Key, found: Found, pending: bool) {
        if key.used == 0 {
            self.store_cell(key.cell, found, pending);
        } else if key.used <= TINY {
            self.tiny.store(key, found, pending);
        } else if key.used <= NEAR {
            self.near.store(key, found, pending);
        } else {
            self.wide.store(key, found, pending);
        }
    }

    fn store_cell(&mut self, at: Val, found: Found, pending: bool) {
        let old = self.find_cell(at);
        let value = found.value.some().unwrap_or(old.value);
        let ty = found.ty.some().unwrap_or(old.ty);
        let at = u64::from(at.0);
        self.cells.set(at, pair(value.0, ty.0));
        if pending {
            self.noted.push(at);
        }
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        let tiny = self.tiny.held().saturating_add(self.soft_tiny.held());
        let near = self
            .near
            .entries
            .iter()
            .filter(|own| own.epoch == self.near.epoch);
        let soft_near = self
            .soft_near
            .entries
            .iter()
            .filter(|own| own.epoch == self.soft_near.epoch);
        let wide = self
            .wide
            .entries
            .iter()
            .filter(|own| own.epoch == self.wide.epoch);
        let soft_wide = self
            .soft_wide
            .entries
            .iter()
            .filter(|own| own.epoch == self.soft_wide.epoch);
        let tables = tiny
            .saturating_add(near.count())
            .saturating_add(soft_near.count())
            .saturating_add(wide.count())
            .saturating_add(soft_wide.count());
        tables.saturating_add(self.cells.held())
    }

    pub fn forget_noted(&mut self) {
        self.tiny.forget_noted();
        self.near.forget_noted();
        self.wide.forget_noted();
        self.soft_tiny.forget_noted();
        self.soft_near.forget_noted();
        self.soft_wide.forget_noted();
        for at in self.noted.drain(..) {
            self.cells.set(at, 0);
        }
    }

    pub fn keep_noted(&mut self) {
        self.tiny.noted.clear();
        self.near.noted.clear();
        self.wide.noted.clear();
        self.soft_tiny.noted.clear();
        self.soft_near.noted.clear();
        self.soft_wide.noted.clear();
        self.noted.clear();
    }

    pub fn clear(&mut self) {
        self.tiny.clear();
        self.near.clear();
        self.wide.clear();
        self.soft_tiny.clear();
        self.soft_near.clear();
        self.soft_wide.clear();
        self.cells.clear();
        self.noted.clear();
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{Found, Key, NEAR, NOTHING, Recall, TINY, WIDE};
    use crate::nbe::table::{Val, hash1, pair};

    fn make_key(used: usize, id: u32, seed: u32) -> Key {
        let mut words = [0_u32; WIDE];
        for (at, word) in words.iter_mut().take(used).enumerate() {
            let offset = u32::try_from(at).unwrap_or(0);
            *word = id.wrapping_mul(31).wrapping_add(offset).wrapping_add(1);
        }
        let hash = hash1(pair(id.wrapping_add(1), seed.wrapping_add(1)));
        Key {
            words,
            hash,
            used,
            cell: Val(id.wrapping_add(1)),
        }
    }

    fn assert_all_absent(recall: &Recall, keys: &[(usize, u32, Key)], round: u32) {
        assert_eq!(recall.held(), 0, "round {round}");
        for (_, _, key) in keys {
            let got = recall.find(key);
            assert_eq!((got.value, got.ty), (NOTHING.value, NOTHING.ty));
        }
    }

    fn verify_model(
        recall: &Recall,
        model: &BTreeMap<(usize, u32), Found>,
        keys: &[(usize, u32, Key)],
        round: u32,
    ) {
        for &(used, id, ref key) in keys {
            let got = recall.find(key);
            match model.get(&(used, id)) {
                Some(expected) => {
                    if got.value != Val::NONE {
                        assert_eq!(
                            got.value, expected.value,
                            "round {round} used {used} id {id}"
                        );
                    }
                    if got.ty != Val::NONE {
                        assert_eq!(got.ty, expected.ty, "round {round} used {used} id {id}");
                    }
                }
                None => {
                    assert_eq!(
                        (got.value, got.ty),
                        (NOTHING.value, NOTHING.ty),
                        "stale leak round {round} used {used} id {id}"
                    );
                }
            }
        }
    }

    fn run_round(
        recall: &mut Recall,
        model: &mut BTreeMap<(usize, u32), Found>,
        state: &mut u64,
        round: u32,
        count: u32,
    ) {
        let mut next = || -> u32 {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            u32::try_from(*state & u64::from(u32::MAX)).unwrap_or(0)
        };
        for step in 0..count {
            let used = match next() & 3 {
                0 => 0,
                1 => TINY,
                2 => NEAR,
                _ => WIDE,
            };
            let id = next() & 0x3ff;
            let key = make_key(used, id, 0);
            let pending = next().trailing_zeros() >= 3;
            let val = if next().trailing_zeros() >= 2 {
                Val::NONE
            } else {
                Val(round
                    .saturating_mul(10_000)
                    .saturating_add(step)
                    .saturating_add(1))
            };
            let ty = if (next() & 3) == 1 {
                Val::NONE
            } else {
                Val(round
                    .saturating_mul(10_000)
                    .saturating_add(step)
                    .saturating_add(500_000))
            };
            let entry = Found { value: val, ty };
            recall.store(&key, entry, pending);
            if !pending {
                let prev = model.get(&(used, id)).copied().unwrap_or(NOTHING);
                let merged = Found {
                    value: entry.value.some().unwrap_or(prev.value),
                    ty: entry.ty.some().unwrap_or(prev.ty),
                };
                model.insert((used, id), merged);
            }
            if pending && (next() & 1) == 0 {
                recall.forget_noted();
                model.remove(&(used, id));
            }
        }
        recall.forget_noted();
    }

    #[test]
    fn recall_epoch_wraparound_and_resets_never_leak_stale_entries() {
        let mut recall = Recall::new();
        let mut model: BTreeMap<(usize, u32), Found> = BTreeMap::new();
        let mut all_keys: Vec<(usize, u32, Key)> = Vec::new();
        let mut state = 0x517c_c1b7_2722_0a95_u64;

        for used in [0_usize, 3, TINY, NEAR, NEAR.saturating_add(1), WIDE] {
            for id in 0..64_u32 {
                let key = make_key(used, id, 0);
                let found = Found {
                    value: Val(id.saturating_add(10)),
                    ty: Val(id.saturating_add(1000)),
                };
                recall.store(&key, found, false);
                all_keys.push((used, id, key));
            }
        }
        assert!(recall.held() > 0);
        recall.clear();
        assert_all_absent(&recall, &all_keys, 0);

        recall.tiny.epoch = u32::MAX.wrapping_sub(2);
        recall.near.epoch = u32::MAX.wrapping_sub(2);
        recall.wide.epoch = u32::MAX.wrapping_sub(2);

        for round in 0..10_u32 {
            let empty_round = round == 4 || round == 7;
            if !empty_round {
                let count = if round == 2 || round == 5 {
                    1_200_u32
                } else {
                    120_u32
                };
                run_round(&mut recall, &mut model, &mut state, round, count);
                verify_model(&recall, &model, &all_keys, round);
            }
            recall.clear();
            model.clear();
            assert_all_absent(&recall, &all_keys, round);
        }
        assert!(recall.tiny.epoch >= 1 && recall.tiny.epoch < 16);
        assert!(recall.near.epoch >= 1 && recall.near.epoch < 16);
        assert!(recall.wide.epoch >= 1 && recall.wide.epoch < 16);
    }

    #[test]
    fn a_cleared_recall_answers_like_a_new_one_whatever_it_held() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state >> 32).unwrap_or(0)
        };
        let mut used = Recall::new();
        let mut lost = 0;
        for held in [0, 900, 1_100, 5_000, 40, 20_000, 3_000] {
            for _ in 0..held {
                let size = match next() % 3 {
                    0 => TINY,
                    1 => NEAR,
                    _ => WIDE,
                };
                let key = make_key(size, next(), 0);
                let found = Found {
                    value: Val(next() | 1),
                    ty: Val::NONE,
                };
                used.store(&key, found, next().trailing_zeros() >= 3);
            }
            used.clear();
            let mut fresh = Recall::new();
            for at in 0..6_000 {
                let size = match next() % 3 {
                    0 => TINY,
                    1 => NEAR,
                    _ => WIDE,
                };
                let key = make_key(size, next() & 0xfff, 0);
                let found = [&used, &fresh].map(|recall| {
                    let found = recall.find(&key);
                    (found.value, found.ty)
                });
                assert_eq!(found[0], found[1], "{held} {at}");
                let kept = Found {
                    value: Val(at + 1),
                    ty: Val::NONE,
                };
                let pending = next().trailing_zeros() >= 6;
                for recall in [&mut used, &mut fresh] {
                    recall.store(&key, kept, pending);
                    if pending && at.trailing_zeros() >= 2 {
                        recall.forget_noted();
                    }
                }
            }
            lost += 12_000 - u32::try_from(fresh.held()).unwrap_or(0);
        }
        assert!(lost > 0);
    }

    #[test]
    fn tiny_table_promotes_lazily_and_matches_model_across_growth_and_wrap() {
        use super::{TINY_CAP, TINY_START, TinyTable};

        let mut table = TinyTable::new();
        assert_eq!(table.entries.len(), 0);
        let probe = make_key(TINY, 1, 0);
        assert_eq!(
            (table.find(&probe).value, table.find(&probe).ty),
            (Val::NONE, Val::NONE)
        );
        assert_eq!(table.entries.len(), 0);

        table.store(
            &probe,
            Found {
                value: Val(42),
                ty: Val(99),
            },
            false,
        );
        assert_eq!(table.size, TINY_START);
        assert_eq!(table.entries.len(), TINY_START);
        assert_eq!(table.find(&probe).value, Val(42));
        assert_eq!(table.find(&probe).ty, Val(99));

        let mut model: BTreeMap<u32, Found> = BTreeMap::new();
        model.insert(
            1,
            Found {
                value: Val(42),
                ty: Val(99),
            },
        );
        let mut state = 0xd6e8_feb8_6659_fd93_u64;
        let mut saw_full = false;
        for step in 2_u32..8_000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = make_key(TINY, step, 0);
            let pending = state.trailing_zeros() >= 3;
            let entry = Found {
                value: Val(step.saturating_add(10)),
                ty: Val(step.saturating_add(10_000)),
            };
            table.store(&key, entry, pending);
            if pending {
                assert_eq!(table.find(&key).value, entry.value);
                if (state & 16) == 0 {
                    table.forget_noted();
                }
            } else {
                model.insert(step, entry);
            }
            if table.size == TINY_CAP && table.entries.len() == TINY_CAP {
                saw_full = true;
            }
        }
        assert!(saw_full);
        table.forget_noted();
        for (&id, &expected) in &model {
            let key = make_key(TINY, id, 0);
            let got = table.find(&key);
            if got.value != Val::NONE {
                assert_eq!(got.value, expected.value);
            }
            if got.ty != Val::NONE {
                assert_eq!(got.ty, expected.ty);
            }
        }
        table.epoch = u32::MAX.wrapping_sub(1);
        for round in 0..5_u32 {
            table.clear();
            assert_eq!(table.size, 0);
            assert_eq!(table.held(), 0);
            let key = make_key(TINY, round.saturating_add(1), 0);
            assert_eq!(table.find(&key).value, Val::NONE);
            table.store(
                &key,
                Found {
                    value: Val(round.saturating_add(500)),
                    ty: Val::NONE,
                },
                false,
            );
            assert_eq!(table.size, TINY_START);
            assert_eq!(table.find(&key).value, Val(round.saturating_add(500)));
        }
        assert!(table.epoch >= 1 && table.epoch < 16);
    }
}
