use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{Found, Key, MOST, NEAR, NOTHING, START, Table, TinyTable, WIDE};
use crate::nbe::model::script::Random;
use crate::nbe::table::{Val, index};

type Held = (u32, Vec<u32>, Found);

struct Tagged {
    slots: BTreeMap<usize, Held>,
    size: usize,
    stored: usize,
    noted: Vec<usize>,
}

impl Tagged {
    const fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
        }
    }

    fn slot(&self, hash: u32) -> usize {
        index(hash) & self.size.wrapping_sub(1)
    }

    fn find(&self, key: &Key, width: usize) -> Found {
        self.slots
            .get(&self.slot(key.hash))
            .filter(|held| held.0 == key.hash && key.words.get(..width) == Some(&held.1))
            .map_or(NOTHING, |held| held.2)
    }

    fn forget(&mut self) {
        for slot in self.noted.drain(..) {
            self.slots.remove(&slot);
        }
    }

    fn store(&mut self, key: &Key, width: usize, found: Found, pending: bool) -> bool {
        let grow = self.stored >= self.size && self.size < MOST;
        let dropped = grow && !self.noted.is_empty();
        if grow {
            self.forget();
            self.size = self.size.saturating_mul(2).max(START);
            for (_, held) in core::mem::take(&mut self.slots) {
                self.slots.insert(self.slot(held.0), held);
            }
        }
        let slot = self.slot(key.hash);
        let words = key.words.get(..width).unwrap_or_default();
        let before = self.slots.get(&slot).cloned();
        let same = before
            .as_ref()
            .is_some_and(|held| held.0 == key.hash && held.1 == words);
        let evicted = before
            .as_ref()
            .is_some_and(|held| !same || held.2.displaced_by(found));
        let merged = before.filter(|_| same).map_or(found, |held| Found {
            value: found.value.some().unwrap_or(held.2.value),
            ty: found.ty.some().unwrap_or(held.2.ty),
        });
        self.stored = self.stored.saturating_add(usize::from(!same));
        self.slots.insert(slot, (key.hash, words.to_vec(), merged));
        if pending {
            self.noted.push(slot);
        }
        dropped || evicted
    }

    fn clear(&mut self) {
        *self = Self::new();
    }
}

fn keys(random: &mut Random, width: usize) -> Vec<Key> {
    let mut all = Vec::new();
    for id in 0..700_u32 {
        let mut key = Key {
            used: width,
            ..Key::EMPTY
        };
        for word in key.words.iter_mut().take(width) {
            *word = u32::try_from(random.below(3)).unwrap_or(0);
        }
        let low = u32::try_from(random.below(900)).unwrap_or(0);
        key.hash = low | (id & 7).wrapping_shl(24);
        all.push(key);
        let mut twin = key;
        if let Some(word) = twin.words.get_mut(random.below(width)) {
            *word ^= 1;
        }
        all.push(twin);
        twin.hash ^= 1 << 31;
        all.push(twin);
    }
    all
}

fn same(left: Found, right: Found) -> bool {
    (left.value, left.ty) == (right.value, right.ty)
}

fn replay<const N: usize>(seed: u64, pending: usize) -> (u32, u32, u32) {
    let mut random = Random::new(seed);
    let keys = keys(&mut random, N);
    let (mut table, mut model) = (Table::<N>::new(), Tagged::new());
    table.epoch = u32::MAX - 3;
    let (mut hits, mut evictions, mut wraps) = (0_u32, 0_u32, 0_u32);
    for step in 0..30_000_u32 {
        let Some(key) = keys.get(random.below(keys.len())) else {
            continue;
        };
        match random.below(3000) {
            0 => {
                let before = table.epoch;
                table.clear();
                model.clear();
                wraps = wraps.saturating_add(u32::from(table.epoch < before));
                assert!(table.epoch != 0);
                for key in &keys {
                    assert!(same(table.find(key), NOTHING), "cleared at {step}");
                }
            }
            1..=12 => {
                table.forget_noted();
                model.forget();
            }
            13..=1800 => {
                let found = Found {
                    value: Val(u32::try_from(random.below(4)).unwrap_or(0)),
                    ty: Val(u32::try_from(random.below(4)).unwrap_or(0)),
                };
                let pending = random.below(100) < pending;
                let evicted = table.store(key, found, pending);
                assert_eq!(evicted, model.store(key, N, found, pending), "{step}");
                evictions = evictions.saturating_add(u32::from(evicted));
            }
            _ => {
                let found = table.find(key);
                assert!(same(found, model.find(key, N)), "{step}");
                hits = hits.saturating_add(u32::from(!same(found, NOTHING)));
            }
        }
        assert_eq!((table.size, table.stored), (model.size, model.stored));
        if step % 512 == 0 {
            assert_eq!(table.held(), model.slots.len());
            for key in &keys {
                assert!(same(table.find(key), model.find(key, N)), "{step}");
            }
        }
    }
    (hits, evictions, wraps)
}

#[test]
fn one_probe_tables_keep_every_hit_and_eviction_of_tagged_tables() {
    for seed in 1..=4 {
        for pending in [0, 30, 100] {
            for (hits, evictions, wraps) in
                [replay::<NEAR>(seed, pending), replay::<WIDE>(seed, pending)]
            {
                assert!(hits > 100 && evictions > 100 && wraps == 1);
            }
        }
    }
}

#[test]
fn a_wrapped_epoch_never_revives_an_old_entry() {
    let found = Found {
        value: Val(7),
        ty: Val(9),
    };
    let (old, new) = (
        Key::EMPTY,
        Key {
            hash: 1,
            ..Key::EMPTY
        },
    );
    let mut tiny = TinyTable::new();
    let (mut near, mut wide) = (Table::<NEAR>::new(), Table::<WIDE>::new());
    for (round, key) in [old, new].iter().enumerate() {
        tiny.store(key, found, false);
        near.store(key, found, false);
        wide.store(key, found, false);
        for held in [tiny.find(key), near.find(key), wide.find(key)] {
            assert!(same(held, found));
        }
        if round == 1 {
            (tiny.epoch, near.epoch, wide.epoch) = (u32::MAX, u32::MAX, u32::MAX);
        }
        tiny.clear();
        near.clear();
        wide.clear();
        for key in [&old, &new] {
            for gone in [tiny.find(key), near.find(key), wide.find(key)] {
                assert!(same(gone, NOTHING), "{round}");
            }
        }
    }
    assert_eq!((tiny.epoch, near.epoch, wide.epoch), (1, 1, 1));
}

#[test]
fn tables_without_entries_answer_nothing_for_every_hash() {
    let (tiny, near, wide) = (TinyTable::new(), Table::<NEAR>::new(), Table::<WIDE>::new());
    for hash in [0, 1, 255, 1 << 31, u32::MAX] {
        let key = Key { hash, ..Key::EMPTY };
        for found in [tiny.find(&key), near.find(&key), wide.find(&key)] {
            assert!(same(found, NOTHING));
        }
    }
}
