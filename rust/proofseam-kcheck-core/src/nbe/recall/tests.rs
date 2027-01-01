use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{Found, Key, NEAR, NOTHING, Recall, TINY, WIDE};
use crate::nbe::table::{Val, hash1, pair};
use crate::nbe::term::TermId;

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

fn next_u32(state: &mut u64) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    u32::try_from(*state >> 32).unwrap_or(0)
}

fn run_round(
    recall: &mut Recall,
    model: &mut BTreeMap<(usize, u32), Found>,
    state: &mut u64,
    round: u32,
    count: u32,
) {
    let mut next = || next_u32(state);
    for step in 0..count {
        let used = [0, TINY, NEAR, WIDE]
            .get(usize::try_from(next() & 3).unwrap_or(0))
            .copied()
            .unwrap_or(WIDE);
        let id = next() & 0x3ff;
        let key = make_key(used, id, 0);
        let pending = next().trailing_zeros() >= 3;
        let base = round.saturating_mul(10_000).saturating_add(step);
        let val = if next().trailing_zeros() >= 2 {
            Val::NONE
        } else {
            Val(base.saturating_add(1))
        };
        let ty = if (next() & 3) == 1 {
            Val::NONE
        } else {
            Val(base.saturating_add(500_000))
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
    let mut next = || next_u32(&mut state);
    let mut used = Recall::new();
    let mut lost = 0;
    let pick_size = |r: u32| {
        [TINY, NEAR, WIDE]
            .get(usize::try_from(r % 3).unwrap_or(0))
            .copied()
            .unwrap_or(WIDE)
    };
    for held in [0, 900, 1_100, 5_000, 40, 20_000, 3_000] {
        for _ in 0..held {
            let key = make_key(pick_size(next()), next(), 0);
            let found = Found {
                value: Val(next() | 1),
                ty: Val::NONE,
            };
            used.store(&key, found, next().trailing_zeros() >= 3);
        }
        used.clear();
        let mut fresh = Recall::new();
        for at in 0..6_000 {
            let key = make_key(pick_size(next()), next() & 0xfff, 0);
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
    let empty = table.find(&probe);
    assert_eq!(
        (empty.value, empty.ty, table.entries.len()),
        (Val::NONE, Val::NONE, 0)
    );
    let seed = Found {
        value: Val(42),
        ty: Val(99),
    };
    table.store(&probe, seed, false);
    let hit = table.find(&probe);
    assert_eq!((table.size, table.entries.len()), (TINY_START, TINY_START));
    assert_eq!((hit.value, hit.ty), (Val(42), Val(99)));
    let mut model: BTreeMap<u32, Found> = BTreeMap::from([(1, seed)]);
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

fn quote_probe(map: &super::QuoteMap, key: u64) -> Option<TermId> {
    let len = map.slots.len();
    let mask = len.wrapping_sub(1);
    let home = super::index(hash1(key)) & mask;
    for offset in 0..len.min(super::MAX_QUOTE_PROBE) {
        let cur = map.slots.get(home.wrapping_add(offset) & mask)?;
        if cur.stamp != map.stamp {
            return None;
        }
        if cur.key == key {
            return Some(TermId(cur.value));
        }
    }
    None
}

fn verify_quote_map_invariants(map: &super::QuoteMap, model: &BTreeMap<(u32, u32), TermId>) {
    use super::{MAX_QUOTE_CAP, QUOTE_START};
    use alloc::collections::BTreeSet;

    let len = map.slots.len();
    if len == 0 {
        assert_eq!((map.len, map.held()), (0, 0));
        return;
    }
    assert!((QUOTE_START..=MAX_QUOTE_CAP).contains(&len) && len.is_power_of_two());
    let live = map.held();
    assert!(map.len == live && live <= len);
    let mut seen = BTreeSet::new();
    for slot in &map.slots {
        if slot.stamp != map.stamp {
            continue;
        }
        assert!(seen.insert(slot.key), "duplicate key in QuoteMap");
        assert_eq!(quote_probe(map, slot.key), Some(TermId(slot.value)));
    }
    for (&(term, place), &expected) in model {
        let got = map.find(TermId(term), place);
        assert_eq!(got, quote_probe(map, pair(place, term)));
        if let Some(found) = got {
            assert_eq!(found, expected);
        }
    }
}

#[test]
fn quote_map_cap_single_slot_eviction_preserves_probe_invariants_and_shrinks() {
    use super::{MAX_QUOTE_CAP, QUOTE_MOST_KEPT, QuoteMap};

    let mut zero = QuoteMap::new(0);
    zero.note(TermId(1), 1, TermId(2));
    assert_eq!(zero.size(), 0);
    assert_eq!(zero.held(), 0);
    assert_eq!(zero.find(TermId(1), 1), None);

    let mut max_clamped = QuoteMap::new(usize::MAX);
    assert_eq!(max_clamped.limit, MAX_QUOTE_CAP);
    max_clamped.note(TermId(7), 1, TermId(11));
    assert_eq!(max_clamped.find(TermId(7), 1), Some(TermId(11)));
    max_clamped.clear();
    assert_eq!(max_clamped.held(), 0);

    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = || next_u32(&mut state);

    for limit in [1_usize, 2, 17, 64, 128, 300] {
        let mut map = QuoteMap::new(limit);
        let mut model: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
        let total = limit.saturating_mul(6).saturating_add(120);
        let mut prev_held = 0_usize;
        for step in 0..total {
            let id = if step.trailing_zeros() >= 2 && !model.is_empty() {
                let pick = step % model.len();
                model.keys().nth(pick).map_or(0, |&(t, _)| t)
            } else {
                next() & 0x7ff
            };
            let place = (next() & 3).saturating_add(1);
            let val = TermId(u32::try_from(step.saturating_add(1)).unwrap_or(1));
            map.note(TermId(id), place, val);
            model.insert((id, place), val);
            let held = map.held();
            assert!(held >= prev_held, "limit={limit} step={step} wiped table");
            prev_held = held;
            if step.trailing_zeros() >= 5 {
                verify_quote_map_invariants(&map, &model);
            }
        }
        verify_quote_map_invariants(&map, &model);
        if limit == 64 || limit == 128 {
            assert_eq!(map.size(), limit);
            assert_eq!(map.held(), limit);
        }
        assert_eq!(map.find(TermId(u32::MAX), u32::MAX), None);
        map.clear();
        assert_eq!(map.held(), 0);
        assert!(map.size() > 0 && map.size() <= QUOTE_MOST_KEPT);
    }

    verify_collision_ring_at_cap_64();

    let mut shrink_map = QuoteMap::new(QUOTE_MOST_KEPT.saturating_mul(2));
    let over = u32::try_from(QUOTE_MOST_KEPT.saturating_add(16)).unwrap_or(0);
    for id in 0..over {
        shrink_map.note(TermId(id), 1, TermId(id.saturating_add(1)));
    }
    assert!(shrink_map.size() > QUOTE_MOST_KEPT);
    shrink_map.begin();
    assert_eq!(shrink_map.held(), 0);
    assert!(shrink_map.size() > QUOTE_MOST_KEPT);
    shrink_map.clear();
    assert_eq!((shrink_map.held(), shrink_map.size()), (0, 0));
    let mut kept_map = QuoteMap::new(QUOTE_MOST_KEPT);
    for id in 0..1_024_u32 {
        kept_map.note(TermId(id), 1, TermId(id.saturating_add(1)));
    }
    let kept_size = kept_map.size();
    assert!(kept_size > 0 && kept_size <= QUOTE_MOST_KEPT);
    kept_map.clear();
    assert_eq!((kept_map.held(), kept_map.size()), (0, kept_size));
}

fn verify_collision_ring_at_cap_64() {
    use super::QuoteMap;

    let mut collide = QuoteMap::new(64);
    let mut cmodel: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
    let target_home = 7_usize;
    let mut same_home: Vec<(u32, u32)> = Vec::new();
    for cand in 1_u32..5_000 {
        let key = pair(1, cand);
        if super::index(hash1(key)) & 63 == target_home {
            same_home.push((cand, 1));
            if same_home.len() == 20 {
                break;
            }
        }
    }
    assert!(same_home.len() >= 16);
    let mut filler = 10_000_u32;
    while collide.held() < 64 {
        let key = pair(2, filler);
        if super::index(hash1(key)) & 63 != target_home || collide.held() >= 48 {
            let val = TermId(filler);
            collide.note(TermId(filler), 2, val);
            cmodel.insert((filler, 2), val);
        }
        filler = filler.saturating_add(1);
    }
    assert_eq!(collide.size(), 64);
    assert_eq!(collide.held(), 64);
    let first_home = same_home.first().copied().unwrap_or((0, 1));
    collide.note(TermId(first_home.0), first_home.1, TermId(900_001));
    cmodel.insert(first_home, TermId(900_001));
    assert_eq!(
        collide.find(TermId(first_home.0), first_home.1),
        Some(TermId(900_001))
    );
    for (idx, &(term, place)) in same_home.iter().enumerate().skip(1) {
        let val = TermId(900_100_u32.saturating_add(u32::try_from(idx).unwrap_or(0)));
        collide.note(TermId(term), place, val);
        cmodel.insert((term, place), val);
        assert_eq!((collide.size(), collide.held()), (64, 64));
        assert_eq!(collide.find(TermId(term), place), Some(val));
        verify_quote_map_invariants(&collide, &cmodel);
    }
}

#[test]
fn quote_map_accepts_empty_home_inserts_at_75_percent_and_3m_boundary() {
    use super::QuoteMap;

    let mut map = QuoteMap::new(128);
    let mut model: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
    let mut id = 1_u32;
    while map.held() < 96 {
        let val = TermId(id.saturating_add(10_000));
        map.note(TermId(id), 1, val);
        model.insert((id, 1), val);
        id = id.saturating_add(1);
    }
    assert_eq!((map.size(), map.held()), (128, 96));
    let mut empty_home_inserted = 0_usize;
    while map.held() < 128 && id < 20_000 {
        let home = super::index(hash1(pair(1, id))) & 127;
        let was_empty = map.slots.get(home).is_some_and(|s| s.stamp != map.stamp);
        let before = map.held();
        let val = TermId(id.saturating_add(10_000));
        map.note(TermId(id), 1, val);
        model.insert((id, 1), val);
        if was_empty {
            assert_eq!(
                (map.held(), map.find(TermId(id), 1)),
                (before.saturating_add(1), Some(val))
            );
            empty_home_inserted = empty_home_inserted.saturating_add(1);
        }
        id = id.saturating_add(1);
    }
    assert!(empty_home_inserted > 0 && map.size() == 128 && map.held() == 128);
    verify_quote_map_invariants(&map, &model);
    let mut big = QuoteMap::new(1 << 22);
    let leaves = 3_145_729_u32;
    for leaf in 0..leaves {
        big.note(TermId(leaf), 1, TermId(leaf.saturating_add(1)));
    }
    assert_eq!(
        (big.size(), big.len),
        (1 << 22, usize::try_from(leaves).unwrap_or(0))
    );
    let shared_start = leaves.saturating_add(100);
    for off in 0..64_u32 {
        big.note(
            TermId(shared_start.saturating_add(off)),
            1,
            TermId(10_000_000_u32.saturating_add(off)),
        );
    }
    for off in 0..64_u32 {
        let (term, val) = (
            TermId(shared_start.saturating_add(off)),
            TermId(10_000_000_u32.saturating_add(off)),
        );
        assert_eq!(
            big.find(term, 1),
            Some(val),
            "shared key {off} dropped past 75% occupancy"
        );
    }
    big.clear();
    assert_eq!((big.size(), big.held()), (0, 0));
}

#[test]
fn soft_far_and_noted_preserve_invariants_on_reservation_failure() {
    use super::{FAR_CAP, FAR_START, FarTier, Found, Recall, SoftFar, Val};

    let mut sf = SoftFar::new(FarTier::Far);
    let mut calls = 0_usize;
    assert!(!sf.grow_with(|_| {
        calls = calls.saturating_add(1);
        None
    }));
    assert_eq!(calls, 1);
    assert_eq!(sf.slots.len(), 0);
    assert_eq!(sf.len, 0);

    assert!(sf.rehash_with(3, |n| super::try_vec(n, [0; 4])).is_err());
    assert!(sf.rehash_with(0, |n| super::try_vec(n, [0; 4])).is_err());
    assert!(!sf.grow());
    assert_eq!(sf.slots.len(), FAR_START);
    assert!(sf.slots.len() <= FAR_CAP);

    sf.buf.extend_from_slice(&[10, 20, 30]);
    assert!(!sf.insert_with(
        (0, (0, 3), (7, 3), Val(5), true),
        |w, n| w.try_reserve_exact(n).is_ok(),
        |_, _| false,
    ));
    assert_eq!(
        (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
        (0, 0, 0, None)
    );
    assert_eq!(sf.slots.first().copied(), Some([0; 4]));

    assert!(!sf.insert_with(
        (0, (0, 3), (7, 3), Val(5), true),
        |_, _| false,
        |noted, n| noted.try_reserve(n).is_ok(),
    ));
    assert_eq!(
        (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
        (0, 0, 0, None)
    );
    assert_eq!(sf.slots.first().copied(), Some([0; 4]));

    assert!(!sf.insert_with(
        (0, (0, 3), (7, 3), Val(5), true),
        |w, n| w.try_reserve_exact(n).is_ok(),
        |noted, n| noted.try_reserve(n).is_ok(),
    ));
    assert_eq!((sf.len, sf.words.len(), sf.noted.len()), (1, 3, 1));
    assert!(sf.mark.is_some());
    sf.forget_noted();
    assert_eq!(
        (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
        (0, 0, 0, None)
    );

    let mut recall = Recall::new();
    recall.store_cell(
        Val(1),
        Found {
            value: Val(10),
            ty: Val(20),
        },
        false,
    );
    assert!(!recall.store_cell_with(
        Val(2),
        Found {
            value: Val(30),
            ty: Val(40),
        },
        true,
        |_, _| false,
    ));
    assert_eq!(recall.noted.len(), 0);
    assert_eq!(recall.find_cell(Val(2)).value, Val::NONE);
    assert_eq!(
        (recall.find_cell(Val(1)).value, recall.find_cell(Val(1)).ty),
        (Val(10), Val(20))
    );
    recall.forget_noted();
    assert_eq!(
        (recall.find_cell(Val(1)).value, recall.find_cell(Val(1)).ty),
        (Val(10), Val(20))
    );
}
