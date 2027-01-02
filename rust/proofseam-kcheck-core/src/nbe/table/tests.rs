use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use super::{Interner, Memo, hash1, index, pair};

fn xorshift(state: &mut u64) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    u32::try_from(*state >> 32).unwrap_or(0)
}

#[test]
fn interner_generation_wraparound_matches_model() {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut intern = Interner::new();
    let mut keys: Vec<u64> = Vec::new();
    let mut model: BTreeMap<u64, u32> = BTreeMap::new();
    intern.stamp = u32::MAX.wrapping_sub(2);
    for round in 0..8_u32 {
        let ops = if round == 2 { 600 } else { 140 };
        for _ in 0..ops {
            let key = pair(xorshift(&mut state) & 0xff, xorshift(&mut state) & 0xff);
            let hash = hash1(key);
            let got = intern.find(hash, |id| keys.get(index(id)) == Some(&key));
            assert_eq!(got, model.get(&key).copied(), "round {round} key {key}");
            if got.is_none() {
                let id = u32::try_from(keys.len()).unwrap_or(u32::MAX);
                keys.push(key);
                assert!(intern.add(hash, id).is_some());
                model.insert(key, id);
            }
        }
        intern.clear();
        model.clear();
        keys.clear();
        for probe in 0..64_u32 {
            let key = pair(probe, round);
            assert_eq!(intern.find(hash1(key), |_| true), None);
        }
    }
    assert!(intern.stamp >= 1 && intern.stamp < 16);
}

#[test]
fn sparse_generations_after_growth_match_fresh_tables() -> Result<(), &'static str> {
    use super::{COMPACT_WINDOW, CompactInterner, MEMO_WINDOW};

    let mut compact = CompactInterner::new();
    let mut memo = Memo::new(COMPACT_WINDOW << 1, true);
    let mut random = 0x27bc_451d_c932_e06e;
    compact.epoch = u8::MAX.wrapping_sub(1);
    memo.stamp = u32::MAX.wrapping_sub(1);
    let large = (COMPACT_WINDOW >> 1).saturating_add(1);
    let mut previous = BTreeMap::new();
    let mut round = 0_u32;
    for count in [COMPACT_WINDOW.saturating_add(1), 17, large, 127, large, 33] {
        let mut model = BTreeMap::new();
        let retained = (compact.size(), memo.size());
        round = round.wrapping_add(1);
        for id in 1..=u32::try_from(count).map_err(|_| "count")? {
            let key = pair(id, if id <= 8 { 0 } else { round });
            let high = if (id ^ round) & 1 == 0 {
                0
            } else {
                xorshift(&mut random) | 1
            };
            let mut value = pair(high, id);
            let hash = hash1(key);
            let vacant = compact.seek(hash, |got| got == id).err().ok_or("stale")?;
            assert_eq!(memo.get(key), None);
            compact.put(vacant, hash, id);
            memo.set(key, value);
            if high != 0 && id & 6 == 4 {
                assert_eq!(memo.get(key), Some(value));
                value = pair(0, !id);
                memo.set(key, value);
            }
            model.insert(key, (id, value));
        }
        assert!(compact.size() >= retained.0 && memo.size() >= retained.1);
        assert_eq!((compact.len, memo.len, memo.held()), (count, count, count));
        for (&key, &(id, value)) in &model {
            assert_eq!(compact.seek(hash1(key), |got| got == id), Ok(id));
            assert_eq!(memo.get(key), Some(value));
        }
        for (&key, &(id, _)) in &previous {
            let expected = model.get(&key);
            assert_eq!(memo.get(key), expected.map(|entry| entry.1));
            assert_eq!(
                compact.seek(hash1(key), |got| got == id).ok(),
                expected.map(|entry| entry.0)
            );
        }
        let capacity = (compact.size(), memo.size());
        compact.clear::<{ 1 << 22 }>();
        memo.clear();
        assert_eq!((compact.size(), memo.size()), capacity);
        assert_eq!((compact.len, memo.len, memo.held()), (0, 0, 0));
        assert_eq!(compact.gens.len(), compact.entries.len());
        assert_eq!(memo.high.len(), memo.slots.len());
        if count < large {
            assert_eq!(compact.entries.len(), COMPACT_WINDOW);
            assert_eq!(memo.slots.len(), MEMO_WINDOW);
        }
        for (&key, &(id, _)) in &model {
            assert!(compact.seek(hash1(key), |got| got == id).is_err());
            assert_eq!(memo.get(key), None);
        }
        previous = model;
    }
    Ok(())
}

#[test]
fn sparse_regrowth_matches_full_width_inner_admission_and_eviction() {
    const LIMIT: usize = 1 << 17;
    const INNER_LIMIT: usize = 1 << 18;
    let mut full = Memo::new(LIMIT, true);
    for key in 1..=65_537 {
        full.set(key, key);
    }
    full.clear();
    assert_eq!(full.slots.len(), INNER_LIMIT);
    let mut sparse = full.clone();
    sparse.set(1, 1);
    sparse.clear();
    assert_eq!(sparse.slots.len(), 32_768);
    assert_eq!(sparse.size(), full.size());
    for key in 1..=131_072 {
        full.set(key, key);
        sparse.set(key, key);
        if key == 16_385 {
            assert_eq!(sparse.slots.len(), 65_536);
            for memo in [&mut full, &mut sparse] {
                if memo.size() < INNER_LIMIT {
                    memo.set(u64::MAX, 1);
                }
            }
        }
        assert_eq!(sparse.size(), full.size());
        assert_eq!(sparse.len, full.len);
    }
    for memo in [&mut full, &mut sparse] {
        assert_eq!(memo.held(), LIMIT);
        assert_eq!(memo.get(u64::MAX), None);
        assert_eq!(memo.get(1), Some(1));
        memo.set(131_073, 1);
        assert_eq!(memo.held(), 1);
        assert_eq!(memo.get(1), None);
        assert_eq!(memo.get(131_073), Some(1));
    }
}

#[test]
fn memo_generation_wraparound_and_empty_match_model() {
    let mut state = 0xd6e8_feb8_6659_fd93_u64;
    let mut memo = Memo::new(1 << 10, true);
    let mut disabled = Memo::new(1 << 10, false);
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    memo.stamp = u32::MAX.wrapping_sub(2);
    for round in 0..8_u32 {
        let count = if round == 3 { 1_200_u32 } else { 200_u32 };
        let mut cleared_by_limit = false;
        for step in 0..count {
            let raw = u64::from(xorshift(&mut state) & 0x7ff);
            let key = if raw == 0 { 0 } else { raw };
            let val = pair(round.wrapping_add(1), step.wrapping_add(1));
            let before = memo.held();
            memo.set(key, val);
            disabled.set(key, val);
            assert_eq!(disabled.get(key), None);
            if key == 0 {
                assert_eq!(memo.get(0), None);
                continue;
            }
            if memo.held() < before {
                model.clear();
                cleared_by_limit = true;
            }
            model.insert(key, val);
            assert_eq!(memo.get(key), Some(val));
        }
        if !cleared_by_limit {
            for (&k, &v) in &model {
                assert_eq!(memo.get(k), Some(v));
            }
        }
        if round & 1 == 0 {
            memo.clear();
        } else {
            memo.empty();
        }
        model.clear();
        assert_eq!(memo.held(), 0);
        for probe in 1..256_u64 {
            assert_eq!(memo.get(probe), None);
        }
    }
    assert!(memo.stamp >= 1 && memo.stamp < 16);
}

#[test]
fn compact_interner_pair_map_and_l1_caches_wrap_without_stale_leaks() {
    use super::{CompactInterner, PairL1, PairMap, TAG_STEP, TaggedPairL1};

    let mut state = 0x94d0_49bb_1331_11eb_u64;
    let mut compact = CompactInterner::new();
    let mut compact_keys: Vec<u64> = Vec::new();
    let mut compact_model: BTreeMap<u64, u32> = BTreeMap::new();
    compact.epoch = u8::MAX.wrapping_sub(2);

    let mut pair_map: PairMap<256> = PairMap::new();
    let mut pair_model: BTreeMap<(u32, u32), u32> = BTreeMap::new();
    pair_map.stamp = u32::MAX.wrapping_sub(2);

    let mut app_l1: PairL1<64> = PairL1::new();
    app_l1.stamp = u32::MAX.wrapping_sub(2);

    let mut cell_l1: TaggedPairL1<64> = TaggedPairL1::new();
    cell_l1.tag_base = (!(TAG_STEP - 1)).wrapping_sub(TAG_STEP.wrapping_mul(2));

    for round in 0..8_u32 {
        let ops = if round == 2 { 512_u32 } else { 128_u32 };
        for step in 0..ops {
            let a = xorshift(&mut state) & 0x3f;
            let b = xorshift(&mut state) & 0x3f;
            let kind = (xorshift(&mut state) % 10).wrapping_add(1);
            let id = round
                .wrapping_mul(10_000)
                .wrapping_add(step)
                .wrapping_add(1);

            let ckey = pair(a, b);
            let chash = hash1(ckey);
            let got_compact =
                compact.seek(chash, |idx| compact_keys.get(index(idx)) == Some(&ckey));
            assert_eq!(got_compact.ok(), compact_model.get(&ckey).copied());
            if let Err(at) = got_compact {
                let cid = u32::try_from(compact_keys.len()).unwrap_or(u32::MAX);
                compact_keys.push(ckey);
                compact.put(at, chash, cid);
                compact_model.insert(ckey, cid);
            }

            let got_pair = pair_map.seek(a, b);
            assert_eq!(got_pair.ok(), pair_model.get(&(a, b)).copied());
            if let Err(at) = got_pair {
                assert!(pair_map.try_put(at, a, b, id));
                pair_model.insert((a, b), id);
            }

            let ah = super::hash_pair(a, b);
            if let Some(hit) = app_l1.get(ah, a, b) {
                assert_eq!(Some(hit), pair_model.get(&(a, b)).copied());
            } else if let Some(&expected) = pair_model.get(&(a, b)) {
                app_l1.set(ah, a, b, expected);
                assert_eq!(app_l1.get(ah, a, b), Some(expected));
            }

            let th = super::hash_tagged_pair(kind, a, b);
            cell_l1.set(th, kind, a, b, id);
            assert_eq!(cell_l1.get(th, kind, a, b), Some(id));
            let other_kind = if kind == 10 { 1 } else { kind.wrapping_add(1) };
            if let Some(other) = cell_l1.get(th, other_kind, a, b) {
                assert_ne!(other, id);
            }
        }
        compact.clear::<256>();
        compact_keys.clear();
        compact_model.clear();
        pair_map.clear();
        pair_model.clear();
        app_l1.clear();
        cell_l1.clear();
        for probe in 0..32_u32 {
            assert!(compact.seek(hash1(pair(probe, round)), |_| true).is_err());
            assert!(pair_map.seek(probe, round).is_err());
            assert_eq!(
                app_l1.get(super::hash_pair(probe, round), probe, round),
                None
            );
            assert_eq!(
                cell_l1.get(super::hash_tagged_pair(1, probe, round), 1, probe, round),
                None
            );
        }
    }
    assert!(compact.epoch >= 1 && compact.epoch < 16);
    assert!(pair_map.stamp >= 1 && pair_map.stamp < 16);
    assert!(app_l1.stamp >= 1 && app_l1.stamp < 16);
    assert!(cell_l1.tag_base >= TAG_STEP && cell_l1.tag_base < TAG_STEP.wrapping_mul(16));
}

fn far_set(far: &mut super::FarMap, term: u32, first: u32) {
    match far.claim(term) {
        Ok(_) => far.settle(usize::MAX, term, first),
        Err(at) => {
            assert_eq!(far.get(term), Some(term));
            far.settle(at, term, first);
        }
    }
}

#[test]
fn outline_table_matches_reference_in_both_modes() -> Result<(), &'static str> {
    use super::{ENTRIES_MOST_KEPT, Kept, OutlineTable, SLOTS_MOST_KEPT, hash2};

    let mut state = 0x517c_c1b7_2722_0a95_u64;
    let mut outline = OutlineTable::default();
    let (mut displaced, mut grown) = (0_usize, 0_usize);
    for batch in [0_usize, 1, 17, 4_000, 40_000, 16, 40_000, 96] {
        for kept in [Kept::Latest, Kept::Every] {
            outline.reset(batch, kept);
            let size = outline.mask.saturating_add(1);
            let mut latest: Vec<Option<(u64, u64, u32)>> = vec![None; size];
            let mut every: BTreeMap<(u64, u64), u32> = BTreeMap::new();
            for id in 1..=u32::try_from(batch.clamp(200, 12_000)).map_err(|_| "id")? {
                let head = pair(xorshift(&mut state) & 0x3f, xorshift(&mut state) & 0x3f);
                let tail = pair(xorshift(&mut state) & 1, xorshift(&mut state) & 1);
                let expected = if kept == Kept::Every {
                    let first = *every.entry((head, tail)).or_insert(id);
                    Some(first).filter(|&first| first != id)
                } else {
                    let place = index(hash2(head, tail)) & size.wrapping_sub(1);
                    let cell = latest.get_mut(place).ok_or("place")?;
                    let known = cell.filter(|known| (known.0, known.1) == (head, tail));
                    if known.is_none() {
                        displaced = displaced.saturating_add(usize::from(cell.is_some()));
                        *cell = Some((head, tail, id));
                    }
                    known.map(|known| known.2)
                };
                assert_eq!(outline.probe(id, head, tail), expected, "{batch} {kept:?}");
                let first = expected.unwrap_or(id);
                assert_eq!(outline.probe(first, head, tail), None);
                assert_eq!(outline.probe(u32::MAX, head, tail), Some(first));
            }
            if kept == Kept::Every {
                for (&(head, tail), &first) in &every {
                    assert_eq!(outline.probe(u32::MAX, head, tail), Some(first));
                }
                grown = grown.saturating_add(usize::from(outline.mask >= size));
            } else {
                assert_eq!(outline.mask.saturating_add(1), size);
            }
        }
        outline.clear();
        assert!(outline.entries.capacity() <= ENTRIES_MOST_KEPT);
        assert!(outline.slots.len() <= SLOTS_MOST_KEPT);
    }
    assert!(displaced > 0 && grown > 0);
    Ok(())
}

#[test]
fn far_map_claims_survive_growth_and_drop_large_tables() {
    use super::{FAR_MOST_KEPT, FarMap};

    let mut far = FarMap::new();
    let mut model: BTreeMap<u32, u32> = BTreeMap::new();
    let count = u32::try_from(FAR_MOST_KEPT).unwrap_or(0);
    let early = far.claim(7).err().unwrap_or(usize::MAX);
    for key in (0..count).filter(|&key| key != 7) {
        let val = key.wrapping_mul(3).wrapping_add(1);
        far_set(&mut far, key, val);
        model.insert(key, val);
    }
    assert_eq!(far.get(7), Some(7));
    far.settle(early, 7, 99);
    model.insert(7, 99);
    for (&k, &v) in model.iter().step_by(7) {
        assert_eq!((far.get(k), far.claim(k)), (Some(v), Ok(v)));
    }
    assert!(far.slots.len() > FAR_MOST_KEPT);
    far.empty();
    assert_eq!(far.slots.len(), 0);
    assert_eq!(far.get(0), None);
    for round in 0..5_u32 {
        far_set(&mut far, round, round.wrapping_add(100));
        assert_eq!(far.get(round), Some(round.wrapping_add(100)));
        far.clear();
        assert_eq!(far.get(round), None);
    }
}

#[test]
fn far_map_window_shrink_and_reexpand_matches_model() {
    use super::{FAR_WINDOW, FarMap};

    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    let mut far = FarMap::new();
    let mut model: BTreeMap<u32, u32> = BTreeMap::new();
    for round in 0..6_u32 {
        let count = match round {
            0 | 3 => 12_000_u32,
            1 | 4 => 300_u32,
            _ => 5_000_u32,
        };
        let base = round.wrapping_mul(20_000);
        for step in 0..count {
            let key = base.wrapping_add(xorshift(&mut state) & 0x7fff);
            let val = step.wrapping_mul(7).wrapping_add(round);
            far_set(&mut far, key, val);
            model.insert(key, val);
            if step.trailing_zeros() >= 5 {
                assert_eq!(far.get(key), Some(val));
            }
        }
        for (&k, &v) in &model {
            assert_eq!(far.get(k), Some(v));
        }
        let before = far.slots.len();
        let few = before.wrapping_shr(3);
        let sparse = before > FAR_WINDOW && model.len() < few;
        far.clear();
        let after = if sparse {
            before.wrapping_shr(1)
        } else {
            before
        };
        assert_eq!(far.slots.len(), after);
        for &k in model.keys().step_by(17) {
            assert_eq!(far.get(k), None);
        }
        model.clear();
    }
}

#[test]
fn fallible_memo_shrink_and_box_preserve_state_on_oom() {
    use super::{START, try_box, try_shrink_to_fit_with};

    let mut memo = Memo::new(1 << 10, true);
    assert!(!memo.try_set_with(
        1,
        pair(1, 2),
        |_, _| false,
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
    ));
    assert_eq!((memo.held(), memo.get(1), memo.slots.len()), (0, None, 0));

    assert!(memo.try_set(1, pair(0, 11)));
    assert_eq!(memo.slots.len(), START);
    assert!(!memo.try_set_with(
        2,
        pair(9, 22),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |_, _| false,
    ));
    assert_eq!(memo.get(1), Some(pair(0, 11)));
    assert_eq!(memo.get(2), None);
    assert_eq!(memo.high.len(), 0);

    assert!(memo.try_set(2, pair(9, 22)));
    assert_eq!(memo.high.len(), START);
    let fill_to = START.wrapping_shr(1);
    for key in 3..=u64::try_from(fill_to).unwrap_or(0) {
        assert!(memo.try_set(key, pair(7, u32::try_from(key).unwrap_or(0))));
    }
    let fresh_key = u64::try_from(fill_to.saturating_add(1)).unwrap_or(0);
    assert!(!memo.try_set_with(
        fresh_key,
        pair(5, 99),
        |_, _| false,
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
    ));
    assert_eq!(memo.slots.len(), START);
    assert_eq!(memo.get(fresh_key), None);
    assert_eq!(memo.get(2), Some(pair(9, 22)));

    assert!(!memo.try_set_with(
        fresh_key,
        pair(5, 99),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |_, _| false,
        |b, n| b.try_reserve_exact(n).is_ok(),
    ));
    assert_eq!(memo.slots.len(), START);
    assert_eq!(memo.high.len(), START);
    assert_eq!(memo.get(fresh_key), None);
    assert_eq!(memo.get(2), Some(pair(9, 22)));

    assert!(memo.try_set_with(
        1,
        pair(0, 77),
        |_, _| false,
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
    ));
    assert_eq!(memo.get(1), Some(pair(0, 77)));

    let mut buf: Vec<u32> = Vec::new();
    assert!(buf.try_reserve_exact(64).is_ok());
    buf.extend_from_slice(&[1, 2, 3, 4]);
    let before_cap = buf.capacity();
    try_shrink_to_fit_with(&mut buf, |_, _| false);
    assert_eq!(buf.as_slice(), &[1, 2, 3, 4]);
    assert_eq!(buf.capacity(), before_cap);
    try_shrink_to_fit_with(&mut buf, |fresh, len| fresh.try_reserve_exact(len).is_ok());
    assert_eq!(buf.as_slice(), &[1, 2, 3, 4]);
    assert_eq!(buf.capacity(), 4);
    buf.clear();
    try_shrink_to_fit_with(&mut buf, |_, _| false);
    assert_eq!(buf.capacity(), 0);

    let boxed = try_box(123_u32);
    assert_eq!(boxed.as_deref(), Some(&[123_u32]));

    let mut capped_buf: Vec<u32> = Vec::new();
    assert!(capped_buf.try_reserve_exact(64).is_ok());
    capped_buf.extend_from_slice(&[5, 6]);
    super::try_shrink_to_with(&mut capped_buf, 16, |_, _| false);
    assert_eq!(capped_buf.as_slice(), &[5, 6]);
    assert_eq!(capped_buf.capacity(), 64);
    super::try_shrink_to_with(&mut capped_buf, 16, |fresh, len| {
        fresh.try_reserve_exact(len).is_ok()
    });
    assert_eq!(capped_buf.as_slice(), &[5, 6]);
    assert_eq!(capped_buf.capacity(), 16);

    let mut pairs: super::PairMap<64> = super::PairMap::new();
    assert!(!pairs.try_put_with(0, 1, 2, 10, |_| false));
    assert_eq!(pairs.len(), 0);
    assert_eq!(pairs.try_reserve_for_with(2, |_| false), None);
    assert_eq!(pairs.len(), 0);
    assert_eq!(pairs.try_reserve_for_with(2, |_| true), Some(true));
    assert_eq!(pairs.try_reserve_for_with(2, |_| false), Some(false));
    let at1 = pairs.seek(1, 2).err().unwrap_or(usize::MAX);
    assert!(at1 < usize::MAX);
    assert!(pairs.try_put_with(at1, 1, 2, 10, |_| false));
    let at2 = pairs.seek(3, 4).err().unwrap_or(usize::MAX);
    assert!(at2 < usize::MAX);
    assert!(pairs.try_put_with(at2, 3, 4, 20, |_| false));
    assert_eq!(pairs.seek(1, 2), Ok(10));
    assert_eq!(pairs.seek(3, 4), Ok(20));
}

#[test]
fn memo_first_high_word_oom_preserves_entries_at_and_below_cap() {
    use super::START;

    let mut capped = Memo::new(32, true);
    for key in 1..=32_u64 {
        assert!(capped.try_set(key, pair(0, u32::try_from(key).unwrap_or(0))));
    }
    assert_eq!(capped.slots.len(), START);
    assert_eq!(capped.high.len(), 0);
    assert_eq!(capped.held(), 32);
    assert!(!capped.try_set_with(
        1,
        pair(1, 1),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |_, _| false,
    ));
    assert_eq!(capped.slots.len(), START);
    assert_eq!(capped.high.len(), 0);
    assert_eq!(capped.held(), 32);
    for key in 1..=32_u64 {
        assert_eq!(
            capped.get(key),
            Some(pair(0, u32::try_from(key).unwrap_or(0)))
        );
    }

    let mut growing = Memo::new(1 << 10, true);
    for key in 1..=32_u64 {
        assert!(growing.try_set(key, pair(0, u32::try_from(key).unwrap_or(0))));
    }
    assert_eq!(growing.slots.len(), START);
    assert_eq!(growing.high.len(), 0);
    assert_eq!(growing.held(), 32);
    assert!(!growing.try_set_with(
        33,
        pair(1, 33),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |b, n| b.try_reserve_exact(n).is_ok(),
        |_, _| false,
    ));
    assert_eq!(growing.slots.len(), START);
    assert_eq!(growing.high.len(), 0);
    assert_eq!(growing.held(), 32);
    assert_eq!(growing.get(33), None);
    for key in 1..=32_u64 {
        assert_eq!(
            growing.get(key),
            Some(pair(0, u32::try_from(key).unwrap_or(0)))
        );
    }
}
