use alloc::vec::Vec;

use super::super::super::value::Val;
use super::far_model_test::FarModel;
use super::helpers_test::{far_key, store_into, target_far, target_far_mut};

fn verify_lossless_growth_and_rehash_retry(deep: bool) {
    use super::super::super::recall::{FAR_CAP, Recall};

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let unique_keys: Vec<(Vec<u32>, u32)> =
        (1_u32..=2_400).map(|id| (far_key(id, 4, 0), id)).collect();
    let mut model = FarModel::new(unique_keys, words_cap);
    for idx in 0_usize..2_400 {
        let val = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        if idx % 17 == 3 {
            model.apply_store(target_far_mut(&mut recall, deep), idx, val, true, true);
            if idx % 34 == 3 {
                model.apply_store(
                    target_far_mut(&mut recall, deep),
                    idx,
                    val.saturating_add(100_000),
                    false,
                    true,
                );
            }
        } else {
            model.apply_store(target_far_mut(&mut recall, deep), idx, val, false, true);
        }
        if idx % 97 == 96 {
            model.apply_rollback(&mut recall, deep);
        }
    }
    model.apply_rollback(&mut recall, deep);
    assert_eq!(target_far(&recall, deep).slots.len(), FAR_CAP);
    assert!(model.grows >= 4);
    assert!(model.promotions > 0);
    model.apply_clear(&mut recall, deep);

    let mut retry_recall = Recall::new();
    let mut retry_keys = Vec::new();
    for id in 0_u32..8 {
        let hash = if id < 4 { 255_u32 } else { 767_u32 };
        retry_keys.push((far_key(id.saturating_add(1), 5, 0), hash));
    }
    retry_keys.push((far_key(9, 5, 0), 256_u32));
    for id in 0_u32..184 {
        let hash = 30_u32.wrapping_add(id);
        retry_keys.push((far_key(id.saturating_add(10), 5, 0), hash));
    }
    let retry_total = retry_keys.len();
    let mut retry_model = FarModel::new(retry_keys, words_cap);
    for idx in 0_usize..retry_total {
        let val = u32::try_from(idx.saturating_add(500)).unwrap_or(500);
        retry_model.apply_store(
            target_far_mut(&mut retry_recall, deep),
            idx,
            val,
            false,
            true,
        );
    }
    assert_eq!(target_far(&retry_recall, deep).slots.len(), 1_024);
    retry_model.apply_clear(&mut retry_recall, deep);
}

fn verify_interleaved_collision_and_overflow_model(deep: bool) {
    use super::super::super::recall::Recall;

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let lens: &[usize] = if deep {
        &[2, 3, 34, 484, 1_026, 4_096, 16_386, 16_386]
    } else {
        &[3, 34, 256, 483, 512, 512, 512, 512]
    };
    let count = if deep { 640_u32 } else { 1_200_u32 };
    let mut keys = Vec::new();
    for id in 1_u32..=count {
        let pick = usize::try_from(id).unwrap_or(0).wrapping_mul(7) & 7;
        let len = lens.get(pick).copied().unwrap_or(2);
        let len = if id % 7 == 0 { 3 } else { len };
        let hash = if id % 3 == 0 {
            0x51
        } else {
            id.wrapping_mul(0x2545_f491)
        };
        keys.push((far_key(id, len, 0), hash));
        if id % 4 == 0 {
            keys.push((far_key(id, len, 1), hash));
        }
    }
    let max_len = if deep { 16_386_usize } else { 512_usize };
    let max_at = keys
        .iter()
        .position(|(k, _)| k.len() == max_len)
        .unwrap_or(0);
    let total = keys.len();
    let mut model = FarModel::new(keys, words_cap);
    let mut state = if deep {
        0x9e37_79b9_7f4a_7c15_u64
    } else {
        0x517c_c1b7_2722_0a95_u64
    };
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state >> 32).unwrap_or(0)
    };
    let steps = if deep { 1_200_u32 } else { 2_400_u32 };
    for round in 0_u32..4 {
        for step in 0_u32..steps {
            let rem = words_cap.saturating_sub(target_far(&recall, deep).words.len());
            if rem < max_len {
                let ov_val = 700_000_u32.wrapping_add(step).wrapping_add(round);
                model.apply_store(
                    target_far_mut(&mut recall, deep),
                    max_at,
                    ov_val,
                    true,
                    true,
                );
            }
            let roll = next();
            let at = if roll.trailing_zeros() >= 3 && !model.pending.is_empty() {
                let pick = usize::try_from(roll >> 3)
                    .unwrap_or(0)
                    .checked_rem(model.pending.len())
                    .unwrap_or(0);
                model.pending.keys().nth(pick).copied().unwrap_or(0)
            } else {
                usize::try_from(next())
                    .unwrap_or(0)
                    .checked_rem(total)
                    .unwrap_or(0)
            };
            let pending = (roll & 3) == 1;
            let value = round
                .wrapping_mul(10_000)
                .wrapping_add(step)
                .wrapping_add(1);
            model.apply_store(target_far_mut(&mut recall, deep), at, value, pending, false);
            if step % 90 == 89 {
                model.apply_rollback(&mut recall, deep);
            }
        }
        model.apply_rollback(&mut recall, deep);
        if round % 2 == 1 {
            model.apply_clear(&mut recall, deep);
        }
    }
    assert!(model.grows > 0, "deep={deep}");
    assert!(model.promotions > 0, "deep={deep}");
    assert!(model.wipes > 0, "deep={deep}");
    assert!(model.pending_overflows > 0, "deep={deep}");
    assert!(model.committed_evictions > 0, "deep={deep}");
    assert!(model.pending_evictions > 0, "deep={deep}");
    assert!(model.pending_skips > 0, "deep={deep}");
}

fn verify_full_window_victim_prediction(deep: bool) {
    use super::super::super::recall::Recall;

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let keys: Vec<(Vec<u32>, u32)> = (1_u32..=10).map(|id| (far_key(id, 483, 0), 0x51)).collect();
    let mut model = FarModel::new(keys, words_cap);

    for idx in 0_usize..8 {
        let val = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        model.apply_store(target_far_mut(&mut recall, deep), idx, val, false, true);
    }
    model.apply_store(target_far_mut(&mut recall, deep), 8, 9, false, false);
    assert_eq!(model.committed_evictions, 1);
    assert!(!model.kept.contains_key(&0));
    assert_eq!(model.kept.get(&1), Some(&2));
    assert_eq!(model.kept.get(&8), Some(&9));

    model.apply_store(target_far_mut(&mut recall, deep), 9, 10, true, false);
    assert_eq!(model.pending_skips, 1);
    assert!(!model.pending.contains_key(&9));
    model.apply_clear(&mut recall, deep);

    for (idx, pending) in [
        (0_usize, false),
        (1, false),
        (2, false),
        (3, true),
        (4, false),
        (5, false),
        (6, true),
        (7, false),
    ] {
        let val = u32::try_from(idx.saturating_add(20)).unwrap_or(20);
        model.apply_store(target_far_mut(&mut recall, deep), idx, val, pending, true);
    }
    model.apply_store(target_far_mut(&mut recall, deep), 8, 90, true, false);
    assert_eq!(model.pending_evictions, 1);
    assert!(!model.pending.contains_key(&3));
    assert_eq!(model.pending.get(&6), Some(&26));
    assert_eq!(model.pending.get(&8), Some(&90));

    model.apply_store(target_far_mut(&mut recall, deep), 9, 100, false, false);
    assert_eq!(model.committed_evictions, 2);
    assert!(!model.kept.contains_key(&0));
    assert_eq!(model.kept.get(&1), Some(&21));
    assert_eq!(model.kept.get(&9), Some(&100));
    model.apply_rollback(&mut recall, deep);
    model.apply_clear(&mut recall, deep);
}

fn verify_cross_table_isolation() {
    use super::super::super::recall::Recall;

    let mut recall = Recall::new();
    for id in 1_u32..=64 {
        let key = far_key(id, 483, 0);
        store_into(
            &mut recall.soft_far,
            &key,
            id.wrapping_mul(0x9e37),
            Val(id.saturating_add(100)),
            false,
        );
    }
    let far_snap = (
        recall.soft_far.slots.clone(),
        recall.soft_far.words.clone(),
        recall.soft_far.len,
        recall.soft_far.buf.clone(),
        recall.soft_far.noted.clone(),
    );
    for id in 1_u32..=120 {
        let key = far_key(id, 16_386, 0);
        let hash = if id % 2 == 0 { 0x51 } else { id };
        store_into(
            &mut recall.soft_deep,
            &key,
            hash,
            Val(id.saturating_add(1_000)),
            id % 5 == 0,
        );
    }
    let gen_before_deep_rollback = recall.evictions;
    recall.forget_noted();
    assert_eq!(recall.evictions, gen_before_deep_rollback);
    assert_eq!(
        (
            recall.soft_far.slots.as_slice(),
            recall.soft_far.words.as_slice(),
            recall.soft_far.len,
            recall.soft_far.buf.as_slice(),
            recall.soft_far.noted.as_slice(),
        ),
        (
            far_snap.0.as_slice(),
            far_snap.1.as_slice(),
            far_snap.2,
            far_snap.3.as_slice(),
            far_snap.4.as_slice(),
        )
    );

    let deep_snap = (
        recall.soft_deep.slots.clone(),
        recall.soft_deep.words.clone(),
        recall.soft_deep.len,
        recall.soft_deep.buf.clone(),
        recall.soft_deep.noted.clone(),
    );
    assert!(deep_snap.2 > 0);
    for id in 100_u32..=750 {
        let key = far_key(id, 512, 0);
        let hash = if id % 2 == 0 { 0x51 } else { id };
        store_into(
            &mut recall.soft_far,
            &key,
            hash,
            Val(id.saturating_add(5_000)),
            id % 5 == 0,
        );
    }
    let gen_before_far_rollback = recall.evictions;
    recall.forget_noted();
    assert_eq!(recall.evictions, gen_before_far_rollback.wrapping_add(1));
    assert_eq!(
        (
            recall.soft_deep.slots.as_slice(),
            recall.soft_deep.words.as_slice(),
            recall.soft_deep.len,
            recall.soft_deep.buf.as_slice(),
            recall.soft_deep.noted.as_slice(),
        ),
        (
            deep_snap.0.as_slice(),
            deep_snap.1.as_slice(),
            deep_snap.2,
            deep_snap.3.as_slice(),
            deep_snap.4.as_slice(),
        )
    );
    recall.clear();
    assert_eq!(recall.held(), 0);
    assert_eq!(recall.soft_deep.slots.capacity(), 0);
    assert_eq!(recall.soft_deep.words.capacity(), 0);
    assert_eq!(recall.soft_deep.buf.capacity(), 0);
}

#[test]
fn soft_far_matches_an_exact_model_across_pending_rollback_growth_and_clear() {
    for deep in [false, true] {
        verify_full_window_victim_prediction(deep);
        verify_lossless_growth_and_rehash_retry(deep);
        verify_interleaved_collision_and_overflow_model(deep);
    }
    verify_cross_table_isolation();
}
