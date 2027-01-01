use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::{Meta, Node, level_params};
use super::{balanced_max, ref_collect};
use crate::expr::ExportNode;
use crate::level::{LevelArena, LevelId, NameId};
use crate::limits::Limits;

fn build_adversarial_shared_dag(count: u32) -> Result<(LevelArena, LevelId, Vec<NameId>), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut base_leaves = Vec::new();
    for i in 1..=count {
        base_leaves.push(arena.param(NameId(i)).ok_or(Fail::Nodes)?);
    }
    let shared_s = balanced_max(&mut arena, &base_leaves)?;
    let mut derived = Vec::new();
    for i in 1..=count {
        let extra = arena
            .param(NameId(count.saturating_add(i)))
            .ok_or(Fail::Nodes)?;
        derived.push(arena.max(shared_s, extra).ok_or(Fail::Nodes)?);
    }
    let forward_tree = balanced_max(&mut arena, &derived)?;
    let mut reversed = derived.clone();
    reversed.reverse();
    let reverse_tree = balanced_max(&mut arena, &reversed)?;
    let root = arena.max(forward_tree, reverse_tree).ok_or(Fail::Nodes)?;
    let expected = ref_collect(&arena, root)?;
    assert_eq!(
        expected.len(),
        usize::try_from(count.saturating_mul(2)).unwrap_or(0)
    );
    Ok((arena, root, expected))
}

fn check_adversarial_none(
    base: &Meta<'static>,
    arena: &LevelArena,
    root: LevelId,
    expected: &[NameId],
    count: u32,
) -> Result<(), Code> {
    let mut none_meta = Meta::over(base, false);
    let (resolved, peak, fell_back) = level_params::walk_spill_measured(
        arena,
        &none_meta.sets,
        &mut none_meta.level_cache,
        none_meta.max_nodes,
        root,
    )?;
    assert!(fell_back, "{count}");
    assert!(
        peak <= level_params::transient_max_names(),
        "{count} {peak}"
    );
    assert_eq!(none_meta.level_cache.spill_stats(), (0, 0), "{count}");
    assert_eq!(none_meta.level_cache.spill_heap_bytes(), 0, "{count}");
    match resolved {
        super::super::Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    let none_id = none_meta.level_params(arena, root)?;
    assert_eq!(none_meta.sets.get(none_id), Some(expected));
    assert_eq!(none_meta.level_cache.spill_heap_bytes(), 0, "{count}");

    let mut none_prod = Meta::over(base, false);
    let none_prod_id = none_prod.level_params(arena, root)?;
    assert_eq!(none_prod.sets.get(none_prod_id), Some(expected));
    assert_eq!(none_prod.level_cache.spill_stats(), (0, 0), "{count}");
    assert_eq!(none_prod.level_cache.spill_heap_bytes(), 0, "{count}");
    let (none_inter_sets, none_inter_names) = none_prod.level_cache.inter_stats();
    assert!(
        none_inter_sets > 0 && none_inter_sets <= 4096 && none_inter_names <= 65_536,
        "{count} {none_inter_sets} {none_inter_names}"
    );
    assert_eq!(none_prod.level_params(arena, root)?, none_prod_id);
    assert_eq!(none_prod.level_cache.spill_heap_bytes(), 0, "{count}");
    Ok(())
}

fn check_adversarial_exhausted(
    arena: &LevelArena,
    root: LevelId,
    expected: &[NameId],
    count: u32,
) -> Result<(), Code> {
    let mut full_meta = Meta::new(arena.len(), 64 * 1024 * 1024);
    assert!(full_meta.level_cache.force_spill_full_for_test());
    assert!(
        full_meta
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(full_meta.level_cache.spill_failed());
    assert_eq!(full_meta.level_cache.spill_attempts(), 1);
    let cap_stats = full_meta.level_cache.spill_stats();
    let (resolved_full, peak_full, fell_back_full) = level_params::walk_spill_measured(
        arena,
        &full_meta.sets,
        &mut full_meta.level_cache,
        full_meta.max_nodes,
        root,
    )?;
    assert!(fell_back_full, "{count}");
    assert!(
        peak_full <= level_params::transient_max_names(),
        "{count} {peak_full}"
    );
    assert_eq!(full_meta.level_cache.spill_stats(), cap_stats, "{count}");
    assert_eq!(full_meta.level_cache.spill_attempts(), 1, "{count}");
    match resolved_full {
        super::super::Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    let full_id = full_meta.level_params(arena, root)?;
    assert_eq!(full_meta.sets.get(full_id), Some(expected));
    assert_eq!(full_meta.level_cache.spill_attempts(), 1, "{count}");

    let mut full_prod = Meta::new(arena.len(), 64 * 1024 * 1024);
    assert!(full_prod.level_cache.force_spill_full_for_test());
    assert!(
        full_prod
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(full_prod.level_cache.spill_failed());
    assert_eq!(full_prod.level_cache.spill_attempts(), 1);
    let full_cap_stats = full_prod.level_cache.spill_stats();
    let full_prod_id = full_prod.level_params(arena, root)?;
    assert_eq!(full_prod.sets.get(full_prod_id), Some(expected));
    assert_eq!(
        full_prod.level_cache.spill_stats(),
        full_cap_stats,
        "{count}"
    );
    assert_eq!(full_prod.level_cache.spill_attempts(), 1, "{count}");
    let (full_inter_sets, full_inter_names) = full_prod.level_cache.inter_stats();
    assert!(
        full_inter_sets > 0 && full_inter_sets <= 4096 && full_inter_names <= 65_536,
        "{count} {full_inter_sets} {full_inter_names}"
    );
    assert_eq!(full_prod.level_params(arena, root)?, full_prod_id);
    assert_eq!(full_prod.level_cache.spill_attempts(), 1, "{count}");
    Ok(())
}

#[test]
fn adversarial_shared_dag_bounds_transient_owned_storage() -> Result<(), Code> {
    for count in [512_u32, 538] {
        let (arena, root, expected) = build_adversarial_shared_dag(count)?;
        let base = Meta::new(arena.len(), 64 * 1024 * 1024);
        check_adversarial_none(&base, &arena, root, &expected, count)?;
        check_adversarial_exhausted(&arena, root, &expected, count)?;
    }
    Ok(())
}

#[test]
fn spill_alloc_failure_latches_without_retry_and_falls_back_soundly() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    for i in 2..=512_u32 {
        let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        chain = arena.max(chain, p).ok_or(Fail::Nodes)?;
    }
    let p_a = arena.param(NameId(20_001)).ok_or(Fail::Nodes)?;
    let p_b = arena.param(NameId(20_002)).ok_or(Fail::Nodes)?;
    let j1 = arena.max(chain, p_a).ok_or(Fail::Nodes)?;
    let j2 = arena.imax(j1, chain).ok_or(Fail::Nodes)?;
    let root1 = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    let root2 = arena.max(j2, p_b).ok_or(Fail::Nodes)?;
    let exp1 = ref_collect(&arena, root1)?;
    let exp2 = ref_collect(&arena, root2)?;

    let mut meta = Meta::new(arena.len(), 4 * 1024 * 1024);
    meta.level_cache.force_spill_alloc_fail_for_test();
    assert!(!meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r1 = level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root1,
    )?;
    match r1 {
        super::super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp1);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert!(meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_attempts(), 1);
    assert_eq!(meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r2 = level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root2,
    )?;
    match r2 {
        super::super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp2);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert_eq!(meta.level_cache.spill_attempts(), 1);
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let id2 = meta.level_params(&arena, root2)?;
    assert_eq!(meta.sets.get(id2), Some(exp2.as_slice()));
    assert_eq!(meta.level_cache.spill_attempts(), 1);

    meta.forget();
    assert!(!meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_attempts(), 0);
    assert_eq!(meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r1_after = level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root1,
    )?;
    match r1_after {
        super::super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp1);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert!(!meta.level_cache.spill_failed());
    assert!(meta.level_cache.spill_stats().0 > 0);
    assert!(meta.level_cache.spill_heap_bytes() > 0);
    Ok(())
}

#[test]
fn terms_clear_scratch_preserves_batch_level_cache_until_forget() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut base_chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    for i in 2..=512_u32 {
        let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        base_chain = arena.max(base_chain, p).ok_or(Fail::Nodes)?;
    }
    let p_base = arena.param(NameId(30_001)).ok_or(Fail::Nodes)?;
    let base_root = arena.max(base_chain, p_base).ok_or(Fail::Nodes)?;

    let mut source = super::super::Source::new(4096);
    assert!(
        source
            .push_export(&arena, ExportNode::Sort(base_root))
            .is_some()
    );
    let base_spill = source.meta().level_cache.spill_stats();
    let base_heap = source.meta().level_cache.spill_heap_bytes();
    assert!(base_spill.0 > 0);
    assert!(base_heap > 0);

    let mut over_arena = arena.clone();
    let mut over_chain = over_arena.param(NameId(40_001)).ok_or(Fail::Nodes)?;
    for i in 2..=400_u32 {
        let p = over_arena
            .param(NameId(40_000_u32.saturating_add(i)))
            .ok_or(Fail::Nodes)?;
        over_chain = over_arena.max(over_chain, p).ok_or(Fail::Nodes)?;
    }
    let p_over = over_arena.param(NameId(50_001)).ok_or(Fail::Nodes)?;
    let over_root = over_arena.max(over_chain, p_over).ok_or(Fail::Nodes)?;

    let mut terms = super::super::Terms::new(&source, 4096, true, super::super::Spare::default());
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), 0);
    let _ = terms.make(&over_arena, Node::Sort(over_root))?;
    assert!(terms.scratch_len() > 0);
    let own_before = terms.meta.level_cache.own_len();
    let inter_before = terms.meta.level_cache.inter_stats();
    let spill_before = terms.meta.level_cache.spill_stats();
    let heap_before = terms.meta.level_cache.spill_heap_bytes();
    assert!(spill_before.0 > 0);
    assert!(heap_before > 0);

    terms.clear_scratch();
    assert_eq!(terms.scratch_len(), 0);
    assert_eq!(terms.meta.level_cache.own_len(), own_before);
    assert_eq!(terms.meta.level_cache.inter_stats(), inter_before);
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), heap_before);
    assert_eq!(source.meta().level_cache.spill_stats(), base_spill);
    assert_eq!(source.meta().level_cache.spill_heap_bytes(), base_heap);

    let rechecked = terms.meta.level_params(&over_arena, over_root)?;
    assert_eq!(
        terms.meta.sets.get(rechecked),
        Some(ref_collect(&over_arena, over_root)?.as_slice())
    );
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);

    terms.meta.level_cache.force_spill_alloc_fail_for_test();
    let p_fail = over_arena.param(NameId(50_002)).ok_or(Fail::Nodes)?;
    let fail_child = over_arena.max(over_chain, p_fail).ok_or(Fail::Nodes)?;
    let fail_succ = over_arena.succ(fail_child).ok_or(Fail::Nodes)?;
    let fail_root = over_arena.max(fail_succ, fail_child).ok_or(Fail::Nodes)?;
    let _ = terms.meta.level_params(&over_arena, fail_root)?;
    assert!(terms.meta.level_cache.spill_failed());
    assert_eq!(terms.meta.level_cache.spill_attempts(), 1);

    terms.clear_scratch();
    assert!(terms.meta.level_cache.spill_failed());
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);

    terms.forget();
    assert_eq!(terms.meta.level_cache.own_len(), 0);
    assert_eq!(terms.meta.level_cache.inter_stats(), (0, 0));
    assert_eq!(terms.meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), 0);
    assert!(!terms.meta.level_cache.spill_failed());
    assert_eq!(source.meta().level_cache.spill_stats(), base_spill);
    assert_eq!(source.meta().level_cache.spill_heap_bytes(), base_heap);
    Ok(())
}
