use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::state::Switches;
use super::super::{Meta, Resolved};
use super::{compare_walk, ref_collect};
use crate::level::{LevelArena, LevelId, NameId};
use crate::limits::Limits;

fn assert_overlap_capacity(
    base: &Meta<'static>,
    arena: &LevelArena,
    root: LevelId,
    expected_len: usize,
    expected_inter: (usize, usize),
) -> Result<(), Code> {
    let reference = ref_collect(arena, root)?;
    assert_eq!(reference.len(), expected_len);
    for switches in [Switches::NONE, Switches::ALL] {
        for limit in [arena.len(), 2] {
            let mut walk_meta = Meta::over(base, switches.has(5));
            walk_meta.max_nodes = limit;
            let (actual, expected) = super::super::level_params::walk_pair(
                arena,
                &walk_meta.sets,
                &mut walk_meta.level_cache,
                walk_meta.max_nodes,
                root,
            )?;
            let (Resolved::Owned(actual_vec), Resolved::Owned(expected_vec)) =
                (actual, expected)
            else {
                return Err(Fail::Invalid.into());
            };
            assert_eq!(actual_vec, reference);
            assert_eq!(expected_vec, reference);
            assert_eq!(actual_vec.capacity(), actual_vec.len());
            assert_eq!(expected_vec.capacity(), expected_vec.len());
            assert_eq!(actual_vec.capacity(), expected_vec.capacity());
            if limit == arena.len() {
                assert_eq!(walk_meta.level_cache.inter_stats(), expected_inter);
            }

            let mut resolve_meta = Meta::over(base, switches.has(5));
            resolve_meta.max_nodes = limit;
            let resolved = super::super::level_params::resolve(
                arena,
                &resolve_meta.sets,
                &mut resolve_meta.level_cache,
                resolve_meta.max_nodes,
                root,
            )?;
            let Resolved::Owned(owned) = resolved else {
                return Err(Fail::Invalid.into());
            };
            assert_eq!(owned, reference);
            assert_eq!(owned.capacity(), expected_len);
            assert_eq!(
                owned
                    .capacity()
                    .saturating_mul(core::mem::size_of::<NameId>()),
                expected_len.saturating_mul(core::mem::size_of::<NameId>())
            );
            let id = resolve_meta.param_set(owned)?;
            assert_eq!(resolve_meta.sets.get(id), Some(reference.as_slice()));
            resolve_meta
                .level_cache
                .cache_set(arena, resolve_meta.max_nodes, root, id);

            let mut meta = Meta::over(base, switches.has(5));
            meta.max_nodes = limit;
            let meta_id = meta.level_params(arena, root)?;
            assert_eq!(meta_id, id);
            assert_eq!(meta.sets.get(meta_id), Some(reference.as_slice()));
            assert_eq!(meta.payload, resolve_meta.payload);
        }
    }
    Ok(())
}

#[test]
fn overlapping_root_unions_shrink_to_exact_capacity() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        ..Limits::DEFAULT
    });
    let mut params = Vec::new();
    for i in 1..=514_u32 {
        params.push(arena.param(NameId(i)).ok_or(Fail::Nodes)?);
    }
    let param = |idx: usize| params.get(idx).copied().ok_or(Fail::Invalid);
    let mut chain_362 = param(0)?;
    for idx in 1..362 {
        chain_362 = arena.max(chain_362, param(idx)?).ok_or(Fail::Nodes)?;
    }
    let mut chain_512 = chain_362;
    for idx in 362..512 {
        chain_512 = arena.max(chain_512, param(idx)?).ok_or(Fail::Nodes)?;
    }
    let p1 = param(0)?;
    let p2 = param(1)?;
    let p3 = param(2)?;
    let p362 = param(361)?;
    let p363 = param(362)?;
    let p364 = param(363)?;
    let p513 = param(512)?;
    let p514 = param(513)?;

    let small_left = arena.max(p1, p3).ok_or(Fail::Nodes)?;
    let small_right = arena.max(p2, p3).ok_or(Fail::Nodes)?;
    let small_overlap = arena.max(small_left, small_right).ok_or(Fail::Nodes)?;

    let astra_pair = arena.max(p362, p363).ok_or(Fail::Nodes)?;
    let astra_root = arena.max(astra_pair, chain_362).ok_or(Fail::Nodes)?;
    let astra_rev = arena.max(chain_362, astra_pair).ok_or(Fail::Nodes)?;

    let overlap_362_l = arena.max(chain_362, p363).ok_or(Fail::Nodes)?;
    let overlap_362_r = arena.max(chain_362, p364).ok_or(Fail::Nodes)?;
    let overlap_362 = arena.max(overlap_362_l, overlap_362_r).ok_or(Fail::Nodes)?;
    let overlap_362_imax = arena
        .imax(overlap_362_l, overlap_362_r)
        .ok_or(Fail::Nodes)?;

    let overlap_512_l = arena.max(chain_512, p513).ok_or(Fail::Nodes)?;
    let overlap_512_r = arena.max(chain_512, p514).ok_or(Fail::Nodes)?;
    let overlap_512 = arena.max(overlap_512_l, overlap_512_r).ok_or(Fail::Nodes)?;

    let cases = [
        (small_overlap, 3, (2, 4)),
        (astra_root, 363, (360, 65_340)),
        (astra_rev, 363, (361, 65_342)),
        (overlap_362, 364, (360, 65_340)),
        (overlap_362_imax, 364, (360, 65_340)),
        (overlap_512, 514, (360, 65_340)),
    ];
    let base = Meta::new(arena.len(), 1 << 20);
    for (root, expected_len, expected_inter) in cases {
        assert_overlap_capacity(&base, &arena, root, expected_len, expected_inter)?;
    }
    Ok(())
}

#[test]
fn multi_root_shared_spilled_dag_reuses_spill_and_respects_switches() -> Result<(), Code> {
    assert!(core::mem::size_of::<super::super::level_params::LevelCache<'_>>() <= 160);
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    for count in [361_u32, 363, 512] {
        let mut chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
        for i in 2..=count {
            let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
            chain = arena.max(chain, p).ok_or(Fail::Nodes)?;
        }
        let succ_chain = arena.succ(chain).ok_or(Fail::Nodes)?;
        let junction = arena.imax(succ_chain, chain).ok_or(Fail::Nodes)?;
        let mut roots = Vec::new();
        for r in 0..200_u32 {
            let extra = arena
                .param(NameId(10_000_u32.saturating_add(r)))
                .ok_or(Fail::Nodes)?;
            let parent = if r % 2 == 0 { chain } else { junction };
            roots.push(arena.max(parent, extra).ok_or(Fail::Nodes)?);
        }
        let base = Meta::new(arena.len(), 4 * 1024 * 1024);
        for switches in [Switches::ALL, Switches::NONE] {
            let mut meta = Meta::over(&base, switches.has(5));
            let first = *roots.first().ok_or(Fail::Invalid)?;
            let first_resolved = super::super::level_params::resolve(
                &arena,
                &meta.sets,
                &mut meta.level_cache,
                meta.max_nodes,
                first,
            )?;
            let expected_first = ref_collect(&arena, first)?;
            match first_resolved {
                Resolved::Owned(owned) => {
                    assert_eq!(owned, expected_first);
                    assert_eq!(owned.capacity(), owned.len());
                }
                _ => return Err(Fail::Invalid.into()),
            }
            let spill_after_first = meta.level_cache.spill_stats();
            let heap_after_first = meta.level_cache.spill_heap_bytes();
            if count <= 361 || switches == Switches::NONE {
                assert_eq!(spill_after_first, (0, 0), "{count} {switches:?}");
                assert_eq!(heap_after_first, 0, "{count} {switches:?}");
            } else {
                assert!(spill_after_first.0 > 0, "{count} {switches:?}");
                assert!(heap_after_first > 0, "{count} {switches:?}");
            }
            for &root in roots.iter().skip(1) {
                compare_walk(&mut meta, &arena, root)?;
                assert_eq!(
                    meta.level_cache.spill_stats(),
                    spill_after_first,
                    "{count} {switches:?}"
                );
            }
            let full_id = meta.level_params(&arena, first)?;
            assert_eq!(meta.sets.get(full_id), Some(expected_first.as_slice()));
            meta.forget();
            assert_eq!(meta.level_cache.spill_stats(), (0, 0));
            assert_eq!(meta.level_cache.spill_heap_bytes(), 0);
        }
    }
    Ok(())
}

#[test]
fn below_spill_inheritance_and_spill_cap_exhaustion_preserve_soundness() -> Result<(), Code> {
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
    let p_c = arena.param(NameId(20_003)).ok_or(Fail::Nodes)?;
    let base_root = arena.max(chain, p_a).ok_or(Fail::Nodes)?;
    let mut base = Meta::new(arena.len(), 4 * 1024 * 1024);
    let base_id = base.level_params(&arena, base_root)?;
    assert_eq!(
        base.sets.get(base_id),
        Some(ref_collect(&arena, base_root)?.as_slice())
    );
    let base_spill = base.level_cache.spill_stats();
    assert!(base_spill.0 > 0);
    assert!(base.level_cache.spill_heap_bytes() > 0);

    let derived_b = arena.max(chain, p_b).ok_or(Fail::Nodes)?;
    let derived_c = arena.max(derived_b, p_c).ok_or(Fail::Nodes)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut over = Meta::over(&base, switches.has(5));
        assert_eq!(over.level_cache.spill_heap_bytes(), 0);
        for lvl in [base_root, chain, derived_b, derived_c] {
            compare_walk(&mut over, &arena, lvl)?;
        }
        assert_eq!(over.level_cache.spill_stats(), (0, 0));
        assert_eq!(over.level_cache.spill_heap_bytes(), 0);
        over.forget();
        assert_eq!(base.level_cache.spill_stats(), base_spill);
        let id = over.level_params(&arena, derived_c)?;
        assert_eq!(
            over.sets.get(id),
            Some(ref_collect(&arena, derived_c)?.as_slice())
        );
    }

    let mut fresh_meta = Meta::new(arena.len(), 4 * 1024 * 1024);
    assert!(fresh_meta.level_cache.force_spill_full_for_test());
    assert!(
        fresh_meta
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(fresh_meta.level_cache.spill_failed());
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    let cap_stats = fresh_meta.level_cache.spill_stats();
    let j1 = arena.max(chain, p_b).ok_or(Fail::Nodes)?;
    let j2 = arena.imax(j1, chain).ok_or(Fail::Nodes)?;
    let root = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    let resolved = super::super::level_params::resolve(
        &arena,
        &fresh_meta.sets,
        &mut fresh_meta.level_cache,
        fresh_meta.max_nodes,
        root,
    )?;
    let expected = ref_collect(&arena, root)?;
    match resolved {
        Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert_eq!(fresh_meta.level_cache.spill_stats(), cap_stats);
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    let root_id = fresh_meta.level_params(&arena, root)?;
    assert_eq!(fresh_meta.sets.get(root_id), Some(expected.as_slice()));
    let reused_root = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    assert_eq!(fresh_meta.level_params(&arena, reused_root)?, root_id);
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    Ok(())
}
