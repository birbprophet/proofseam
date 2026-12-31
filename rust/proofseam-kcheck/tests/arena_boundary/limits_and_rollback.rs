use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::{Limits, payload_limit};
use proofseam_kcheck_core::nat::Nat;

use super::dag_and_nat::Rng;
use super::model::{snapshot_expr_arena, snapshot_level_arena};
use super::{Result, SEED_COUNT, seed_count};

#[derive(Default)]
pub(crate) struct ArenaCoverage {
    pub(crate) export_cap_rejections: usize,
    pub(crate) session_cap_rejections: usize,
    pub(crate) invalid_child_rejections: usize,
    pub(crate) payload_cap_rejections: usize,
    pub(crate) height_cap_rejections: usize,
    pub(crate) name_cap_rejections: usize,
    pub(crate) dedup_hits_at_cap: usize,
    pub(crate) rollback_cycles: usize,
    pub(crate) evicted_ids_verified_none: usize,
}

pub(crate) fn check_name_table_limits(
    seed: u32,
    rng: &mut Rng,
    cov: &mut ArenaCoverage) -> Result<(,
)> {
    let name_cap = rng.below(16).saturating_add(8);
    let mut names = NameTable::with_max_bytes(name_cap);
    let mut kept_names = Vec::new();
    let mut used_bytes = 0_usize;
    for idx in 0..8_u32 {
        let text = format!("k{seed}_{idx}");
        let before_len = names.len();
        if used_bytes.saturating_add(text.len()) <= name_cap {
            let id = names.intern(&text).ok_or("expected name intern")?;
            used_bytes = used_bytes.saturating_add(text.len());
            kept_names.push((id, text));
        } else {
            assert_eq!(names.intern(&text), None);
            assert_eq!(names.len(), before_len);
            cov.name_cap_rejections = cov.name_cap_rejections.saturating_add(1);
        }
    }
    for (id, text) in &kept_names {
        assert_eq!(names.get(*id), Some(text.as_str()));
        assert_eq!(names.lookup(text), Some(*id));
        assert_eq!(names.intern(text), Some(*id));
    }
    Ok(())
}

pub(crate) struct ExportFixture<'a> {
    pub(crate) seed: u32,
    pub(crate) total_cap: u32,
    pub(crate) session_cap: u32,
    pub(crate) ids: &'a [(ExprId, u32)],
    pub(crate) snapshot: &'a [Expr],
    pub(crate) closed: &'a [bool],
}

pub(crate) fn allocate_random_session_node(
    seed: u32,
    round: u32,
    step: u32,
    rng: &mut Rng,
    dual: &mut ExprArena,
) -> Result<ExprId> {
    let allocated = match rng.below(4) {
        0 => dual.fvar(FVarId(
            seed.saturating_mul(10_000)
                .saturating_add(round.saturating_mul(512))
                .saturating_add(step),
        )),
        1 => {
            let lhs = ExprId(u32::try_from(rng.below(dual.len()))?);
            let rhs = ExprId(u32::try_from(rng.below(dual.len()))?);
            dual.app(lhs, rhs)
        }
        2 => {
            let ty = ExprId(u32::try_from(rng.below(dual.len()))?);
            let body = ExprId(u32::try_from(rng.below(dual.len()))?);
            dual.lam(NameId(0), ty, body, BinderInfo::Default)
        }
        _ => {
            let lit = Nat::from_u64(
                u64::from(seed)
                    .saturating_mul(100_000)
                    .saturating_add(u64::from(round).saturating_mul(1024))
                    .saturating_add(u64::from(step)),
            );
            dual.nat_lit(lit)
        }
    };
    allocated.ok_or_else(|| "valid randomized session allocation failed".into())
}

pub(crate) fn check_expr_session_round(
    round: u32,
    rng: &mut Rng,
    dual: &mut ExprArena,
    fixture: &ExportFixture<'_>,
    cov: &mut ArenaCoverage,
) -> Result<()> {
    let seed = fixture.seed;
    let export_len = fixture.snapshot.len();
    let mark = dual.open_scope();
    let mut session_ids = Vec::new();
    let mut step = 0_u32;

    assert!(!dual.is_full());
    session_ids.push(allocate_random_session_node(seed, round, step, rng, dual)?);
    step = step.saturating_add(1);

    assert!(!dual.is_full());
    let spare_snap = snapshot_expr_arena(dual);
    let oob_id = ExprId(u32::try_from(dual.len().saturating_add(5))?);
    assert_eq!(dual.app(ExprId(0), oob_id), None);
    assert_eq!(snapshot_expr_arena(dual), spare_snap);
    cov.invalid_child_rejections = cov.invalid_child_rejections.saturating_add(1);

    assert!(!dual.is_full());
    let huge_str = "x".repeat(payload_limit(fixture.total_cap).saturating_add(1));
    assert_eq!(dual.str_lit(huge_str), None);
    assert_eq!(snapshot_expr_arena(dual), spare_snap);
    cov.payload_cap_rejections = cov.payload_cap_rejections.saturating_add(1);

    while !dual.is_full() {
        assert!(
            step < 256,
            "randomized session allocations did not fill arena"
        );
        session_ids.push(allocate_random_session_node(seed, round, step, rng, dual)?);
        step = step.saturating_add(1);
    }
    assert!(dual.is_full());
    assert_eq!(
        dual.len().saturating_sub(export_len),
        usize::try_from(fixture.session_cap)?
    );
    let full_snap = snapshot_expr_arena(dual);
    assert_eq!(dual.bvar(999_999_u32.saturating_sub(seed)), None);
    assert_eq!(snapshot_expr_arena(dual), full_snap);
    cov.session_cap_rejections = cov.session_cap_rejections.saturating_add(1);

    for &(id, k) in fixture.ids {
        assert_eq!(dual.bvar(k), Some(id));
    }

    let mut foreign = ExprArena::with_max_nodes(fixture.total_cap);
    let bad_mark = foreign.open_scope();
    let mut probe = dual.clone();
    assert_eq!(probe.close_scope(bad_mark), None);
    assert_eq!(snapshot_expr_arena(&probe), full_snap);

    let pre_close_len = dual.len();
    assert!(dual.close_scope(mark).is_some());
    assert_eq!(dual.close_scope(mark), None);
    assert_eq!(dual.len(), export_len);
    assert_eq!(snapshot_expr_arena(dual), fixture.snapshot);
    for (&(id, _), &was_closed) in fixture.ids.iter().zip(fixture.closed.iter()) {
        assert_eq!(dual.is_closed(id), was_closed);
    }
    for evicted in export_len..pre_close_len {
        assert_eq!(dual.get(ExprId(u32::try_from(evicted)?)), None);
        cov.evicted_ids_verified_none = cov.evicted_ids_verified_none.saturating_add(1);
    }
    assert_ne!(session_ids.len(), 0);
    cov.rollback_cycles = cov.rollback_cycles.saturating_add(1);
    Ok(())
}

pub(crate) fn check_level_limits_and_rollback(
    rng: &mut Rng,
    total_cap: u32,
    cov: &mut ArenaCoverage,
) -> Result<()> {
    let max_height = u32::try_from(rng.below(3).saturating_add(3))?;
    let mut levels = LevelArena::with_limits(Limits {
        max_nodes: total_cap.saturating_add(max_height).saturating_add(16),
        max_depth: max_height,
        ..Limits::DEFAULT
    });
    let p0 = levels.param(NameId(1)).ok_or("p0")?;
    let p1 = levels.param(NameId(2)).ok_or("p1")?;
    let m0 = levels.max(p0, p1).ok_or("m0")?;
    let exp_lvl_len = levels.len();
    let exp_lvl_snap = snapshot_level_arena(&levels);

    let s_lvl = levels.max(p1, p0).ok_or("s_lvl")?;
    assert!(levels.is_equiv(m0, s_lvl));
    let mut tall = p0;
    for _ in 0..max_height {
        tall = levels.succ(tall).ok_or("tall succ")?;
    }
    let before_tall_fail = snapshot_level_arena(&levels);
    assert_eq!(levels.succ(tall), None);
    assert_eq!(snapshot_level_arena(&levels), before_tall_fail);
    cov.height_cap_rejections = cov.height_cap_rejections.saturating_add(1);

    let mut capped_lvls = LevelArena::with_limits(Limits {
        max_nodes: 3,
        ..Limits::DEFAULT
    });
    let cp0 = capped_lvls.param(NameId(1)).ok_or("cp0")?;
    let cp1 = capped_lvls.param(NameId(2)).ok_or("cp1")?;
    let before_lvl_cap = snapshot_level_arena(&capped_lvls);
    assert_eq!(capped_lvls.param(NameId(3)), None);
    assert_eq!(snapshot_level_arena(&capped_lvls), before_lvl_cap);
    assert_eq!(capped_lvls.param(NameId(1)), Some(cp0));
    assert_eq!(capped_lvls.param(NameId(2)), Some(cp1));

    let oob_lvl = LevelId(u32::try_from(levels.len().saturating_add(7))?);
    assert_eq!(levels.succ(oob_lvl), None);
    assert_eq!(snapshot_level_arena(&levels), before_tall_fail);

    let before_rb_len = levels.len();
    assert!(levels.rollback(exp_lvl_len).is_some());
    assert_eq!(levels.len(), exp_lvl_len);
    assert_eq!(snapshot_level_arena(&levels), exp_lvl_snap);
    for evicted in exp_lvl_len..before_rb_len {
        assert_eq!(levels.get(LevelId(u32::try_from(evicted)?)), None);
    }
    assert!(levels.is_equiv(m0, m0));
    assert_eq!(levels.max(p0, p1), Some(m0));
    Ok(())
}

pub(crate) fn multi_seed_differential_arena_limits_and_rollback() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut cov = ArenaCoverage::default();
    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed.wrapping_add(20_000));
        check_name_table_limits(seed, &mut rng, &mut cov)?;

        let export_cap = u32::try_from(rng.below(5).saturating_add(3))?;
        let session_cap = u32::try_from(rng.below(5).saturating_add(2))?;
        let total_cap = export_cap.saturating_add(session_cap);
        let mut export_only = ExprArena::with_max_nodes(export_cap);
        let mut dual = ExprArena::with_max_nodes(total_cap);

        let mut export_ids = Vec::new();
        for idx in 0..export_cap {
            let key = idx.saturating_add(seed.saturating_mul(100));
            let id_a = export_only.bvar(key).ok_or("export_only bvar")?;
            let id_b = dual.bvar(key).ok_or("dual bvar")?;
            assert_eq!(id_a, id_b);
            export_ids.push((id_a, key));
        }
        assert!(export_only.is_full());
        let exp_snap_only = snapshot_expr_arena(&export_only);
        assert_eq!(export_only.bvar(u32::MAX.saturating_sub(seed)), None);
        assert_eq!(snapshot_expr_arena(&export_only), exp_snap_only);
        cov.export_cap_rejections = cov.export_cap_rejections.saturating_add(1);
        for &(id, key) in &export_ids {
            assert_eq!(export_only.bvar(key), Some(id));
            cov.dedup_hits_at_cap = cov.dedup_hits_at_cap.saturating_add(1);
        }

        let export_snapshot = snapshot_expr_arena(&dual);
        let export_closed: Vec<bool> = export_ids
            .iter()
            .map(|&(id, _)| dual.is_closed(id))
            .collect();
        let fixture = ExportFixture {
            seed,
            total_cap,
            session_cap,
            ids: &export_ids,
            snapshot: &export_snapshot,
            closed: &export_closed,
        };
        for round in 0..3_u32 {
            check_expr_session_round(round, &mut rng, &mut dual, &fixture, &mut cov)?;
        }
        check_level_limits_and_rollback(&mut rng, total_cap, &mut cov)?;
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.export_cap_rejections >= seeds_usize);
    assert!(cov.session_cap_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.invalid_child_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.payload_cap_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.height_cap_rejections >= seeds_usize);
    assert!(cov.name_cap_rejections >= seeds_usize);
    assert!(cov.dedup_hits_at_cap >= seeds_usize.saturating_mul(3));
    assert!(cov.rollback_cycles >= seeds_usize.saturating_mul(3));
    assert!(cov.evicted_ids_verified_none >= seeds_usize.saturating_mul(6));
    Ok(())
}
