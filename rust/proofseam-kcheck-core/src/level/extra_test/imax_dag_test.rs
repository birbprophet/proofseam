use alloc::vec::Vec;

use super::super::super::{LevelArena, NameId};
use super::super::ref_leq_offset;
use crate::limits::Limits;

#[test]
fn imax_distribution_memoizes_shared_dags_and_short_circuits_monotone() -> Result<(), &'static str>
{
    let mut arena = LevelArena::with_limits(Limits {
        max_steps: 2_000_000,
        max_depth: 512,
        max_nodes: 1 << 16,
    });
    let probe = arena.param(NameId(0)).ok_or("probe")?;
    let base = arena.param(NameId(1)).ok_or("base")?;
    let mut dag = base;
    for step in 0..32_u32 {
        let left_p = arena
            .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("left_p")?;
        let right_p = arena
            .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("right_p")?;
        let left = arena.max(dag, left_p).ok_or("left")?;
        let right = arena.max(dag, right_p).ok_or("right")?;
        dag = arena.max(left, right).ok_or("dag")?;
    }
    let dag_norm = arena.normalize(dag).ok_or("dag_norm")?;
    arena.refuel(50_000);
    assert_eq!(arena.mk_imax(base, dag_norm), Some(dag_norm));
    assert!(!arena.exhausted());

    arena.refuel(1_000_000);
    let dist = arena.mk_imax(probe, dag_norm).ok_or("dist")?;
    assert!(!arena.exhausted());
    let succ_probe = arena.succ(probe).ok_or("succ_probe")?;
    assert!(!arena.leq(succ_probe, dist) && !arena.exhausted());
    assert!(arena.leq(dist, dag_norm) || !arena.leq(probe, dist));

    let mut mix = base;
    for step in 0..24_u32 {
        let left_p = arena
            .param(NameId(200_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("mp")?;
        let right_p = arena
            .param(NameId(201_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("mq")?;
        let guarded = arena.imax(mix, left_p).ok_or("guarded")?;
        let left = arena.max(guarded, right_p).ok_or("ml")?;
        let right = arena.max(guarded, left_p).ok_or("mr")?;
        mix = arena.max(left, right).ok_or("mix")?;
    }
    arena.refuel(1_000_000);
    let mix_norm = arena.normalize(mix).ok_or("mix_norm")?;
    let mix_dist = arena.mk_imax(probe, mix_norm).ok_or("mix_dist")?;
    assert!(!arena.exhausted());
    let zero = arena.zero();
    assert!(arena.leq(zero, mix_dist) && !arena.exhausted());

    for fuel in 0..=8_u64 {
        arena.refuel(fuel);
        let got = arena.mk_imax(probe, dag_norm);
        if arena.exhausted() {
            assert_eq!(got, None, "accepted while exhausted at fuel={fuel}");
        }
    }
    arena.refuel(1_000_000);
    let recovered = arena.mk_imax(probe, dag_norm).ok_or("recovered")?;
    assert_eq!(recovered, dist);
    assert!(!arena.exhausted());

    let mut tiny = LevelArena::new();
    let first = tiny.param(NameId(0)).ok_or("first")?;
    let second = tiny.param(NameId(1)).ok_or("second")?;
    let third = tiny.param(NameId(2)).ok_or("third")?;
    let succ_first = tiny.succ(first).ok_or("succ_first")?;
    let joined = tiny.max(second, third).ok_or("joined")?;
    let im_norm = tiny.mk_imax(first, joined).ok_or("im_norm")?;
    let raw_lhs = tiny.imax(first, joined).ok_or("raw_lhs")?;
    assert!(tiny.is_equiv(raw_lhs, im_norm));
    let lifted_im = tiny.mk_imax(succ_first, joined).ok_or("lifted_im")?;
    let left_im = tiny.mk_imax(succ_first, second).ok_or("left_im")?;
    let right_im = tiny.mk_imax(succ_first, third).ok_or("right_im")?;
    let rhs_split = tiny.mk_max(left_im, right_im).ok_or("rhs_split")?;
    assert!(tiny.is_equiv(lifted_im, rhs_split));
    let first_second = tiny.mk_max(first, second).ok_or("first_second")?;
    assert_eq!(tiny.mk_imax(first, first_second), Some(first_second));
    Ok(())
}

#[test]
fn nested_imax_pos_ids_stay_bounded_across_leaf_and_imax_dags() -> Result<(), &'static str> {
    let mut arena = LevelArena::with_limits(Limits {
        max_steps: 2_000_000,
        max_depth: 512,
        max_nodes: 1 << 16,
    });
    let zero = arena.zero();
    let one = arena.succ(zero).ok_or("one")?;
    let base = arena.param(NameId(1)).ok_or("base")?;
    let guard = arena.param(NameId(2)).ok_or("guard")?;

    let mut d_leaf = one;
    let mut rhs_leaf = arena.imax(base, guard).ok_or("ug")?;
    for step in 0..22_u32 {
        let left_p = arena
            .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("lp")?;
        let right_p = arena
            .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("lq")?;
        let left = arena.imax(d_leaf, left_p).ok_or("ll")?;
        let right = arena.imax(d_leaf, right_p).ok_or("lr")?;
        d_leaf = arena.max(left, right).ok_or("d_leaf")?;
        rhs_leaf = arena.max(rhs_leaf, left_p).ok_or("rlp")?;
        rhs_leaf = arena.max(rhs_leaf, right_p).ok_or("rlq")?;
    }
    arena.refuel(1_000_000);
    let mut leaf_memo = arena
        .build_leq_memo(d_leaf, rhs_leaf, 0)
        .ok_or("leaf_memo")?;
    assert!(arena.leq_offset(d_leaf, 0, 0, &mut leaf_memo));
    assert!(!arena.exhausted());
    assert_eq!(leaf_memo.pos_ids.len(), 1);
    assert!(leaf_memo.leaf_boosts.len() >= 44);
    assert_eq!(leaf_memo.guarded_leaf_params.len(), 1);
    assert!(leaf_memo.guarded_leaf_params.contains(&NameId(1)));

    let mut d_imax = base;
    let mut rhs_imax = zero;
    for step in 0..22_u32 {
        let left_p = arena
            .param(NameId(100_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("ip")?;
        let right_p = arena
            .param(NameId(101_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("iq")?;
        let left = arena.imax(d_imax, left_p).ok_or("il")?;
        let right = arena.imax(d_imax, right_p).ok_or("ir")?;
        d_imax = arena.max(left, right).ok_or("d_imax")?;
        let rhs_left = arena.imax(base, left_p).ok_or("irp")?;
        let rhs_right = arena.imax(base, right_p).ok_or("irq")?;
        rhs_imax = arena.max(rhs_imax, rhs_left).ok_or("rip")?;
        rhs_imax = arena.max(rhs_imax, rhs_right).ok_or("riq")?;
    }
    arena.refuel(1_000_000);
    let mut imax_memo = arena
        .build_leq_memo(d_imax, rhs_imax, 0)
        .ok_or("imax_memo")?;
    assert!(arena.leq_offset(d_imax, 0, 0, &mut imax_memo));
    assert!(!arena.exhausted());
    assert!(imax_memo.pos_ids.len() <= 45);

    let extra = arena.param(NameId(999)).ok_or("extra")?;
    let d_bad = arena.max(d_imax, extra).ok_or("d_bad")?;
    arena.refuel(1_000_000);
    assert!(!arena.leq(d_bad, rhs_imax) && !arena.exhausted());

    for fuel in 0..=20_u64 {
        arena.refuel(fuel);
        let got = arena.leq(d_imax, rhs_imax);
        if arena.exhausted() {
            assert!(!got, "accepted while exhausted at fuel={fuel}");
        }
    }
    Ok(())
}

#[test]
fn guarded_leaf_boost_and_pos_id_cap_match_reference() -> Result<(), &'static str> {
    let mut arena = LevelArena::with_limits(Limits {
        max_steps: 2_000_000,
        max_depth: 512,
        max_nodes: 1 << 16,
    });
    let zero = arena.zero();
    let one = arena.succ(zero).ok_or("one")?;
    let two = arena.succ(one).ok_or("two")?;
    let three = arena.succ(two).ok_or("three")?;
    let base = arena.param(NameId(1)).ok_or("base")?;
    let leaf_p = arena.param(NameId(500)).ok_or("gp")?;
    let guard_q = arena.param(NameId(501)).ok_or("gq")?;
    let inner_im = arena.imax(leaf_p, guard_q).ok_or("inner_im")?;
    let lifted_once = arena.succ(inner_im).ok_or("lifted_once")?;
    let lifted_twice = arena.succ(lifted_once).ok_or("lifted_twice")?;
    let rhs_guarded = arena.max(leaf_p, lifted_twice).ok_or("rhs_guarded")?;
    let three_guarded = arena.imax(three, guard_q).ok_or("three_guarded")?;
    let lhs_guarded = arena.imax(three_guarded, leaf_p).ok_or("lhs_guarded")?;
    let lhs_missing_q = arena.imax(three, leaf_p).ok_or("lhs_missing_q")?;
    let lhs_missing_p = arena.imax(three, guard_q).ok_or("lhs_missing_p")?;
    let one_guarded = arena.imax(one, leaf_p).ok_or("one_guarded")?;
    let lhs_boost_leak = arena.max(one_guarded, one).ok_or("leak")?;
    let rhs_boost_leak = arena.max(leaf_p, guard_q).ok_or("rhs_leak")?;
    let pair_base = arena.max(base, leaf_p).ok_or("pair_base")?;
    let rhs_direct_sub = arena.max(lhs_guarded, pair_base).ok_or("rds")?;
    let lhs_direct_sub = arena.max(lhs_guarded, base).ok_or("lds")?;
    for (lhs, rhs) in [
        (lhs_guarded, rhs_guarded),
        (lhs_missing_q, rhs_guarded),
        (lhs_missing_p, rhs_guarded),
        (lhs_boost_leak, rhs_boost_leak),
        (lhs_direct_sub, rhs_direct_sub),
        (rhs_guarded, lhs_guarded),
    ] {
        for offset in [0_u32, 1, 2, u32::MAX] {
            arena.refuel(1_000_000);
            let expected = ref_leq_offset(&mut arena, lhs, offset, rhs, &mut Vec::new());
            assert!(!arena.exhausted());
            arena.refuel(1_000_000);
            let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("memo")?;
            let actual = arena.leq_offset(lhs, offset, 0, &mut memo);
            assert!(!arena.exhausted());
            assert_eq!(actual, expected, "{lhs:?} +{offset} <= {rhs:?}");
        }
    }
    arena.refuel(1_000_000);
    let guarded_memo = arena
        .build_leq_memo(lhs_guarded, rhs_guarded, 0)
        .ok_or("gmemo")?;
    assert!(guarded_memo.guarded_leaf_params.contains(&NameId(500)));
    assert!(!guarded_memo.leaf_boosts.contains_key(&NameId(500)));

    let mut cap_memo = arena
        .build_leq_memo(lhs_guarded, rhs_guarded, 0)
        .ok_or("cap_memo")?;
    for idx in 1..super::super::super::MAX_POS_IDS {
        let key = alloc::vec![NameId(
            10_000_u32.saturating_add(u32::try_from(idx).unwrap_or(0))
        )];
        cap_memo
            .pos_ids
            .insert(key, u32::try_from(idx).unwrap_or(0));
    }
    assert_eq!(cap_memo.pos_ids.len(), super::super::super::MAX_POS_IDS);
    assert!(cap_memo.push_positive(NameId(501), 0, 0).is_none());
    assert_eq!(cap_memo.positive, Vec::new());
    assert!(cap_memo.positive_depth.is_empty());

    let mut deep_d = two;
    let mut leaves = zero;
    for step in 0..20_u32 {
        let left_p = arena
            .param(NameId(700_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("glp")?;
        let right_p = arena
            .param(NameId(701_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("glq")?;
        let left = arena.imax(deep_d, left_p).ok_or("gll")?;
        let right = arena.imax(deep_d, right_p).ok_or("glr")?;
        deep_d = arena.max(left, right).ok_or("deep_d")?;
        let succ_left = arena.succ(left_p).ok_or("sl")?;
        let succ_right = arena.succ(right_p).ok_or("sr")?;
        leaves = arena.max(leaves, succ_left).ok_or("l1")?;
        leaves = arena.max(leaves, succ_right).ok_or("l2")?;
    }
    let guarded_lhs = arena.imax(deep_d, guard_q).ok_or("guarded_lhs")?;
    let guarded_rhs = arena.imax(leaves, guard_q).ok_or("guarded_rhs")?;
    arena.refuel(1_000_000);
    let mut deep_memo = arena
        .build_leq_memo(guarded_lhs, guarded_rhs, 0)
        .ok_or("deep_memo")?;
    assert!(arena.leq_offset(guarded_lhs, 0, 0, &mut deep_memo));
    assert!(!arena.exhausted());
    assert!(deep_memo.pos_ids.len() <= 512);
    Ok(())
}
