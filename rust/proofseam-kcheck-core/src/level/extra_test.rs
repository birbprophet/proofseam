use alloc::vec::Vec;

use super::super::{LevelArena, LevelId, NameId};
use super::{Draw, ref_leq_offset};
use crate::limits::Limits;

#[test]
fn fuel_exhaustion_and_rollback_never_poison_level_memo() -> Result<(), &'static str> {
    let mut arena = LevelArena::with_limits(Limits {
        max_steps: 0,
        max_depth: 512,
        max_nodes: 1 << 12,
    });
    let eu = arena.param(NameId(1)).ok_or("eu")?;
    let ev = arena.param(NameId(2)).ok_or("ev")?;
    let em = arena.max(eu, ev).ok_or("em")?;
    assert!(!arena.leq(eu, em) && arena.exhausted());
    arena.refuel(1);
    assert!(!arena.leq(eu, em) && arena.exhausted());
    arena.refuel(100);
    assert!(arena.leq(eu, em) && !arena.exhausted());
    let mark = arena.len();
    let ex = arena.imax(em, eu).ok_or("ex")?;
    assert!(arena.leq(ex, em) && !arena.exhausted());
    arena.rollback(mark).ok_or("rollback")?;
    let ey = arena.max(ev, eu).ok_or("ey")?;
    assert!(arena.leq(ey, em) && !arena.exhausted());

    let mut fuel_arena = LevelArena::with_limits(Limits {
        max_steps: 100,
        max_depth: 512,
        max_nodes: 1 << 12,
    });
    let fu = fuel_arena.param(NameId(1)).ok_or("fu")?;
    let fv = fuel_arena.param(NameId(2)).ok_or("fv")?;
    let fw = fuel_arena.param(NameId(3)).ok_or("fw")?;
    let fm1 = fuel_arena.max(fu, fv).ok_or("fm1")?;
    let fm2 = fuel_arena.max(fu, fw).ok_or("fm2")?;
    let f_rhs = fuel_arena.max(fm1, fm2).ok_or("f_rhs")?;
    let mut f_memo = fuel_arena.build_leq_memo(fw, f_rhs, 0).ok_or("f_memo")?;
    fuel_arena.refuel(2);
    assert!(
        fuel_arena
            .covers_max_offset_dep(f_rhs, Some(NameId(3)), 0, &mut f_memo)
            .is_none()
    );
    assert!(fuel_arena.exhausted());
    fuel_arena.refuel(100);
    assert_eq!(
        fuel_arena
            .covers_max_offset_dep(f_rhs, Some(NameId(3)), 0, &mut f_memo)
            .and_then(|(off, _)| off),
        Some(0)
    );
    assert!(!fuel_arena.exhausted());
    let f_lhs = fuel_arena.max(fw, fu).ok_or("f_lhs")?;
    let mut f_leq_memo = fuel_arena
        .build_leq_memo(f_lhs, f_rhs, 0)
        .ok_or("f_leq_memo")?;
    fuel_arena.refuel(2);
    assert!(!fuel_arena.leq_offset(f_lhs, 0, 0, &mut f_leq_memo));
    assert!(fuel_arena.exhausted());
    fuel_arena.refuel(100);
    assert!(fuel_arena.leq_offset(f_lhs, 0, 0, &mut f_leq_memo));
    assert!(!fuel_arena.exhausted());
    Ok(())
}

#[test]
fn nonzero_offset_and_malformed_imax_equality_match_reference() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let param_p = arena.param(NameId(1)).ok_or("p")?;
    let param_q = arena.param(NameId(2)).ok_or("q")?;
    let succ_p = arena.succ(param_p).ok_or("sp")?;
    let imax_sp_p = arena.imax(succ_p, param_p).ok_or("im1")?;
    let imax_sp_q = arena.imax(succ_p, param_q).ok_or("im2")?;
    let guarded_rhs = arena.max(imax_sp_p, imax_sp_q).ok_or("rhs")?;
    for offset in 0..=3_u32 {
        arena.refuel(1 << 16);
        let expected = ref_leq_offset(&mut arena, param_p, offset, guarded_rhs, &mut Vec::new());
        arena.refuel(1 << 16);
        let mut memo_exact = arena
            .build_leq_memo(param_p, guarded_rhs, offset)
            .ok_or("memo_exact")?;
        let actual_exact = arena.leq_offset(param_p, offset, 0, &mut memo_exact);
        assert_eq!(actual_exact, expected, "exact offset={offset}");
        assert!(!arena.exhausted());
        arena.refuel(1 << 16);
        let mut memo_zero = arena
            .build_leq_memo(param_p, guarded_rhs, 0)
            .ok_or("memo_zero")?;
        let actual_zero = arena.leq_offset(param_p, offset, 0, &mut memo_zero);
        assert_eq!(actual_zero, expected, "zero-init offset={offset}");
        assert!(!arena.exhausted());
    }
    arena.refuel(1 << 16);
    assert!(!arena.leq(succ_p, guarded_rhs));

    let zero = arena.zero();
    let bad = arena.imax(param_p, zero).ok_or("bad")?;
    let max_bad_zero = arena.max(bad, zero).ok_or("mbz")?;
    arena.refuel(1 << 16);
    let expected_bad = ref_leq_offset(&mut arena, max_bad_zero, 0, bad, &mut Vec::new());
    assert!(expected_bad);
    arena.refuel(1 << 16);
    assert!(arena.leq_normalized(max_bad_zero, bad));
    assert!(!arena.exhausted());
    let succ_bad = arena.succ(bad).ok_or("sbad")?;
    let lifted_bad_join = arena.max(succ_bad, zero).ok_or("msbz")?;
    arena.refuel(1 << 16);
    assert!(!ref_leq_offset(
        &mut arena,
        lifted_bad_join,
        0,
        bad,
        &mut Vec::new()
    ));
    arena.refuel(1 << 16);
    assert!(!arena.leq_normalized(lifted_bad_join, bad));
    assert!(!arena.exhausted());

    let mut draw = Draw(0x0f5e_7f02);
    let mut nodes = alloc::vec![param_p, param_q, succ_p, guarded_rhs, bad, max_bad_zero];
    for _ in 0..24 {
        let term = draw.term(3);
        nodes.push(term.build(&mut arena).ok_or("build")?);
    }
    for &lhs in &nodes {
        for &rhs in &nodes {
            for offset in 0..=2_u32 {
                arena.refuel(1 << 16);
                let expected = ref_leq_offset(&mut arena, lhs, offset, rhs, &mut Vec::new());
                assert!(!arena.exhausted());
                arena.refuel(1 << 16);
                let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("fuzz_memo")?;
                let actual = arena.leq_offset(lhs, offset, 0, &mut memo);
                assert!(!arena.exhausted());
                assert_eq!(actual, expected, "{lhs:?} +{offset} <= {rhs:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn balanced_max_tree_exhausts_fuel_during_prepass() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let mut layer = Vec::new();
    for index in 0..64_u32 {
        layer.push(
            arena
                .param(NameId(index.saturating_add(1)))
                .ok_or("param")?,
        );
    }
    let target = *layer.first().ok_or("target")?;
    while layer.len() > 1 {
        let mut next = Vec::new();
        let mut iter = layer.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(arena.max(left, right).ok_or("join")?);
            } else {
                next.push(left);
            }
        }
        layer = next;
    }
    let root = *layer.first().ok_or("root")?;
    arena.refuel(1);
    assert!(!arena.leq_normalized(target, root));
    assert!(arena.exhausted());
    arena.refuel(5);
    assert!(!arena.leq_normalized(target, root));
    assert!(arena.exhausted());
    arena.refuel(1 << 16);
    assert!(arena.leq_normalized(target, root));
    assert!(!arena.exhausted());

    let mut wide_lhs = target;
    for index in 1..32_u32 {
        let extra = arena
            .param(NameId(index.saturating_add(1)))
            .ok_or("extra")?;
        wide_lhs = arena.max(wide_lhs, extra).ok_or("wide")?;
    }
    let mut memo = {
        arena.refuel(1 << 16);
        arena.build_leq_memo(wide_lhs, root, 0).ok_or("wide_memo")?
    };
    arena.refuel(2);
    assert!(arena.lhs_is_well_formed(wide_lhs, &mut memo).is_none());
    assert!(arena.exhausted());
    Ok(())
}

fn assert_fast_matches_offset(
    arena: &mut LevelArena,
    lhs: LevelId,
    offset: u32,
    rhs: LevelId,
) -> Result<(), &'static str> {
    arena.refuel(1 << 18);
    let expected = ref_leq_offset(arena, lhs, offset, rhs, &mut Vec::new());
    assert!(!arena.exhausted(), "ref exhausted");
    arena.refuel(1 << 18);
    let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("memo")?;
    let memo_actual = arena.leq_offset(lhs, offset, 0, &mut memo);
    assert!(!arena.exhausted(), "memo exhausted");
    assert_eq!(memo_actual, expected, "memo {lhs:?} +{offset} <= {rhs:?}");
    arena.refuel(1 << 18);
    let mut positive = [NameId(0); super::super::FAST_POSITIVE_CAP];
    let mut pos_len = 0_usize;
    if arena
        .get_meta(lhs)
        .is_some_and(|m| m.height <= super::super::FAST_IMAX_HEIGHT)
        && arena
            .get_meta(rhs)
            .is_some_and(|m| m.height <= super::super::FAST_IMAX_HEIGHT)
    {
        let fast_actual = arena.leq_offset_fast(lhs, offset, rhs, &mut positive, &mut pos_len);
        assert!(!arena.exhausted(), "fast exhausted");
        assert_eq!(fast_actual, expected, "fast {lhs:?} +{offset} <= {rhs:?}");
        assert_eq!(pos_len, 0, "positive stack leaked");
    }
    if offset == 0 {
        arena.refuel(1 << 18);
        let leq_actual = arena.leq_normalized(lhs, rhs);
        assert!(!arena.exhausted(), "leq_normalized exhausted");
        assert_eq!(leq_actual, expected, "leq {lhs:?} <= {rhs:?}");
    }
    Ok(())
}

#[test]
fn fast_leq_matches_memoized_and_reference_across_offsets_and_fuel() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let zero = arena.zero();
    let mut params = Vec::new();
    for idx in 0..12_u32 {
        params.push(arena.param(NameId(idx)).ok_or("param")?);
    }
    let u = *params.first().ok_or("u")?;
    let v = *params.get(1).ok_or("v")?;
    let w = *params.get(2).ok_or("w")?;
    let one = arena.succ(zero).ok_or("one")?;
    let su = arena.succ(u).ok_or("su")?;
    let bad_z = arena.imax(u, zero).ok_or("bad_z")?;
    let bad_1 = arena.imax(u, one).ok_or("bad_1")?;
    let uv = arena.max(u, v).ok_or("uv")?;
    let bad_m = arena.imax(u, uv).ok_or("bad_m")?;
    let mut deep_pos = u;
    let mut all_guard_max = u;
    for &p in params.iter().skip(1) {
        deep_pos = arena.imax(deep_pos, p).ok_or("deep_pos")?;
        all_guard_max = arena.max(all_guard_max, p).ok_or("all_guard_max")?;
    }
    let mut missing_guard_max = u;
    for &p in params.iter().skip(2) {
        missing_guard_max = arena.max(missing_guard_max, p).ok_or("missing_guard_max")?;
    }
    let mut nodes = alloc::vec![
        zero,
        u,
        v,
        w,
        one,
        su,
        bad_z,
        bad_1,
        bad_m,
        deep_pos,
        all_guard_max,
        missing_guard_max,
    ];
    let mut draw = Draw(0xfa57_1e90);
    for _ in 0..48 {
        let term = draw.term(3);
        nodes.push(term.build(&mut arena).ok_or("term")?);
    }
    for &lhs in &nodes {
        for &rhs in &nodes {
            for offset in [0_u32, 1, 2, 3, u32::MAX] {
                assert_fast_matches_offset(&mut arena, lhs, offset, rhs)?;
            }
        }
    }
    arena.refuel(1 << 18);
    assert!(arena.leq_normalized(deep_pos, all_guard_max) && !arena.exhausted());
    arena.refuel(1 << 18);
    assert!(!arena.leq_normalized(deep_pos, missing_guard_max) && !arena.exhausted());
    for fuel in 0..=16_u64 {
        arena.refuel(fuel);
        let got = arena.leq_normalized(deep_pos, all_guard_max);
        if arena.exhausted() {
            assert!(!got, "accepted while exhausted at fuel={fuel}");
        }
    }
    let mut dag = u;
    for _ in 0..80_u32 {
        let lifted = arena.succ(dag).ok_or("dag_succ")?;
        let guarded = arena.imax(lifted, v).ok_or("dag_imax")?;
        dag = arena.max(dag, guarded).ok_or("dag_max")?;
    }
    let dag_succ = arena.succ(dag).ok_or("dag_top_succ")?;
    arena.refuel(1 << 20);
    assert!(arena.leq_normalized(dag, dag_succ) && !arena.exhausted());
    arena.refuel(1 << 20);
    assert!(!arena.leq_normalized(dag_succ, dag) && !arena.exhausted());
    Ok(())
}

#[test]
fn max_only_fast_matches_reference_across_deep_chains_and_overflow() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let zero = arena.zero();
    let mut params = Vec::new();
    for idx in 0..70_u32 {
        params.push(arena.param(NameId(idx)).ok_or("p")?);
    }
    let mut chain63 = *params.first().ok_or("p0")?;
    for (idx, &p) in params.iter().enumerate().skip(1).take(62) {
        let lifted = if idx % 5 == 0 {
            arena.succ(p).ok_or("lp")?
        } else {
            p
        };
        chain63 = arena.max(lifted, chain63).ok_or("chain63")?;
    }
    let mut reordered = *params.get(62).ok_or("p62")?;
    for idx in (0..62_usize).rev() {
        let p = *params.get(idx).ok_or("pr")?;
        let lifted = if idx > 0 && idx % 5 == 0 {
            arena.succ(p).ok_or("lr")?
        } else {
            p
        };
        reordered = arena.max(reordered, lifted).ok_or("reordered")?;
    }
    let p5 = *params.get(5).ok_or("p5")?;
    let p69 = *params.get(69).ok_or("p69")?;
    let chain63_plus_extra = arena.max(chain63, p69).ok_or("extra")?;
    let sp5 = arena.succ(p5).ok_or("sp5")?;
    let p5_plus_2 = arena.succ(sp5).ok_or("p5_plus_2")?;
    let sp6 = arena.succ(*params.get(6).ok_or("p6")?).ok_or("sp6")?;
    for (lhs, off, rhs, expected) in [
        (chain63, 0_u32, reordered, true),
        (reordered, 0, chain63, true),
        (chain63, 0, chain63_plus_extra, true),
        (chain63_plus_extra, 0, chain63, false),
        (sp5, 0, chain63, true),
        (p5_plus_2, 0, chain63, false),
        (sp6, 0, chain63, false),
        (p5, 1, chain63, true),
        (p5, 2, chain63, false),
        (zero, 1, chain63, true),
        (zero, 2, chain63, false),
        (sp5, u32::MAX, chain63, false),
    ] {
        arena.refuel(1 << 18);
        assert_eq!(arena.leq_max_only(lhs, off, rhs), expected);
        assert!(!arena.exhausted());
        arena.refuel(1 << 18);
        let mut memo = arena.build_leq_memo(lhs, rhs, off).ok_or("memo")?;
        assert_eq!(arena.leq_offset(lhs, off, 0, &mut memo), expected);
        assert!(!arena.exhausted());
    }
    let mut chain69 = *params.first().ok_or("c0")?;
    for &p in params.iter().skip(1) {
        chain69 = arena.max(chain69, p).ok_or("chain69")?;
    }
    arena.refuel(1 << 18);
    assert!(arena.leq_max_only(chain69, 0, chain69));
    assert!(!arena.exhausted());
    let mut chain69_rev = *params.get(69).ok_or("r69")?;
    for idx in (0..69_usize).rev() {
        let p = *params.get(idx).ok_or("rp")?;
        chain69_rev = arena.max(chain69_rev, p).ok_or("chain69_rev")?;
    }
    arena.refuel(1 << 18);
    assert!(arena.leq_max_only(chain69, 0, chain69_rev));
    assert!(!arena.exhausted());
    let chain69_missing = arena.max(*params.first().ok_or("m0")?, p69).ok_or("m")?;
    arena.refuel(1 << 18);
    assert!(!arena.leq_max_only(chain69, 0, chain69_missing));
    assert!(!arena.exhausted());
    let bad_imax = arena.imax(p5, zero).ok_or("bad_imax")?;
    let with_imax = arena.max(chain63, bad_imax).ok_or("with_imax")?;
    arena.refuel(1 << 18);
    assert!(!arena.leq_normalized(with_imax, chain63));
    assert!(!arena.exhausted());
    arena.refuel(1 << 18);
    assert!(arena.leq_normalized(chain63, with_imax));
    assert!(!arena.exhausted());
    for fuel in 0..=12_u64 {
        arena.refuel(fuel);
        let got = arena.leq_normalized(chain63, reordered);
        assert!(!got && arena.exhausted(), "fuel={fuel}");
    }
    Ok(())
}

#[test]
fn fast_paths_never_double_charge_fuel_against_base_counterexamples() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let mut layer = Vec::new();
    for idx in 0..64_u32 {
        layer.push(arena.param(NameId(idx.saturating_add(1))).ok_or("p")?);
    }
    let last_param = *layer.last().ok_or("last")?;
    while layer.len() > 1 {
        let mut next = Vec::new();
        let mut iter = layer.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(arena.max(left, right).ok_or("join")?);
            } else {
                next.push(left);
            }
        }
        layer = next;
    }
    arena.refuel(1 << 20);
    let balanced64 = arena
        .normalize(*layer.first().ok_or("balanced64")?)
        .ok_or("norm_balanced64")?;
    arena.refuel(300);
    let accepted_balanced = arena.leq(last_param, balanced64);
    assert!(accepted_balanced && !arena.exhausted());
    assert!(300_u64.saturating_sub(arena.fuel) <= 258);

    let u = arena.param(NameId(100)).ok_or("u")?;
    let mut dag = u;
    for step in 0..8_u32 {
        let x = arena
            .param(NameId(200_u32.saturating_add(step)))
            .ok_or("x")?;
        let y = arena
            .param(NameId(300_u32.saturating_add(step)))
            .ok_or("y")?;
        let left = arena.max(dag, x).ok_or("l")?;
        let right = arena.max(dag, y).ok_or("r")?;
        dag = arena.max(left, right).ok_or("d")?;
    }
    arena.refuel(1 << 20);
    let dag = arena.normalize(dag).ok_or("norm_dag")?;
    arena.refuel(300);
    let accepted_dag = arena.leq(u, dag);
    assert!(accepted_dag && !arena.exhausted());
    assert!(300_u64.saturating_sub(arena.fuel) <= 94);

    let mut offset_dag = u;
    for _ in 0..80_u32 {
        let lifted = arena.succ(offset_dag).ok_or("lifted")?;
        offset_dag = arena.max(offset_dag, lifted).ok_or("odag")?;
    }
    arena.refuel(1 << 20);
    let offset_dag = arena.normalize(offset_dag).ok_or("norm_odag")?;
    let raw_top = arena.succ(offset_dag).ok_or("top")?;
    let top = arena.normalize(raw_top).ok_or("norm_top")?;
    arena.refuel(1_000);
    assert!(arena.leq(offset_dag, top) && !arena.exhausted());
    assert!(1_000_u64.saturating_sub(arena.fuel) <= 400);
    arena.refuel(10);
    assert!(!arena.leq(offset_dag, top) && arena.exhausted());

    let mut spill_dag = u;
    for step in 0..72_u32 {
        let fresh = arena
            .param(NameId(500_u32.saturating_add(step)))
            .ok_or("f")?;
        let lifted = arena.succ(spill_dag).ok_or("sl")?;
        let joined = arena.max(lifted, fresh).ok_or("sj")?;
        spill_dag = arena.max(spill_dag, joined).ok_or("sd")?;
    }
    arena.refuel(1 << 20);
    let spill_dag = arena.normalize(spill_dag).ok_or("norm_sdag")?;
    arena.refuel(1_000);
    assert!(arena.leq_normalized(u, spill_dag) && !arena.exhausted());
    assert!(1_000_u64.saturating_sub(arena.fuel) <= 400);
    arena.refuel(5);
    assert!(!arena.leq_normalized(u, spill_dag) && arena.exhausted());
    Ok(())
}

#[test]
fn name_table_hash_covers_every_byte_and_preserves_anonymous_across_growth() {
    for len in 0..=96_usize {
        let base = alloc::vec![b'a'; len];
        let base_str = core::str::from_utf8(&base).unwrap_or("");
        let base_hash = super::super::hash_name(base_str);
        for pos in 0..len {
            let mut mutated = base.clone();
            if let Some(byte) = mutated.get_mut(pos) {
                *byte = b'b';
            }
            let mutated_str = core::str::from_utf8(&mutated).unwrap_or("");
            assert_ne!(
                super::super::hash_name(mutated_str),
                base_hash,
                "len={len} pos={pos} ignored"
            );
        }
    }
    let mut table = super::super::NameTable::with_max_bytes(1 << 20);
    let mut model = alloc::collections::BTreeMap::new();
    let mut ordered = Vec::new();
    assert_eq!(table.intern(""), Some(NameId(0)));
    assert_eq!(table.lookup(""), Some(NameId(0)));
    assert_eq!(table.get(NameId(0)), Some(""));
    model.insert(alloc::string::String::new(), NameId(0));
    ordered.push(alloc::string::String::new());
    for i in 1..2_500_usize {
        let seg = alloc::format!("Mathlib.Algebra.Group.Defs.name_{i}_tail");
        let id = table.intern(&seg);
        let expected = NameId(u32::try_from(i).unwrap_or(u32::MAX));
        assert_eq!(id, Some(expected));
        assert_eq!(table.intern(&seg), Some(expected));
        assert_eq!(table.lookup(&seg), Some(expected));
        model.insert(seg.clone(), expected);
        ordered.push(seg);
    }
    assert_eq!(table.len(), ordered.len());
    for (i, name) in ordered.iter().enumerate() {
        let id = NameId(u32::try_from(i).unwrap_or(u32::MAX));
        assert_eq!(table.get(id), Some(name.as_str()));
        assert_eq!(table.lookup(name), model.get(name).copied());
        assert_eq!(table.intern(name), Some(id));
    }
    assert_eq!(table.lookup("Mathlib.Missing.Identifier"), None);
    assert_eq!(table.get(NameId(0)), Some(""));
}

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
    for idx in 1..super::super::MAX_POS_IDS {
        let key = alloc::vec![NameId(
            10_000_u32.saturating_add(u32::try_from(idx).unwrap_or(0))
        )];
        cap_memo
            .pos_ids
            .insert(key, u32::try_from(idx).unwrap_or(0));
    }
    assert_eq!(cap_memo.pos_ids.len(), super::super::MAX_POS_IDS);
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

#[test]
fn max_only_walk_matches_shared_procedure_and_never_charges_more() -> Result<(), &'static str> {
    const FUEL: u64 = 1 << 18;
    let mut draw = Draw(0x3a11_02c7);
    let (mut walked, mut shared) = (0_u32, 0_u32);
    for round in 0..96_u32 {
        let mut arena = LevelArena::new();
        let mut nodes = alloc::vec![arena.zero()];
        for idx in 0..5_u32 {
            nodes.push(arena.param(NameId(idx)).ok_or("param")?);
        }
        for step in 0..48_u32 {
            let last = nodes.len().saturating_sub(1);
            let reach = if round % 2 == 0 { nodes.len() } else { 4 };
            let mut pick = |span: usize| {
                let bound = u32::try_from(span.max(1)).unwrap_or(1);
                let back = usize::try_from(draw.below(bound)).unwrap_or(0);
                nodes.get(last.saturating_sub(back)).copied()
            };
            let (left, right) = (pick(reach).ok_or("left")?, pick(last).ok_or("right")?);
            let made = match step % 4 {
                0 => arena.succ(left),
                1 => arena.max(right, left),
                _ => arena.max(left, right),
            };
            nodes.push(made.ok_or("made")?);
        }
        for _ in 0..192_u32 {
            let mut pick = || {
                let bound = u32::try_from(nodes.len()).unwrap_or(1);
                let at = usize::try_from(draw.below(bound)).unwrap_or(0);
                nodes.get(at).copied()
            };
            let (lhs, rhs) = (pick().ok_or("lhs")?, pick().ok_or("rhs")?);
            for offset in [0, 1, 2, u32::MAX] {
                arena.refuel(FUEL);
                let expected = arena.leq_max_only_shared(lhs, offset, rhs);
                assert!(!arena.exhausted());
                let ceiling = FUEL.saturating_sub(arena.fuel);
                arena.refuel(FUEL);
                assert_eq!(
                    arena.leq_max_only(lhs, offset, rhs),
                    expected,
                    "{lhs:?} +{offset} <= {rhs:?}"
                );
                assert!(!arena.exhausted());
                let cost = FUEL.saturating_sub(arena.fuel);
                assert!(cost >= 2 && cost <= ceiling, "{cost} > {ceiling}");
                arena.refuel(cost.saturating_sub(1));
                assert!(!arena.leq_max_only(lhs, offset, rhs) && arena.exhausted());
                if arena.walk_max_only(lhs, offset, rhs).is_some() {
                    walked = walked.saturating_add(1);
                } else {
                    shared = shared.saturating_add(1);
                }
            }
        }
    }
    assert!(walked > 1_000 && shared > 100, "{walked} {shared}");
    Ok(())
}
