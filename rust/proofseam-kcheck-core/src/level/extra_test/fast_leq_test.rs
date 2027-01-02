use alloc::vec::Vec;

use super::super::super::{LevelArena, LevelId, NameId};
use super::super::{Draw, ref_leq_offset};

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
    let mut positive = [NameId(0); super::super::super::FAST_POSITIVE_CAP];
    let mut pos_len = 0_usize;
    if arena
        .get_meta(lhs)
        .is_some_and(|m| m.height <= super::super::super::FAST_IMAX_HEIGHT)
        && arena
            .get_meta(rhs)
            .is_some_and(|m| m.height <= super::super::super::FAST_IMAX_HEIGHT)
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
