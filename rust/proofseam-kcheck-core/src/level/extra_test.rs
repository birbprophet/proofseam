#[path = "extra_test/fast_leq_test.rs"]
mod fast_leq_test;
#[path = "extra_test/imax_dag_test.rs"]
mod imax_dag_test;

use alloc::vec::Vec;

use super::super::{LevelArena, NameId};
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
