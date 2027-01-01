use alloc::format;
use alloc::string::String;

use super::super::super::model::script::Made;
use super::{Term, assert_offset_parity, base_script};
use crate::nat::Nat;

#[test]
fn nat_offset_exhaustive_small_and_symmetry() -> Made<()> {
    let script = base_script()?;
    for k in 0..=8_usize {
        for lit in 0..=10_u64 {
            let k_u64 = u64::try_from(k).map_err(|e| format!("{e}"))?;
            let lhs = Term::succ(k, Term::ZeroConst);
            let rhs = Term::lit_u64(lit);
            let expected = Some(k_u64 == lit);
            assert_offset_parity(&format!("z_{k}_{lit}"), &script, &lhs, &rhs, expected)?;
            assert_offset_parity(&format!("z_sym_{k}_{lit}"), &script, &rhs, &lhs, expected)?;

            let x = Term::Def(String::from("x"));
            let sx = Term::succ(k, x);
            assert_offset_parity(&format!("x_{k}_{lit}"), &script, &sx, &rhs, Some(false))?;
            assert_offset_parity(&format!("x_sym_{k}_{lit}"), &script, &rhs, &sx, Some(false))?;
        }
    }
    for m in 0..=5_usize {
        for n in 0..=5_usize {
            let a = Term::succ(m, Term::lit_u64(3));
            let b = Term::succ(n, Term::lit_u64(5));
            let exp = Some(m.saturating_add(3) == n.saturating_add(5));
            assert_offset_parity(&format!("mm_{m}_{n}"), &script, &a, &b, exp)?;
            assert_offset_parity(&format!("mm_sym_{m}_{n}"), &script, &b, &a, exp)?;
        }
    }
    Ok(())
}

#[test]
fn nat_offset_limb_boundaries() -> Made<()> {
    let script = base_script()?;
    let two64 = Nat::ONE.shl(64);
    let two128 = Nat::ONE.shl(128);
    let cases = [
        (
            "b64_eq",
            Term::succ(3, Term::Def(String::from("dbig_base"))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_sym",
            Term::Lit(two64.clone()),
            Term::succ(3, Term::Def(String::from("dbig_base"))),
            Some(true),
        ),
        (
            "b64_lit_eq",
            Term::succ(5, Term::Lit(two64.sub(&Nat::from_u64(5)))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_lit_ne",
            Term::succ(4, Term::Lit(two64.sub(&Nat::from_u64(5)))),
            Term::Lit(two64.clone()),
            Some(false),
        ),
        (
            "b64_multi_round",
            Term::succ(3, Term::Def(String::from("dbig_succ"))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_zero_ne",
            Term::succ(5, Term::ZeroConst),
            Term::Lit(two64),
            Some(false),
        ),
        (
            "b128_eq",
            Term::succ(4, Term::Def(String::from("d128_base"))),
            Term::Lit(two128.clone()),
            Some(true),
        ),
        (
            "b128_lit_borrow",
            Term::succ(7, Term::Lit(two128.sub(&Nat::from_u64(7)))),
            Term::Lit(two128.clone()),
            Some(true),
        ),
        (
            "b128_lit_off1",
            Term::succ(7, Term::Lit(two128.sub(&Nat::from_u64(8)))),
            Term::Lit(two128),
            Some(false),
        ),
    ];
    for (label, lhs, rhs, expected) in cases {
        assert_offset_parity(label, &script, &lhs, &rhs, expected)?;
    }
    Ok(())
}

#[test]
fn nat_offset_multi_round_defs() -> Made<()> {
    let script = base_script()?;
    let cases = [
        (
            "def_zero_eq",
            Term::succ(5, Term::Def(String::from("d0"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "def_lit0_eq",
            Term::succ(5, Term::Def(String::from("dlit0"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "def_lit5_eq",
            Term::succ(4, Term::Def(String::from("dlit5"))),
            Term::lit_u64(9),
            Some(true),
        ),
        (
            "def_lit5_ne",
            Term::succ(4, Term::Def(String::from("dlit5"))),
            Term::lit_u64(8),
            Some(false),
        ),
        (
            "multi_round_zero",
            Term::succ(3, Term::Def(String::from("dsucc_zero"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "multi_round_lit",
            Term::succ(3, Term::Def(String::from("dsucc_lit"))),
            Term::lit_u64(8),
            Some(true),
        ),
        (
            "multi_round_lit_ne",
            Term::succ(3, Term::Def(String::from("dsucc_lit"))),
            Term::lit_u64(7),
            Some(false),
        ),
        (
            "multi_round_x_lt",
            Term::succ(3, Term::Def(String::from("dsucc_chain"))),
            Term::lit_u64(5),
            Some(false),
        ),
        (
            "multi_round_x_eq",
            Term::succ(3, Term::Def(String::from("dsucc_chain"))),
            Term::lit_u64(7),
            Some(false),
        ),
        (
            "add_rhs",
            Term::succ(2, Term::Def(String::from("dadd_x"))),
            Term::lit_u64(4),
            Some(false),
        ),
        (
            "add_lit_eq",
            Term::succ(3, Term::add_lit(Term::lit_u64(4), 2)),
            Term::lit_u64(9),
            Some(true),
        ),
    ];
    for (label, lhs, rhs, expected) in cases {
        assert_offset_parity(label, &script, &lhs, &rhs, expected)?;
    }
    Ok(())
}
