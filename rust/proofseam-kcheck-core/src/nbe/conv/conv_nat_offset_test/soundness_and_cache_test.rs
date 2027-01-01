use alloc::format;
use alloc::string::{String, ToString};

use super::super::super::fail::Code;
use super::super::super::model::script::{Made, Script, Session};
use super::super::super::state::Switches;
use super::{TEST_LIMITS, Term, assert_offset_parity, base_script, measure_pair, setup_with};
use crate::limits::Limits;
use crate::nat::Nat;

fn check_fresh_eq(script: &Script, lhs: &str, rhs: &str, expect_ok: bool) -> Made<()> {
    let mut full = script.clone();
    full.read(&format!(
        "(thm t () ((@ Eq 1) Nat {lhs} {rhs}) ((@ Eq.refl 1) Nat {rhs}))"
    ))?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut session = Session::open(&full, setup_with(switches, TEST_LIMITS))
            .map_err(|e| format!("{e:?}"))?;
        let res = session.run(&full);
        assert_eq!(
            res.is_ok(),
            expect_ok,
            "fresh checker mismatch for {lhs} == {rhs} ({switches:?}): {res:?}"
        );
    }
    Ok(())
}

fn succ_str(k: usize, base: &str) -> String {
    let mut out = String::new();
    for _ in 0..k {
        out.push_str("(Nat.succ ");
    }
    out.push_str(base);
    for _ in 0..k {
        out.push(')');
    }
    out
}

#[test]
fn nat_offset_fresh_checker_soundness_controls() -> Made<()> {
    let script = base_script()?;
    let two64 = Nat::ONE.shl(64);
    let two128 = Nat::ONE.shl(128);
    let cases = [
        (succ_str(5, "Nat.zero"), String::from("5"), true),
        (String::from("5"), succ_str(5, "Nat.zero"), true),
        (succ_str(5, "Nat.zero"), String::from("4"), false),
        (succ_str(5, "Nat.zero"), String::from("6"), false),
        (succ_str(1, "Nat.zero"), String::from("0"), false),
        (String::from("0"), succ_str(1, "Nat.zero"), false),
        (succ_str(4, "x"), String::from("3"), false),
        (String::from("3"), succ_str(4, "x"), false),
        (succ_str(3, "x"), String::from("3"), false),
        (succ_str(3, "x"), String::from("7"), false),
        (succ_str(3, "5"), String::from("8"), true),
        (succ_str(3, "5"), String::from("7"), false),
        (succ_str(3, "5"), String::from("9"), false),
        (succ_str(3, "dbig_base"), two64.to_string(), true),
        (
            succ_str(3, "dbig_base"),
            two64.sub(&Nat::from_u64(1)).to_string(),
            false,
        ),
        (
            succ_str(3, "dbig_base"),
            two64.add(&Nat::from_u64(1)).to_string(),
            false,
        ),
        (succ_str(4, "d128_base"), two128.to_string(), true),
        (two128.to_string(), succ_str(4, "d128_base"), true),
        (
            succ_str(4, "d128_base"),
            two128.sub(&Nat::from_u64(1)).to_string(),
            false,
        ),
    ];
    for (lhs, rhs, expect_ok) in cases {
        check_fresh_eq(&script, &lhs, &rhs, expect_ok)?;
    }
    Ok(())
}

#[test]
fn nat_offset_cache_parity_depth_cliff() -> Made<()> {
    let script = base_script()?;
    let f = || Term::Def(String::from("f"));
    let g = |a| Term::app(Term::Def(String::from("g")), a);
    let pair = |a, b| Term::app(Term::app(f(), a), b);
    let cases = [
        (
            "succ_zero_vs_lit",
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
            pair(Term::lit_u64(1), g(g(Term::lit_u64(0)))),
        ),
        (
            "lit_vs_succ_zero",
            pair(Term::lit_u64(1), g(g(Term::lit_u64(0)))),
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
        ),
        (
            "phase1_succ_zero_vs_succ_lit",
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
            pair(Term::succ(1, Term::lit_u64(0)), g(g(Term::lit_u64(0)))),
        ),
    ];
    for (label, lhs, rhs) in cases {
        let d2 = Limits {
            max_depth: 2,
            ..TEST_LIMITS
        };
        let d3 = Limits {
            max_depth: 3,
            ..TEST_LIMITS
        };
        let d4 = Limits {
            max_depth: 4,
            ..TEST_LIMITS
        };
        assert_eq!(
            measure_pair(&script, Switches::ALL, d2, &lhs, &rhs, false, true)?,
            Err(Code::DEPTH),
            "{label} Switches::ALL d2 must fail DEPTH"
        );
        let all_d3 = measure_pair(&script, Switches::ALL, d3, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::ALL d3 err: {e:?}"))?;
        assert_eq!(all_d3.outcome, Some(true), "{label} Switches::ALL d3");
        assert!(
            all_d3.steps <= 10,
            "{label} Switches::ALL d3 steps={} > 10",
            all_d3.steps
        );
        let all_d4 = measure_pair(&script, Switches::ALL, d4, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::ALL d4 err: {e:?}"))?;
        assert_eq!(all_d4.outcome, Some(true), "{label} Switches::ALL d4");
        assert_eq!(
            measure_pair(&script, Switches::NONE, d3, &lhs, &rhs, false, true)?,
            Err(Code::DEPTH),
            "{label} Switches::NONE d3 must fail DEPTH"
        );
        let none_d4 = measure_pair(&script, Switches::NONE, d4, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::NONE d4 err: {e:?}"))?;
        assert_eq!(none_d4.outcome, Some(true), "{label} Switches::NONE d4");
    }
    check_fresh_eq(
        &script,
        "(f (Nat.succ Nat.zero) (g (g Nat.zero)))",
        "(f 1 (g (g 0)))",
        true,
    )?;
    check_fresh_eq(
        &script,
        "(f (Nat.succ Nat.zero) (g (g Nat.zero)))",
        "(f 1 (g (g 1)))",
        false,
    )?;
    Ok(())
}

#[test]
fn nat_offset_mixed_zero_symmetry_and_stripped_controls() -> Made<()> {
    let mut script = base_script()?;
    script.read("\n(def sz () Nat (Nat.succ Nat.zero))\n")?;
    let zeros = [Term::lit_u64(0), Term::ZeroConst];
    for k in [0_usize, 1, 2, 16] {
        for lhs_z in &zeros {
            for rhs_z in &zeros {
                let lhs = Term::succ(k, lhs_z.clone());
                let rhs = Term::succ(k, rhs_z.clone());
                assert_offset_parity(&format!("mz_{k}"), &script, &lhs, &rhs, Some(true))?;
                assert_offset_parity(&format!("mz_sym_{k}"), &script, &rhs, &lhs, Some(true))?;
            }
        }
    }
    let sz_cases = [
        (
            "sz_vs_succ0",
            Term::Def(String::from("sz")),
            Term::succ(1, Term::lit_u64(0)),
        ),
        (
            "succ0_vs_sz",
            Term::succ(1, Term::lit_u64(0)),
            Term::Def(String::from("sz")),
        ),
    ];
    for (label, lhs, rhs) in sz_cases {
        for switches in [Switches::ALL, Switches::NONE] {
            let out = measure_pair(&script, switches, TEST_LIMITS, &lhs, &rhs, false, true)?
                .map_err(|e| format!("{label} {switches:?} err: {e:?}"))?;
            assert_eq!(out.outcome, Some(true), "{label} {switches:?}");
        }
    }
    let fresh = [
        ("sz", "(Nat.succ 0)", true),
        ("(Nat.succ 0)", "sz", true),
        ("(Nat.succ Nat.zero)", "(Nat.succ 0)", true),
        ("(Nat.succ 0)", "(Nat.succ Nat.zero)", true),
        (
            "(Nat.succ (Nat.succ Nat.zero))",
            "(Nat.succ (Nat.succ 0))",
            true,
        ),
        (
            "(Nat.succ (Nat.succ 0))",
            "(Nat.succ (Nat.succ Nat.zero))",
            true,
        ),
        (&succ_str(16, "Nat.zero"), &succ_str(16, "0"), true),
        (&succ_str(16, "0"), &succ_str(16, "Nat.zero"), true),
        ("(Nat.succ Nat.zero)", "(Nat.succ 1)", false),
        ("(Nat.succ 1)", "(Nat.succ Nat.zero)", false),
        ("(Nat.succ 5)", "(Nat.succ Nat.zero)", false),
        ("(Nat.succ Nat.zero)", "(Nat.succ 5)", false),
    ];
    for (lhs, rhs, expect_ok) in fresh {
        check_fresh_eq(&script, lhs, rhs, expect_ok)?;
    }
    Ok(())
}
