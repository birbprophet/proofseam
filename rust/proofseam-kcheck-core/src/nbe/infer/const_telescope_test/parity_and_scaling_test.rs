use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::{FailTag, Verdict, check_core_parity, check_script_parity};

#[test]
fn nondep_dep_poly_underapp_and_reentrant_apps_match_reference() -> Made<()> {
    let base = "\
        (axiom A () Type) (axiom B () Type) (axiom C () Type)\n\
        (axiom a0 () A) (axiom a1 () A) (axiom b0 () B) (axiom c0 () C)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom pa1 () (P a1))\n\
        (axiom Q () (! (x A) (p (P x)) Type)) (axiom q0 () (Q a0 pa0))\n\
        (axiom nondep4 () (-> A B C A A))\n\
        (axiom comb () (-> A A A))\n\
        (axiom dep3 () (! (x A) (p (P x)) (q (Q x p)) (Q x p)))\n\
        (axiom retbv (u) (! (T (S u)) (x T) T))\n\
        (axiom retbv2 (u v) (! (T (S u)) (U (S v)) (x T) (y U) T))\n\
        (axiom pair (u v) (! (T (S u)) (U (S v)) (x T) (y U) Type))\n\
        (axiom polyfn (u) (! (T (S u)) (f (-> T T)) (x T) T))\n\
        (def idU (u) (! (T (S u)) (x T) T) (\\ (T (S u)) (x T) x))\n\
        (def polyWrap (u v) (! (T (S u)) (U (S v)) (x T) (y U) T) (\\ (T (S u)) (U (S v)) (x T) (y U) ((@ retbv2 u v) T U x y)))\n\
        (def tNondep () A (nondep4 a0 b0 c0 a1))\n\
        (def tDep () (Q a0 pa0) (dep3 a0 pa0 q0))\n\
        (def tReentrant () A (comb (comb a0 (comb a1 a0)) (comb a1 a0)))\n\
        (def tPartial1 () (-> B C A A) (nondep4 a0))\n\
        (def tPartial2 () (-> C A A) (nondep4 a0 b0))\n\
        (def tPartial4 () A (nondep4 a0 b0 c0 a1))\n\
        (def tPolyInst () A ((@ retbv (s 0)) A a0))\n\
        (def tPolyWrap () A ((@ polyWrap (s 0) (s 0)) A B a0 b0))\n\
        (def tPolyLam () A ((@ polyfn (s 0)) A (\\ (x A) x) a0))\n\
        (def tPolyId () A ((@ idU (s 0)) A a0))\n\
        (def tPair () Type ((@ pair (s 0) (s 0)) A B a0 b0))\n\
        (def tNestedWrap (w) (! (T (S w)) (x T) T) (\\ (T (S w)) (x T) ((@ retbv2 w w) T T x x)))\n";
    let _ = check_script_parity(base)?;

    let script = Script::parse(base)?;
    for want in [false, true] {
        let _ = check_core_parity(&script, "reentrant-multi", want, |core| {
            let comb = core.names.lookup("comb").ok_or(Fail::Invalid)?;
            let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
            let a1 = core.names.lookup("a1").ok_or(Fail::Invalid)?;
            let comb_t = core.con(comb, &[])?;
            let a0_t = core.con(a0, &[])?;
            let a1_t = core.con(a1, &[])?;
            let inner = core.apps(comb_t, &[a0_t, a1_t])?;
            let outer = core.apps(comb_t, &[inner, inner])?;
            core.apps(comb_t, &[outer, a0_t])
        })?;
        let _ = check_core_parity(&script, "dep3-exact", want, |core| {
            let dep3 = core.names.lookup("dep3").ok_or(Fail::Invalid)?;
            let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
            let pa0 = core.names.lookup("pa0").ok_or(Fail::Invalid)?;
            let q0 = core.names.lookup("q0").ok_or(Fail::Invalid)?;
            let dep3_t = core.con(dep3, &[])?;
            let a0_t = core.con(a0, &[])?;
            let pa0_t = core.con(pa0, &[])?;
            let q0_t = core.con(q0, &[])?;
            core.apps(dep3_t, &[a0_t, pa0_t, q0_t])
        })?;
    }
    Ok(())
}

#[test]
fn over_applied_dynamic_pi_and_non_pi_fallbacks_match_reference() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0))\n\
        (def DynTy () (-> A Type) (\\ (x A) (-> A (P x))))\n\
        (axiom dynFn () (! (x A) (DynTy x)))\n\
        (def StaticDef () Type (-> A B A))\n\
        (axiom defHead () StaticDef)\n\
        (axiom letHead () (let T Type (-> A A) T))\n\
        (axiom plainA () A)\n\
        (def tOver () (P a0) (dynFn a0 a0))\n\
        (def tDefHead () A (defHead a0 b0))\n\
        (def tLetHead () A (letHead a0))\n";
    let _ = check_script_parity(text)?;
    let script = Script::parse(text)?;
    for want in [false, true] {
        let (verdict, ..) = check_core_parity(&script, "over-applied", want, |core| {
            let dyn_fn = core.names.lookup("dynFn").ok_or(Fail::Invalid)?;
            let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
            let f = core.con(dyn_fn, &[])?;
            let a0_t = core.con(a0, &[])?;
            core.apps(f, &[a0_t, a0_t])
        })?;
        assert!(matches!(verdict, Verdict::Ok(_)));
        let (not_fn, ..) = check_core_parity(&script, "non-pi", want, |core| {
            let plain = core.names.lookup("plainA").ok_or(Fail::Invalid)?;
            let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
            let f = core.con(plain, &[])?;
            let a0_t = core.con(a0, &[])?;
            core.app(f, a0_t)
        })?;
        assert_eq!(not_fn, Verdict::Err(FailTag::NotFunction));
    }
    Ok(())
}

#[test]
fn deep_telescopes_past_deep_match_reference_and_scale() -> Made<()> {
    let build_deep = |n: usize, dep: bool, poly: bool| -> String {
        let mut text = String::from(
            "(axiom A () Type) (axiom a0 () A) (axiom P () (-> A Type)) (axiom pa0 () (P a0))\n",
        );
        let uparams = if poly { "u" } else { "" };
        let mut binders = String::new();
        let mut args = String::new();
        for i in 0..n {
            if poly && i == 0 {
                let _ = write!(binders, " (T0 (S u))");
                let _ = write!(args, " A");
            } else if dep && ((poly && i == 1) || (!poly && i == 0)) {
                let _ = write!(binders, " (x0 A)");
                let _ = write!(args, " a0");
            } else if dep && i % 3 == 2 {
                let _ = write!(binders, " (x{i} (P x0))");
                let _ = write!(args, " pa0");
            } else if poly && i % 4 == 3 {
                let _ = write!(binders, " (x{i} T0)");
                let _ = write!(args, " a0");
            } else {
                let _ = write!(binders, " (x{i} A)");
                let _ = write!(args, " a0");
            }
        }
        let ret = if poly { "T0" } else { "A" };
        let ty = format!("(!{binders} {ret})");
        let _ = writeln!(text, "(axiom deepFn ({uparams}) {ty})");
        let head = if poly { "(@ deepFn (s 0))" } else { "deepFn" };
        let _ = writeln!(text, "(def useDeep () A ({head}{args}))");
        text
    };
    for (n, dep, poly) in [
        (150, false, false),
        (150, true, false),
        (150, true, true),
        (220, true, false),
    ] {
        let text = build_deep(n, dep, poly);
        let _ = check_script_parity(&text)?;
        let script = Script::parse(&text)?;
        let (partial, fast_p, slow_p) =
            check_core_parity(&script, "deep-partial-1", true, |core| {
                let f = core.names.lookup("deepFn").ok_or(Fail::Invalid)?;
                let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
                let ft = if poly {
                    let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                    core.con(f, &[one])?
                } else {
                    core.con(f, &[])?
                };
                let arg0 = if poly {
                    core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?
                } else {
                    core.con(a0, &[])?
                };
                core.app(ft, arg0)
            })?;
        assert!(matches!(partial, Verdict::Ok(_)));
        assert!(fast_p <= slow_p);
        let _ = check_core_parity(&script, "deep-partial-half", true, |core| {
            let f = core.names.lookup("deepFn").ok_or(Fail::Invalid)?;
            let a0 = core.names.lookup("a0").ok_or(Fail::Invalid)?;
            let pa0 = core.names.lookup("pa0").ok_or(Fail::Invalid)?;
            let a_ty = core.names.lookup("A").ok_or(Fail::Invalid)?;
            let mut acc = if poly {
                let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                core.con(f, &[one])?
            } else {
                core.con(f, &[])?
            };
            let a0_t = core.con(a0, &[])?;
            let pa0_t = core.con(pa0, &[])?;
            let a_ty_t = core.con(a_ty, &[])?;
            for i in 0..(n.wrapping_shr(1)) {
                let arg = if poly && i == 0 {
                    a_ty_t
                } else if dep && i % 3 == 2 {
                    pa0_t
                } else {
                    a0_t
                };
                acc = core.app(acc, arg)?;
            }
            Ok(acc)
        })?;
    }
    Ok(())
}

#[test]
fn shared_arg_dags_preserve_recall_memoization() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom a0 () A) (axiom f () (-> A A A))\n\
        (axiom sink () (-> A A A A))\n";
    let script = Script::parse(text)?;
    let build_dag = |core: &mut Core<'_>, depth: usize| -> Result<TermId, Code> {
        let f = core.names.lookup("f").ok_or(Fail::Invalid)?;
        let sink = core.names.lookup("sink").ok_or(Fail::Invalid)?;
        let ft = core.con(f, &[])?;
        let sink_t = core.con(sink, &[])?;
        let a_ty = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        let mut cur = core.make(Node::BVar(0))?;
        for _ in 0..depth {
            let next = core.apps(ft, &[cur, cur])?;
            cur = next;
        }
        let body = core.apps(sink_t, &[cur, cur, cur])?;
        core.make(Node::lam(a_ty, body))
    };
    for want in [false, true] {
        let (verdict, fast_steps, slow_steps) =
            check_core_parity(&script, "shared-open-dag", want, |core| build_dag(core, 18))?;
        assert!(matches!(verdict, Verdict::Ok(_)));
        assert!(fast_steps <= slow_steps);
        assert!(
            fast_steps < 10_000,
            "shared DAG memoization bypassed: fast_steps={fast_steps}"
        );
    }
    Ok(())
}
