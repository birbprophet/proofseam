use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::{TEL_MAX_PARAMS, TelCache};
use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val};
use crate::level::{Level as Known, LevelId};

const fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn format_level(core: &Core<'_>, id: LevelId, out: &mut String) {
    match core.levels.get(id) {
        Some(Known::Zero) => out.push('0'),
        Some(Known::Succ(inner)) => {
            out.push_str("(s ");
            format_level(core, inner, out);
            out.push(')');
        }
        Some(Known::Max(lhs, rhs)) => {
            out.push_str("(max ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::IMax(lhs, rhs)) => {
            out.push_str("(imax ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::Param(name)) => {
            let _ = write!(out, "(p {})", core.names.get(name).unwrap_or("?"));
        }
        None => out.push('?'),
    }
}

fn format_val(core: &Core<'_>, val: Val, out: &mut String) {
    match core.heap.cell(val) {
        Cell::App { .. } | Cell::AppStep { .. } => {
            out.push('(');
            format_val(core, core.heap.head(val), out);
            let mut args = Vec::new();
            assert!(core.heap.extend_args(val, &mut args).is_ok());
            for arg in args.into_iter().rev() {
                out.push(' ');
                format_val(core, arg, out);
            }
            out.push(')');
        }
        Cell::Const { name, levels } => {
            let _ = write!(out, "{}", core.names.get(name).unwrap_or("?"));
            let list = core.heap.terms.levels(levels);
            if !list.is_empty() {
                out.push('[');
                for (at, &lvl) in list.iter().enumerate() {
                    if at > 0 {
                        out.push(',');
                    }
                    format_level(core, lvl, out);
                }
                out.push(']');
            }
        }
        Cell::Sort(level) => {
            out.push_str("(Sort ");
            format_level(core, level, out);
            out.push(')');
        }
        Cell::Pi { term, .. } => {
            out.push_str("(Pi ");
            let _ = write!(out, "{:?})", core.node(term));
        }
        Cell::PiOf(_) => out.push_str("(PiOf)"),
        Cell::Lam { .. } => out.push_str("(Lam)"),
        Cell::Local { level, .. } => {
            let _ = write!(out, "(loc {level})");
        }
        other => {
            let _ = write!(out, "{other:?}");
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Verdict {
    Ok(String),
    Err(FailTag),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FailTag {
    Steps,
    Budget,
    Depth,
    Nodes,
    NotFunction,
    Mismatch,
    Arity,
    Unknown,
    Loose,
    Other,
}

fn fail_tag(code: Code, fault: u32) -> FailTag {
    match code.fail(fault) {
        Fail::Steps => FailTag::Steps,
        Fail::Budget => FailTag::Budget,
        Fail::Depth => FailTag::Depth,
        Fail::Nodes => FailTag::Nodes,
        Fail::NotFunction(_) => FailTag::NotFunction,
        Fail::Mismatch(_) => FailTag::Mismatch,
        Fail::Arity(..) => FailTag::Arity,
        Fail::Unknown(_) => FailTag::Unknown,
        Fail::Loose => FailTag::Loose,
        _ => FailTag::Other,
    }
}

fn check_script_parity(text: &str) -> Made<u64> {
    let script = Script::parse(text)?;
    let run = |switches: Switches| -> Made<(Result<(), String>, u64)> {
        let mut session = Session::open(
            &script,
            Setup {
                switches,
                ..Setup::PLAIN
            },
        )
        .map_err(|err| format!("{err:?}"))?;
        let mut total_steps = 0_u64;
        let mut res = Ok(());
        for item in &script.items {
            match session.admit(item) {
                Ok(()) => total_steps = total_steps.saturating_add(session.checker.steps),
                Err(err) => {
                    res = Err(format!("{err:?}"));
                    break;
                }
            }
        }
        if res.is_ok() {
            let _ = session.checker.inside(&mut session.own.store, |core| {
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(core.args.len(), 0);
                assert_eq!(core.spine.len(), 0);
                assert_eq!(core.depth, 0);
            });
        }
        Ok((res, total_steps))
    };
    let (fast, fast_steps) = run(Switches::ALL)?;
    let (slow, slow_steps) = run(without(0))?;
    let (nofix, nofix_steps) = run(without(7))?;
    assert_eq!(
        fast.is_ok(),
        slow.is_ok(),
        "parity mismatch fast={fast:?} slow={slow:?}\n{text}"
    );
    assert_eq!(
        fast.is_ok(),
        nofix.is_ok(),
        "parity mismatch fast={fast:?} nofix={nofix:?}\n{text}"
    );
    if fast.is_ok() {
        assert!(
            fast_steps > 0,
            "expected nonzero recorded steps from checker"
        );
        assert!(
            fast_steps <= slow_steps,
            "step regression fast={fast_steps} > slow={slow_steps}\n{text}"
        );
        let _ = nofix_steps;
    }
    Ok(fast_steps)
}

fn run_core_check(
    script: &Script,
    switches: Switches,
    max_steps: u64,
    max_nodes: u32,
    want: bool,
    build: impl FnOnce(&mut Core<'_>) -> Result<TermId, Code>,
) -> Made<(Verdict, u64, usize, usize, usize, u32)> {
    let setup = Setup {
        switches,
        limits: crate::limits::Limits {
            max_nodes,
            ..LIMITS
        },
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let term = match build(core) {
                Ok(term) => term,
                Err(code) => {
                    out = Some((
                        Verdict::Err(fail_tag(code, core.fault)),
                        core.steps,
                        core.heap.vars_len(),
                        core.args.len(),
                        core.spine.len(),
                        core.depth,
                    ));
                    return;
                }
            };
            core.steps = 0;
            let vars_before = core.heap.vars_len();
            let args_before = core.args.len();
            let spine_before = core.spine.len();
            let depth_before = core.depth;
            let res = core.check(term, &Scope::empty(), want);
            let vars_after = core.heap.vars_len();
            let args_after = core.args.len();
            let spine_after = core.spine.len();
            let depth_after = core.depth;
            assert_eq!(vars_after, vars_before);
            assert_eq!(args_after, args_before);
            assert_eq!(spine_after, spine_before);
            assert_eq!(depth_after, depth_before);
            let verdict = match res {
                Ok(typed) => {
                    let mut text = String::new();
                    format_val(core, typed.ty, &mut text);
                    Verdict::Ok(text)
                }
                Err(code) => Verdict::Err(fail_tag(code, core.fault)),
            };
            out = Some((
                verdict,
                core.steps,
                vars_after,
                args_after,
                spine_after,
                depth_after,
            ));
        })
        .map_err(|err| format!("{err:?}"))?;
    out.ok_or_else(|| String::from("missing core check output"))
}

fn check_core_parity(
    script: &Script,
    label: &str,
    want: bool,
    build: impl Fn(&mut Core<'_>) -> Result<TermId, Code>,
) -> Made<(Verdict, u64, u64)> {
    let (fast, fast_steps, ..) = run_core_check(
        script,
        Switches::ALL,
        LIMITS.max_steps,
        LIMITS.max_nodes,
        want,
        &build,
    )?;
    let (slow, slow_steps, ..) = run_core_check(
        script,
        without(0),
        LIMITS.max_steps,
        LIMITS.max_nodes,
        want,
        &build,
    )?;
    let (nofix, ..) = run_core_check(
        script,
        without(7),
        LIMITS.max_steps,
        LIMITS.max_nodes,
        want,
        &build,
    )?;
    assert_eq!(fast, slow, "{label}: fast={fast:?} vs slow={slow:?}");
    assert_eq!(fast, nofix, "{label}: fast={fast:?} vs nofix={nofix:?}");
    if matches!(fast, Verdict::Ok(_)) {
        assert!(
            fast_steps <= slow_steps,
            "{label}: step regression fast={fast_steps} > slow={slow_steps}"
        );
    }
    Ok((fast, fast_steps, slow_steps))
}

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
        core.make(Node::Lam(a_ty, body))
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

#[test]
fn opt_param_auto_param_and_let_domains_match_reference() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom a1 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom pa1 () (P a1))\n\
        (def optParam (u) (! (T (S u)) (d T) (S u)) (\\ (T (S u)) (d T) T))\n\
        (def autoParam (u) (! (T (S u)) (tac A) (S u)) (\\ (T (S u)) (tac A) T))\n\
        (axiom fOpt () (! (x ((@ optParam (s 0)) A a0)) (y ((@ autoParam (s 0)) (P x) a0)) (P x)))\n\
        (axiom fLet () (! (x (let T Type A T)) (y (let T Type (P x) T)) (P x)))\n\
        (axiom fOptLam () (! (g ((@ optParam (s 0)) (-> A A) (\\ (x A) x))) (x A) A))\n\
        (axiom fLetLam () (! (g (let T Type (-> A A) T)) (x A) A))\n\
        (def okOpt () (P a0) (fOpt a0 pa0))\n\
        (def okLet () (P a0) (fLet a0 pa0))\n\
        (def okOptLam () A (fOptLam (\\ (x A) x) a1))\n\
        (def okLetLam () A (fLetLam (\\ (x A) x) a1))\n";
    let _ = check_script_parity(text)?;
    let script = Script::parse(text)?;
    for (label, head_name, arg1, arg2, expected_ok) in [
        ("opt-bad-dom1", "fOpt", "b0", "pa0", false),
        ("opt-bad-dom2", "fOpt", "a0", "pa1", false),
        ("opt-good", "fOpt", "a0", "pa0", true),
        ("let-bad-dom1", "fLet", "b0", "pa0", false),
        ("let-bad-dom2", "fLet", "a0", "pa1", false),
        ("let-good", "fLet", "a0", "pa0", true),
    ] {
        let (verdict, ..) = check_core_parity(&script, label, true, |core| {
            let h = core.names.lookup(head_name).ok_or(Fail::Invalid)?;
            let x = core.names.lookup(arg1).ok_or(Fail::Invalid)?;
            let y = core.names.lookup(arg2).ok_or(Fail::Invalid)?;
            let ht = core.con(h, &[])?;
            let xt = core.con(x, &[])?;
            let yt = core.con(y, &[])?;
            core.apps(ht, &[xt, yt])
        })?;
        if expected_ok {
            assert!(matches!(verdict, Verdict::Ok(_)), "{label}: {verdict:?}");
        } else {
            assert_eq!(verdict, Verdict::Err(FailTag::Mismatch), "{label}");
        }
    }
    Ok(())
}

#[test]
fn negative_controls_and_arity_guards_match_reference() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom a1 () A) (axiom pa1 () (P a1))\n\
        (axiom fClosed () (-> A A A))\n\
        (axiom fDep () (! (x A) (p (P x)) A))\n\
        (axiom fPoly (u v) (! (T (S u)) (U (S v)) (x T) (y U) T))\n\
        (axiom fLam () (! (g (-> A B)) A))\n";
    let script = Script::parse(text)?;
    let (v1, ..) = check_core_parity(&script, "closed-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fClosed").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let b0 = core.con(core.names.lookup("b0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, b0])
    })?;
    assert_eq!(v1, Verdict::Err(FailTag::Mismatch));
    let (v2, ..) = check_core_parity(&script, "dep-app-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fDep").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let pa1 = core.con(core.names.lookup("pa1").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, pa1])
    })?;
    assert_eq!(v2, Verdict::Err(FailTag::Mismatch));
    let (v3, ..) = check_core_parity(&script, "poly-bvar-mismatch", true, |core| {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let f = core.con(
            core.names.lookup("fPoly").ok_or(Fail::Invalid)?,
            &[one, one],
        )?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        let b = core.con(core.names.lookup("B").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let b0 = core.con(core.names.lookup("b0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a, b, b0, a0])
    })?;
    assert_eq!(v3, Verdict::Err(FailTag::Mismatch));
    let (v4, ..) = check_core_parity(&script, "lam-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fLam").ok_or(Fail::Invalid)?, &[])?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        let bv = core.make(Node::BVar(0))?;
        let id = core.make(Node::Lam(a, bv))?;
        core.app(f, id)
    })?;
    assert_eq!(v4, Verdict::Err(FailTag::Mismatch));
    let (v5, ..) = check_core_parity(&script, "bad-level-arity", true, |core| {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let f = core.con(core.names.lookup("fPoly").ok_or(Fail::Invalid)?, &[one])?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        core.app(f, a)
    })?;
    assert_eq!(v5, Verdict::Err(FailTag::Arity));
    Ok(())
}

fn check_tight_max_nodes(
    script: &Script,
    build: impl Fn(&mut Core<'_>) -> Result<TermId, Code>,
) -> Made<()> {
    for max_nodes in [1_u32, 2, 4, 8, 16, 64, LIMITS.max_nodes] {
        let fast_setup = Setup {
            switches: Switches::ALL,
            limits: crate::limits::Limits {
                max_nodes,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let slow_setup = Setup {
            switches: without(0),
            limits: crate::limits::Limits {
                max_nodes,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let fast_res = Session::open(script, fast_setup).and_then(|mut s| s.run(script));
        let slow_res = Session::open(script, slow_setup).and_then(|mut s| s.run(script));
        if max_nodes == 1 {
            assert!(
                matches!(fast_res, Err(crate::check::KernelError::ArenaExhausted)),
                "max_nodes=1: expected ArenaExhausted, got {fast_res:?}"
            );
            assert!(
                matches!(slow_res, Err(crate::check::KernelError::ArenaExhausted)),
                "max_nodes=1: expected ArenaExhausted on slow, got {slow_res:?}"
            );
        } else {
            let faster_under_node_limit = fast_res.is_ok()
                && matches!(slow_res, Err(crate::check::KernelError::ArenaExhausted));
            if !faster_under_node_limit {
                assert_eq!(
                    fast_res.is_ok(),
                    slow_res.is_ok(),
                    "max_nodes={max_nodes}: fast={fast_res:?} vs slow={slow_res:?}"
                );
            }
            if let Err(err) = &fast_res {
                assert!(
                    matches!(err, crate::check::KernelError::ArenaExhausted),
                    "max_nodes={max_nodes}: unexpected error {err:?}"
                );
            }
            if max_nodes == LIMITS.max_nodes {
                assert!(
                    fast_res.is_ok(),
                    "expected Ok at full max_nodes: {fast_res:?}"
                );
            }
        }
    }
    let (fast_full, ..) = run_core_check(
        script,
        Switches::ALL,
        LIMITS.max_steps,
        LIMITS.max_nodes,
        true,
        build,
    )?;
    assert!(matches!(fast_full, Verdict::Ok(_)));
    Ok(())
}

#[test]
fn tight_limits_and_cache_hygiene_never_leak() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom a0 () A) (axiom P () (-> A Type)) (axiom pa0 () (P a0))\n\
        (def DynTy () (-> A Type) (\\ (x A) (-> A (P x))))\n\
        (axiom f () (! (x A) (p (P x)) (DynTy x)))\n";
    let script = Script::parse(text)?;
    let build = |core: &mut Core<'_>| -> Result<TermId, Code> {
        let f = core.con(core.names.lookup("f").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let pa0 = core.con(core.names.lookup("pa0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, pa0, a0])
    };
    for max_steps in [1_u64, 2, 3, 5, 8, 12, 16, 24, 40, LIMITS.max_steps] {
        let (fast, fast_steps, ..) = run_core_check(
            &script,
            Switches::ALL,
            max_steps,
            LIMITS.max_nodes,
            true,
            build,
        )?;
        let (slow, slow_steps, ..) = run_core_check(
            &script,
            without(0),
            max_steps,
            LIMITS.max_nodes,
            true,
            build,
        )?;
        if matches!(fast, Verdict::Ok(_)) && matches!(slow, Verdict::Ok(_)) {
            assert!(fast_steps <= slow_steps);
        }
        if matches!(slow, Verdict::Ok(_)) {
            assert_eq!(fast, slow, "max_steps={max_steps}");
        }
    }
    check_tight_max_nodes(&script, build)?;

    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let mut cache = TelCache::new();
            assert_eq!(cache.held(), 0);
            assert_eq!(cache.size(), 0);
            let f_id = core.names.lookup("f").unwrap_or(crate::level::NameId(0));
            let dummy_ty = core.constant(f_id).map_or(TermId(0), |c| c.ty);
            for i in 0..1500_u32 {
                let _ = cache.ensure(&core.heap.terms, crate::level::NameId(i), dummy_ty, 2);
            }
            assert!(cache.held() <= 1024);
            assert!(cache.size() > 0);
            cache.clear();
            assert_eq!(cache.held(), 0);
            assert_eq!(cache.size(), 0);

            core.caches.begin_pending();
            assert_eq!(core.caches.telescopes.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(())
}

#[test]
fn randomized_property_differential_matrix() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom a1 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom pa1 () (P a1))\n\
        (axiom h0 () (-> A A A A))\n\
        (axiom h1 () (! (x A) (p (P x)) (-> A A)))\n\
        (axiom h2 (u) (! (T (S u)) (x T) (y T) T))\n\
        (def Dyn () (-> A Type) (\\ (x A) (-> A (P x))))\n\
        (axiom h3 () (! (x A) (Dyn x)))\n";
    let script = Script::parse(text)?;
    let mut rng = Random::new(0x5eed_c0de_cafe_babe);
    let heads = ["h0", "h1", "h2", "h3"];
    let atoms = ["a0", "a1", "b0", "pa0", "pa1", "A", "B"];
    for case in 0..160_usize {
        let pick_head = rng.below(heads.len());
        let arity = rng.below(5);
        let want = rng.below(2) == 0;
        let mut arg_idx = Vec::with_capacity(arity);
        for _ in 0..arity {
            arg_idx.push(rng.below(atoms.len()));
        }
        let head_name = heads.get(pick_head).copied().unwrap_or("h0");
        let _ = check_core_parity(&script, &format!("rand-{case}"), want, |core| {
            let hid = core.names.lookup(head_name).ok_or(Fail::Invalid)?;
            let mut acc = if head_name == "h2" {
                let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                core.con(hid, &[one])?
            } else {
                core.con(hid, &[])?
            };
            for &ai in &arg_idx {
                let aname = atoms.get(ai).copied().unwrap_or("a0");
                let aid = core.names.lookup(aname).ok_or(Fail::Invalid)?;
                let at = core.con(aid, &[])?;
                acc = core.app(acc, at)?;
            }
            Ok(acc)
        })?;
    }
    Ok(())
}

fn build_arrow_and_app_text(n: usize) -> (String, String, String) {
    let mut arrow = String::with_capacity(n.saturating_mul(2).saturating_add(8));
    arrow.push_str("(->");
    let mut app_prev = String::with_capacity(n.saturating_mul(2).saturating_add(4));
    app_prev.push_str("(f");
    let mut app_all = String::with_capacity(n.saturating_mul(2).saturating_add(6));
    app_all.push_str("(f");
    for i in 0..n {
        arrow.push_str(" A");
        if i < TEL_MAX_PARAMS {
            app_prev.push_str(" a");
        }
        app_all.push_str(" a");
    }
    arrow.push_str(" A)");
    app_prev.push(')');
    app_all.push(')');
    (arrow, app_prev, app_all)
}

fn check_truncated_infer(arrow: &str, n: usize) -> Made<()> {
    let mut infer_text = String::from("(axiom A () Prop) (axiom a () A)\n");
    let _ = writeln!(infer_text, "(axiom f () {arrow})");
    let infer_script = Script::parse(&infer_text)?;
    let run_infer = |switches: Switches| -> Made<(Verdict, u64)> {
        let setup = Setup {
            switches,
            limits: crate::limits::Limits {
                max_nodes: 2_097_152,
                max_depth: 8_192,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let mut session = Session::open(&infer_script, setup).map_err(|err| format!("{err:?}"))?;
        session
            .run(&infer_script)
            .map_err(|err| format!("{err:?}"))?;
        let mut out = None;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                let res = (|| -> Result<Val, Code> {
                    let f = core.con(core.names.lookup("f").ok_or(Fail::Invalid)?, &[])?;
                    let a = core.con(core.names.lookup("a").ok_or(Fail::Invalid)?, &[])?;
                    let fv = core.eval(f, &Scope::empty())?;
                    let av = core.eval(a, &Scope::empty())?;
                    let _ = core.infer(fv)?;
                    let args = alloc::vec![av; n];
                    let val = core.heap.apply(fv, &args)?;
                    core.steps = 0;
                    core.infer(val)
                })();
                let verdict = match res {
                    Ok(v) => {
                        let mut buf = String::new();
                        format_val(core, v, &mut buf);
                        Verdict::Ok(buf)
                    }
                    Err(code) => Verdict::Err(fail_tag(code, core.fault)),
                };
                out = Some((verdict, core.steps));
            })
            .map_err(|err| format!("{err:?}"))?;
        out.ok_or_else(|| String::from("missing infer output"))
    };
    let (inf_fast, inf_fast_steps) = run_infer(Switches::ALL)?;
    let (inf_slow, inf_slow_steps) = run_infer(without(0))?;
    assert_eq!(inf_fast, inf_slow);
    assert!(
        matches!(inf_fast, Verdict::Ok(_)),
        "expected Ok from 4097 infer, got {inf_fast:?} (fast_steps={inf_fast_steps}, slow_steps={inf_slow_steps})"
    );
    assert!(
        inf_fast_steps <= inf_slow_steps,
        "4097 infer regressed steps: {inf_fast_steps} > {inf_slow_steps}"
    );
    Ok(())
}

fn run_warmed_4097(
    script: &Script,
    n: usize,
    use_let: bool,
    max_steps: u64,
) -> Made<(Result<(), Code>, u64)> {
    let setup = Setup {
        switches: Switches::ALL,
        limits: crate::limits::Limits {
            max_steps: LIMITS.max_steps,
            max_nodes: 2_097_152,
            max_depth: 400,
        },
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    let last_idx = script.items.len().saturating_sub(1);
    for item in script.items.iter().take(last_idx) {
        session.admit(item).map_err(|err| format!("{err:?}"))?;
    }
    let mut out = (Err(Code::from(Fail::Invalid)), 0_u64);
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let built = (|| -> Result<(TermId, TermId, TermId, TermId), Code> {
                let a_id = core.names.lookup("a").ok_or(Fail::Invalid)?;
                let f_id = core.names.lookup("f").ok_or(Fail::Invalid)?;
                let f = core.con(f_id, &[])?;
                let a = core.con(a_id, &[])?;
                let f_ty = core.constant(f_id).ok_or(Fail::Invalid)?.ty;
                let Node::Pi(a_ty, _) = core.node(f_ty) else {
                    return Err(Fail::Invalid.into());
                };
                let mut cur = f;
                for _ in 0..n {
                    cur = core.app(cur, a)?;
                }
                let target = if use_let {
                    core.make(Node::Let(f_ty, f, cur))?
                } else {
                    cur
                };
                Ok((a, a_ty, f, target))
            })();
            let Ok((a_c, a_ty, f, target)) = built else {
                return;
            };
            let scope = Scope::empty();
            for t in [a_ty, a_c, f] {
                if let Ok(v) = core.eval(t, &scope) {
                    let _ = core.infer(v);
                }
            }
            core.steps = 0;
            let res = core.check(target, &scope, false).map(|_| ());
            out = (res, core.steps);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(out)
}

fn check_warmed_4097_step_budget(script: &Script, n: usize) -> Made<()> {
    let (ok_app, app_steps) = run_warmed_4097(script, n, false, LIMITS.max_steps)?;
    assert!(ok_app.is_ok(), "4097 warmed app failed: {ok_app:?}");
    let (under_app, _) = run_warmed_4097(script, n, false, app_steps.saturating_sub(1))?;
    assert_eq!(under_app, Err(Code::STEPS));
    assert_eq!(
        app_steps, 4_610,
        "4097 warmed app regressed past exact 4610 steps: {app_steps}"
    );
    let (ok_let, let_steps) = run_warmed_4097(script, n, true, LIMITS.max_steps)?;
    assert!(ok_let.is_ok(), "4097 warmed let failed: {ok_let:?}");
    let (under_let, _) = run_warmed_4097(script, n, true, let_steps.saturating_sub(1))?;
    assert_eq!(under_let, Err(Code::STEPS));
    Ok(())
}

#[test]
fn truncated_4096_4097_warmed_head_and_infer_match_base_steps() -> Made<()> {
    let n = TEL_MAX_PARAMS.saturating_add(1);
    let (arrow, app_4096, app_4097) = build_arrow_and_app_text(n);
    let mut text = String::from("(axiom A () Prop) (axiom a () A)\n");
    let _ = writeln!(text, "(axiom f () {arrow})");
    let _ = writeln!(text, "(def t () A (let g {arrow} f {app_4097}))");
    let script = Script::parse(&text)?;
    let run_def = |switches: Switches| -> Made<u64> {
        let setup = Setup {
            switches,
            limits: crate::limits::Limits {
                max_steps: LIMITS.max_steps,
                max_nodes: 2_097_152,
                max_depth: 400,
            },
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        let last_idx = script.items.len().saturating_sub(1);
        for item in script.items.iter().take(last_idx) {
            session.admit(item).map_err(|err| format!("{err:?}"))?;
        }
        let last_item = script.items.get(last_idx).ok_or("missing def item")?;
        session.admit(last_item).map_err(|err| format!("{err:?}"))?;
        Ok(session.checker.steps)
    };
    let base_steps = run_def(without(0))?;
    let head_steps = run_def(Switches::ALL)?;
    assert!(
        head_steps <= base_steps,
        "4097 warmed-head regressed steps: head={head_steps} > base={base_steps}"
    );
    check_warmed_4097_step_budget(&script, n)?;

    let mut exact_text = String::from("(axiom A () Prop) (axiom a () A)\n");
    let _ = writeln!(exact_text, "(axiom f () {arrow})");
    let _ = writeln!(
        exact_text,
        "(def t4096 () (-> A A) (let g {arrow} f {app_4096}))"
    );
    let _ = check_script_parity(&exact_text)?;
    check_truncated_infer(&arrow, n)
}
