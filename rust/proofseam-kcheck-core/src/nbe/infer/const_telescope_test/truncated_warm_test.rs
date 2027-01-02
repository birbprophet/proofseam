use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::super::constant::TEL_MAX_PARAMS;
use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::Switches;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use super::{Verdict, check_script_parity, fail_tag, format_val, without};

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
    checked: bool,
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
                if checked {
                    let _ = core.check(t, &scope, true);
                } else if let Ok(v) = core.eval(t, &scope) {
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
    let (ok_app, app_steps) = run_warmed_4097(script, n, false, true, LIMITS.max_steps)?;
    assert!(ok_app.is_ok(), "4097 warmed app failed: {ok_app:?}");
    let (under_app, _) = run_warmed_4097(script, n, false, true, app_steps.saturating_sub(1))?;
    assert_eq!(under_app, Err(Code::STEPS));
    assert_eq!(
        app_steps, 4_610,
        "4097 warmed app regressed past exact 4610 steps: {app_steps}"
    );
    let (inferred, steps) = run_warmed_4097(script, n, false, false, LIMITS.max_steps)?;
    assert_eq!(inferred, Ok(()));
    assert!(steps > app_steps);
    let (under, _) = run_warmed_4097(script, n, false, false, steps.saturating_sub(1))?;
    assert_eq!(under, Err(Code::STEPS));
    let (exact, _) = run_warmed_4097(script, n, false, false, steps)?;
    assert_eq!(exact, Ok(()));
    let (ok_let, let_steps) = run_warmed_4097(script, n, true, true, LIMITS.max_steps)?;
    assert!(ok_let.is_ok(), "4097 warmed let failed: {ok_let:?}");
    let (under_let, _) = run_warmed_4097(script, n, true, true, let_steps.saturating_sub(1))?;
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
