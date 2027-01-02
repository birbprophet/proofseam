use alloc::format;
use alloc::string::String;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::super::value::{Cell, Reach, Scope};
use super::{build_pi_chain, lookup_name, open_session};
use crate::limits::Limits;

#[test]
fn curried_app_step_negative_controls_reject_in_fresh_checkers() {
    let text = "(axiom A () Type) (axiom B () Type) (axiom a () A) (axiom a2 () A) \
                (axiom b () B) (axiom P () (-> A Type)) (axiom pa () (P a)) (axiom pa2 () (P a2))";
    let check_chain = |mode: u8| -> Result<(), Code> {
        let mut session = open_session(text, Switches::ALL, 1 << 18, LIMITS.max_steps)
            .map_err(|_| Fail::Invalid)?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = (|| {
                    let a_ty = core.make(Node::Const {
                        name: lookup_name(core, "A")?,
                        levels: 0,
                    })?;
                    let a_val = core.make(Node::Const {
                        name: lookup_name(core, "a")?,
                        levels: 0,
                    })?;
                    let b_val = core.make(Node::Const {
                        name: lookup_name(core, "b")?,
                        levels: 0,
                    })?;
                    let p_const = core.make(Node::Const {
                        name: lookup_name(core, "P")?,
                        levels: 0,
                    })?;
                    let pa = core.make(Node::Const {
                        name: lookup_name(core, "pa")?,
                        levels: 0,
                    })?;
                    let pa2 = core.make(Node::Const {
                        name: lookup_name(core, "pa2")?,
                        levels: 0,
                    })?;
                    let count = 80_usize;
                    let tail_pi = build_pi_chain(core, a_ty, a_ty, 10)?;
                    let x_ref = core.make(Node::BVar(0))?;
                    let p_x = core.make(Node::app(p_const, x_ref))?;
                    let dep_pi = core.make(Node::pi(p_x, tail_pi))?;
                    let full_pi = build_pi_chain(core, a_ty, dep_pi, 69)?;
                    let full_pi_val = core.eval(full_pi, &Scope::empty())?;
                    let f_val = core.heap.local(0, full_pi_val)?;
                    let f_term = core.make(Node::FVar {
                        id: f_val.0,
                        level: Reach::EMPTY,
                    })?;
                    let mut args = alloc::vec![a_val; count];
                    if let Some(slot) = args.get_mut(69) {
                        *slot = if mode == 3 { pa2 } else { pa };
                    }
                    if mode == 1
                        && let Some(slot) = args.get_mut(75)
                    {
                        *slot = b_val;
                    }
                    if mode == 2 {
                        args.push(a_val);
                    }
                    let mut term = f_term;
                    for &arg in &args {
                        term = core.make(Node::app(term, arg))?;
                    }
                    let _ = core.check(term, &Scope::empty(), true)?;
                    Ok(())
                })();
            })
            .map_err(|_| Fail::Invalid)?;
        out
    };
    assert_eq!(check_chain(0), Ok(()));
    assert!(matches!(
        check_chain(1),
        Err(code) if matches!(code.fail(0), Fail::Mismatch(_))
    ));
    assert!(matches!(
        check_chain(2),
        Err(code) if matches!(code.fail(0), Fail::NotFunction(_))
    ));
    assert!(matches!(
        check_chain(3),
        Err(code) if matches!(code.fail(0), Fail::Mismatch(_))
    ));
}

#[test]
fn conv_spines_detects_single_arg_diff_across_app_and_app_step() -> Made<()> {
    let text = "(axiom A () Type) (axiom a () A) (axiom b () A)";
    let run_cmp = |diff_at: Option<usize>| -> Made<bool> {
        let mut session = open_session(text, Switches::ALL, 1 << 18, LIMITS.max_steps)?;
        let mut out: Option<Result<bool, Code>> = None;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = Some((|| {
                    let a_ty_name = lookup_name(core, "A")?;
                    let a_name = lookup_name(core, "a")?;
                    let b_name = lookup_name(core, "b")?;
                    let a_ty_term = core.make(Node::Const {
                        name: a_ty_name,
                        levels: 0,
                    })?;
                    let a_val = core.heap.make(Cell::Const {
                        name: a_name,
                        levels: 0,
                    })?;
                    let b_val = core.heap.make(Cell::Const {
                        name: b_name,
                        levels: 0,
                    })?;
                    let arity = 80_usize;
                    let fn_ty_term = build_pi_chain(core, a_ty_term, a_ty_term, arity)?;
                    let fn_ty = core.eval(fn_ty_term, &Scope::empty())?;
                    let head = core.heap.local(0, fn_ty)?;
                    let left_args = alloc::vec![a_val; arity];
                    let mut right_args = alloc::vec![a_val; arity];
                    if let Some(idx) = diff_at
                        && let Some(slot) = right_args.get_mut(idx)
                    {
                        *slot = b_val;
                    }
                    let left = core.heap.apply(head, &left_args)?;
                    let right = core.heap.apply(head, &right_args)?;
                    core.conv(left, right)
                })());
            })
            .map_err(|err| format!("{err:?}"))?;
        out.ok_or_else(|| String::from("missing result"))?
            .map_err(|err| format!("{err:?}"))
    };
    assert!(run_cmp(None)?);
    assert!(!run_cmp(Some(3))?);
    assert!(!run_cmp(Some(70))?);
    Ok(())
}

fn batched_wrapper_script(arity: usize, bad_last: bool) -> String {
    let mut f_ty = String::from("A");
    for _ in 0..arity {
        f_ty = format!("(-> A {f_ty})");
    }
    let mut target = String::from("A");
    for _ in 0..40 {
        target = format!("(I {target})");
    }
    let mut call = String::from("f");
    for idx in 0..arity {
        let arg = if bad_last && idx == arity.saturating_sub(1) {
            "b"
        } else {
            "a"
        };
        call = format!("({call} {arg})");
    }
    format!(
        "(axiom A () Type) (axiom B () Type) (axiom a () A) (axiom b () B) \
         (axiom f () {f_ty}) \
         (def I () (-> Type Type) (\\ (X Type) (let y Type (-> X X) X))) \
         (def t () {target} (let x A {call} x))"
    )
}

#[test]
fn batched_arities_preserve_flat_node_budget_under_normal_caches() -> Made<()> {
    let run_limits = |text: &str, max_nodes: u32| -> Result<(), String> {
        let script = Script::parse(text)?;
        let mut session = Session::open(
            &script,
            Setup {
                switches: Switches::ALL,
                limits: Limits {
                    max_steps: 4_000_000,
                    max_depth: 400,
                    max_nodes,
                },
                ..Setup::PLAIN
            },
        )
        .map_err(|err| format!("open failed: {err:?}"))?;
        session
            .run(&script)
            .map_err(|err| format!("run failed: {err:?}"))
    };
    let mut base_min = None;
    for arity in [16_usize, 17, 18, 25] {
        let ok_script = batched_wrapper_script(arity, false);
        run_limits(&ok_script, 92)
            .map_err(|err| format!("arity={arity} rejected at 92/400/4M: {err}"))?;
        let mut lo = 1_u32;
        let mut hi = 92_u32;
        while lo < hi {
            let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
            if run_limits(&ok_script, mid).is_ok() {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(lo <= 87, "arity={arity} needed max_nodes={lo} > 87");
        if let Some(expected) = base_min {
            assert_eq!(lo, expected, "arity={arity} shifted min max_nodes");
        } else {
            base_min = Some(lo);
        }
        let bad_script = batched_wrapper_script(arity, true);
        assert!(
            run_limits(&bad_script, 92).is_err(),
            "arity={arity} negative control unexpectedly passed"
        );
    }
    let script_64 = batched_wrapper_script(64, false);
    run_limits(&script_64, 256).map_err(|err| format!("arity=64 rejected at 256/400/4M: {err}"))?;
    assert!(
        run_limits(&batched_wrapper_script(64, true), 256).is_err(),
        "arity=64 negative control unexpectedly passed"
    );
    Ok(())
}
