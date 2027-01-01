use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::{Reason, call_telescope, case_telescope, fvar_val, telescope_term};
use super::{base_script, mk_const, mk_dep_pi};
use crate::level::NameId;
use crate::limits::Limits;

fn assert_negative_controls(core: &mut Core<'_>) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, p_term) = mk_const(core, "P")?;
    let (b_id, b_term) = mk_const(core, "B")?;
    let (_, bad_target) = mk_const(core, "badTarget")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;

    let dead_let = core.make(Node::Let(sort1_term, b_term, a_term))?;
    let call_ty = core.make(Node::Pi(dead_let, b_term))?;
    let before = core.heap.vars_len();
    assert_eq!(
        call_telescope(core, call_ty, &[b_id], &mut BTreeMap::new()),
        Err(Code::from(Fail::Inductive(
            Reason::NonPositiveOccurrenceInDomainOrIndex
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    let short_ty = mk_dep_pi(core, 4, false, false, sort1_term)?;
    assert_eq!(
        telescope_term(core, short_ty, 0, &[], 5),
        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
    );
    assert_eq!(core.heap.vars_len(), before);

    let (_, alias_term) = mk_const(core, "piAlias")?;
    let alias_app = core.app(alias_term, a_term)?;
    assert_eq!(
        telescope_term(core, alias_app, 0, &[], 2),
        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
    );
    assert_eq!(core.heap.vars_len(), before);

    let (vars, _) = telescope_term(core, short_ty, 0, &[], 4)?;
    assert_eq!(
        case_telescope(core, a_term, 0, &vars, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorMissingParameter
        )))
    );
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(
        case_telescope(core, alias_app, 0, &vars, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorMissingParameter
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    assert_deep_negative_controls(core, a_term, p_term, b_id, b_term, bad_target, sort1_term)
}

fn assert_deep_negative_controls(
    core: &mut Core<'_>,
    a_term: TermId,
    p_term: TermId,
    b_id: NameId,
    b_term: TermId,
    bad_target: TermId,
    sort1_term: TermId,
) -> Res<()> {
    let before = core.heap.vars_len();
    let deep = 140_usize;
    let good_ty = mk_dep_pi(core, deep, false, false, sort1_term)?;
    let (deep_vars, _) = telescope_term(
        core,
        good_ty,
        0,
        &[],
        u32::try_from(deep).map_err(|_| Fail::Nodes)?,
    )?;
    let mut bad_params = deep_vars;
    let target_idx = bad_params.len().saturating_sub(1);
    *bad_params.get_mut(target_idx).ok_or(Fail::Invalid)? = bad_target;
    assert_eq!(
        case_telescope(core, good_ty, 0, &bad_params, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorParameterTypeMismatch
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    let mut doms = Vec::with_capacity(deep);
    for idx in 0..deep {
        if idx == deep.saturating_sub(5) {
            doms.push(b_term);
        } else if idx == 0 {
            doms.push(a_term);
        } else {
            let bv0 = core.make(Node::BVar(
                u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
            ))?;
            doms.push(core.app(p_term, bv0)?);
        }
    }
    let mut neg_deep = b_term;
    for &d in doms.iter().rev() {
        neg_deep = core.make(Node::Pi(d, neg_deep))?;
    }
    assert_eq!(
        call_telescope(core, neg_deep, &[b_id], &mut BTreeMap::new()),
        Err(Code::from(Fail::Inductive(
            Reason::NonPositiveOccurrenceInDomainOrIndex
        )))
    );
    assert_eq!(core.heap.vars_len(), before);
    let _ = fvar_val(core, *deep_vars_first(&bad_params)?)?;
    Ok(())
}

#[test]
fn dead_let_mention_and_negative_controls_report_exact_reasons() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = assert_negative_controls(core);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn deep_vars_first(vars: &[TermId]) -> Res<&TermId> {
    vars.first().ok_or_else(|| Fail::Invalid.into())
}

fn measure_step_budget(script: &Script, count: usize, arity: u32, label: &str) -> Made<u64> {
    let mut measure = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    measure.run(script).map_err(|err| format!("{err:?}"))?;
    let mut steps = 0_u64;
    let mut err = None;
    measure
        .checker
        .inside(&mut measure.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let ty = mk_dep_pi(core, count, false, false, sort1_term)?;
                let vars = if label == "case" {
                    telescope_term(core, ty, 0, &[], arity)?.0
                } else {
                    Vec::new()
                };
                let b_id = mk_const(core, "B")?.0;
                core.steps = 0;
                match label {
                    "tel" => {
                        let _ = telescope_term(core, ty, 0, &[], arity)?;
                    }
                    "case" => {
                        let _ = case_telescope(core, ty, 0, &vars, 0)?;
                    }
                    _ => {
                        let _ = call_telescope(core, ty, &[b_id], &mut BTreeMap::new())?;
                    }
                }
                steps = core.steps;
                assert_eq!(core.heap.vars_len(), 0);
                Ok(())
            })();
            err = res.err();
        })
        .map_err(|e| format!("{e:?}"))?;
    err.map_or(Ok(steps), |code| {
        Err(format!("measure {label} failed: {code:?}"))
    })
}

fn check_step_budget(
    script: &Script,
    count: usize,
    arity: u32,
    label: &str,
    budget: u64,
    target: u64,
) -> Made<()> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut check_err = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let ty = mk_dep_pi(core, count, false, false, sort1_term)?;
                let vars = if label == "case" {
                    telescope_term(core, ty, 0, &[], arity)?.0
                } else {
                    Vec::new()
                };
                let b_id = mk_const(core, "B")?.0;
                core.limits.max_steps = budget;
                core.ceiling = budget;
                core.steps = 0;
                let before = core.heap.vars_len();
                let got = match label {
                    "tel" => telescope_term(core, ty, 0, &[], arity).map(|_| ()),
                    "case" => case_telescope(core, ty, 0, &vars, 0).map(|_| ()),
                    _ => call_telescope(core, ty, &[b_id], &mut BTreeMap::new()).map(|_| ()),
                };
                assert_eq!(
                    core.heap.vars_len(),
                    before,
                    "{label} vars leak budget={budget}"
                );
                if budget < target {
                    assert_eq!(
                        got.err(),
                        Some(Code::STEPS),
                        "{label} budget={budget} target={target}"
                    );
                } else {
                    assert_eq!(got, Ok(()), "{label} budget={budget} target={target}");
                }
                Ok(())
            })();
            check_err = res.err();
        })
        .map_err(|e| format!("{e:?}"))?;
    check_err.map_or(Ok(()), |code| {
        Err(format!("{label} budget={budget}: {code:?}"))
    })
}

#[test]
fn tight_max_steps_and_max_nodes_fail_closed_with_zero_vars_leak() -> Made<()> {
    let script = base_script()?;
    let count = 160_usize;
    let arity = u32::try_from(count).map_err(|_| String::from("overflow"))?;

    for label in ["tel", "case", "call"] {
        let target = measure_step_budget(&script, count, arity, label)?;
        for budget in [
            0_u64,
            1,
            16,
            target.wrapping_shr(2),
            target.wrapping_shr(1),
            target.saturating_sub(1),
            target,
        ] {
            check_step_budget(&script, count, arity, label, budget, target)?;
        }
    }

    let tight_nodes = Limits {
        max_steps: LIMITS.max_steps,
        max_depth: LIMITS.max_depth,
        max_nodes: 512,
    };
    let mut session = Session::open(
        &script,
        Setup {
            limits: tight_nodes,
            ..Setup::PLAIN
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    let mut node_err = None;
    let _ = session.run(&script);
    let _ = session.checker.inside(&mut session.own.store, |core| {
        let res: Res<()> = (|| {
            core.reset();
            let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
            let sort1_term = core.make(Node::Sort(sort1))?;
            if let Ok(ty) = mk_dep_pi(core, count, false, false, sort1_term) {
                let before = core.heap.vars_len();
                let got = telescope_term(core, ty, 0, &[], arity);
                assert_eq!(core.heap.vars_len(), before);
                assert_eq!(got.err(), Some(Code::from(Fail::Nodes)));
            }
            Ok(())
        })();
        node_err = res.err();
    });
    node_err.map_or(Ok(()), |code| Err(format!("node limit: {code:?}")))
}
