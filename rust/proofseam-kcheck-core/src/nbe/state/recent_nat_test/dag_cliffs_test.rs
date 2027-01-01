use alloc::format;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::term::TermId;
use super::super::Switches;
use super::{ARITHMETIC, FAMILIES, TOP};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;
use crate::nat::Nat;

const DISTRACTORS: usize = 16;

fn find_node_cliff(script: &Script, depth: usize, switches: Switches, upper: u32) -> u32 {
    let mut lo = 1_u32;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_nodes: mid,
            ..LIMITS
        };
        let res = match eval_dag_with(script, depth, switches, limits, None) {
            Ok((inner, _, _, _)) => inner,
            Err(_) => Err(Fail::Nodes.into()),
        };
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn find_depth_cliff(script: &Script, depth: usize, switches: Switches, upper: u32) -> Made<u32> {
    let mut lo = 1_u32;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_depth: mid,
            ..LIMITS
        };
        let (res, _, _, _) = eval_dag_with(script, depth, switches, limits, None)?;
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

fn build_script() -> Made<Script> {
    Script::parse(&[FAMILIES, ARITHMETIC].concat())
}

fn open_session(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn push_nat(session: &mut Session, value: Nat) -> Made<ExportId> {
    let lit = session
        .own
        .store
        .intern_nat(value)
        .ok_or("intern_nat failed")?;
    session
        .own
        .store
        .push_export(ExportNode::Lit(lit))
        .ok_or_else(|| "push_export failed".into())
}

fn push_const(session: &mut Session, name: &str) -> Made<ExportId> {
    let id = session
        .own
        .store
        .names
        .lookup(name)
        .ok_or_else(|| format!("missing constant {name}"))?;
    let levels = session
        .own
        .store
        .intern_levels(&[])
        .ok_or("intern_levels failed")?;
    session
        .own
        .store
        .push_export(ExportNode::Const(id, levels))
        .ok_or_else(|| "push_export failed".into())
}

fn push_app(session: &mut Session, f: ExportId, x: ExportId) -> Made<ExportId> {
    session
        .own
        .store
        .push_export(ExportNode::App(f, x))
        .ok_or_else(|| "push_export failed".into())
}

fn push_add(session: &mut Session, add_fn: ExportId, a: ExportId, b: ExportId) -> Made<ExportId> {
    let partial = push_app(session, add_fn, a)?;
    push_app(session, partial, b)
}

fn resolve_term(session: &Session, id: ExportId) -> Made<TermId> {
    let expr = session
        .own
        .store
        .resolve_export(id)
        .ok_or("resolve_export failed")?;
    Ok(TermId(expr.0))
}

fn build_large_nat_dag(session: &mut Session, depth: usize) -> Made<(ExportId, Nat, ExportId)> {
    let add_fn = push_const(session, "Nat.add")?;
    let base_val = Nat::ONE.shl(4096).add(&Nat::ONE);
    let base_term = push_nat(session, base_val.clone())?;
    let mut cur_term = base_term;
    let mut cur_val = base_val.clone();
    for level in 0..depth {
        let mut mask_term: Option<ExportId> = None;
        let mut mask_val = Nat::ZERO;
        for idx in 0..DISTRACTORS {
            let offset_u64 = u64::try_from(
                level
                    .saturating_mul(17)
                    .saturating_add(idx)
                    .saturating_add(1),
            )
            .unwrap_or(1);
            let offset_term = push_nat(session, Nat::from_u64(offset_u64))?;
            let d_term = push_add(session, add_fn, base_term, offset_term)?;
            let d_val = base_val.add(&Nat::from_u64(offset_u64));
            match mask_term {
                None => {
                    mask_term = Some(d_term);
                    mask_val = d_val;
                }
                Some(prev_term) => {
                    mask_term = Some(push_add(session, add_fn, prev_term, d_term)?);
                    mask_val = mask_val.add(&d_val);
                }
            }
        }
        let mask_term = mask_term.ok_or("missing distractor chain")?;
        let left_term = push_add(session, add_fn, cur_term, mask_term)?;
        cur_term = push_add(session, add_fn, left_term, cur_term)?;
        cur_val = cur_val.add(&mask_val).add(&cur_val);
    }
    let expected_term = push_nat(session, cur_val.clone())?;
    Ok((cur_term, cur_val, expected_term))
}

fn eval_dag_with(
    script: &Script,
    depth: usize,
    switches: Switches,
    limits: Limits,
    expected_override: Option<Nat>,
) -> Made<(Result<bool, Code>, u64, usize, usize)> {
    let mut session = open_session(script, switches, limits)?;
    let (dag_export, dag_val, expected_export) = build_large_nat_dag(&mut session, depth)?;
    let target_export = match expected_override {
        Some(other) => push_nat(&mut session, other)?,
        None => expected_export,
    };
    let dag_term = resolve_term(&session, dag_export)?;
    let target_term = resolve_term(&session, target_export)?;
    let mut out: Option<(Result<bool, Code>, u64, usize, usize)> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            let result = (|| -> Result<bool, Code> {
                let lhs = core.eval(dag_term, &TOP)?;
                let rhs = core.eval(target_term, &TOP)?;
                core.conv(lhs, rhs)
            })();
            out = Some((
                result,
                core.steps,
                core.caches.recent.len(),
                core.caches.recent.size(),
            ));
        })
        .map_err(|e| format!("{e:?}"))?;
    let (result, steps, recent_len, recent_bytes) = out.ok_or("missing inside output")?;
    let _ = dag_val;
    Ok((result, steps, recent_len, recent_bytes))
}

fn find_step_cliff(script: &Script, depth: usize, switches: Switches, upper: u64) -> Made<u64> {
    let mut lo = 1_u64;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_steps: mid,
            ..LIMITS
        };
        let (res, _, _, _) = eval_dag_with(script, depth, switches, limits, None)?;
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

#[test]
fn large_nat_shared_dag_d19_d20_and_tamper_fail_closed() -> Made<()> {
    let script = build_script()?;
    let (res19, steps19, len19, bytes19) = eval_dag_with(&script, 19, Switches::ALL, LIMITS, None)?;
    assert_eq!(res19, Ok(true));
    assert!(len19 > 16);
    assert!(bytes19 > 0);
    assert!(steps19 < 1_000_000, "d19 steps={steps19}");

    let (res20, steps20, len20, bytes20) = eval_dag_with(&script, 20, Switches::ALL, LIMITS, None)?;
    assert_eq!(res20, Ok(true));
    assert!(len20 > 16);
    assert!(bytes20 > 0);
    assert!(steps20 < 1_000_000, "d20 steps={steps20}");

    let mut tamper_session = open_session(&script, Switches::ALL, LIMITS)?;
    let (_, expected19, _) = build_large_nat_dag(&mut tamper_session, 19)?;
    let (tamper_res, _, _, _) = eval_dag_with(
        &script,
        19,
        Switches::ALL,
        LIMITS,
        Some(expected19.add(&Nat::ONE)),
    )?;
    assert_eq!(tamper_res, Ok(false));

    let (none_res8, none_steps8, none_len8, none_bytes8) =
        eval_dag_with(&script, 8, Switches::NONE, LIMITS, None)?;
    let (all_res8, all_steps8, all_len8, all_bytes8) =
        eval_dag_with(&script, 8, Switches::ALL, LIMITS, None)?;
    assert_eq!(none_res8, Ok(true));
    assert_eq!(all_res8, Ok(true));
    assert_eq!(none_len8, 0);
    assert_eq!(none_bytes8, 0);
    assert!(all_len8 > 16);
    assert!(all_bytes8 > 0);
    assert!(all_steps8 < none_steps8);

    let none_cliff = find_step_cliff(&script, 8, Switches::NONE, none_steps8.saturating_add(1))?;
    let all_cliff = find_step_cliff(&script, 8, Switches::ALL, all_steps8.saturating_add(1))?;
    assert!(all_cliff <= none_cliff);

    let none_node_cliff = find_node_cliff(&script, 8, Switches::NONE, LIMITS.max_nodes);
    let all_node_cliff = find_node_cliff(&script, 8, Switches::ALL, LIMITS.max_nodes);
    assert!(all_node_cliff <= none_node_cliff);

    let none_depth_cliff = find_depth_cliff(&script, 8, Switches::NONE, LIMITS.max_depth)?;
    let all_depth_cliff = find_depth_cliff(&script, 8, Switches::ALL, LIMITS.max_depth)?;
    assert!(all_depth_cliff <= none_depth_cliff);

    let (none_err19, _, none_len19, none_bytes19) = eval_dag_with(
        &script,
        19,
        Switches::NONE,
        Limits {
            max_steps: steps19.saturating_mul(2),
            ..LIMITS
        },
        None,
    )?;
    assert_eq!(none_err19, Err(Code::STEPS));
    assert_eq!(none_len19, 0);
    assert_eq!(none_bytes19, 0);
    Ok(())
}
