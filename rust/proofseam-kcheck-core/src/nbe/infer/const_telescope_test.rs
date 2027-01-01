mod controls_and_limits_test;
mod parity_and_scaling_test;
mod truncated_warm_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::TermId;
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
