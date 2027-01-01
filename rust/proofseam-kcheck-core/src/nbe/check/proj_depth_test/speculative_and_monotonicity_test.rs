use alloc::format;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::{Mode, Switches};
use super::super::super::term::Node;
use super::super::super::value::Scope;
use super::{REC_SCRIPT, const_term, const_val, named, proj_term_chain, proj_val_chain, with_core};
use crate::limits::Limits;

#[test]
fn deep_projection_preserves_switch_monotonicity_across_all_three_limits() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let measure = |on: Switches| -> Made<(u64, u32, u32)> {
        let probe = |limits: Limits| -> Made<Res<()>> {
            let base = Limits {
                max_steps: 1 << 20,
                max_nodes: 1 << 18,
                max_depth: 1 << 12,
            };
            let mut result = Ok(());
            with_core(&script, base, on, |core| {
                let s_name = named(core, "S")?;
                let a_term = const_term(core, "a")?;
                let t_chain = proj_term_chain(core, s_name, a_term, 64)?;
                let a_val = const_val(core, "a")?;
                let v_chain = proj_val_chain(core, s_name, a_val, 64)?;
                core.limits = limits;
                core.ceiling = limits.max_steps;
                result = core
                    .check(t_chain, &Scope::empty(), true)
                    .and_then(|_| core.infer(v_chain))
                    .and_then(|_| core.whnf(v_chain, Mode::Full))
                    .and_then(|_| core.quote(v_chain))
                    .map(|_| ());
                Ok(())
            })?;
            Ok(result)
        };
        let cliff = |high: u64, err: Code, make: &dyn Fn(u64) -> Limits| -> Made<u64> {
            let (mut lo, mut hi) = (0_u64, high);
            while lo < hi {
                let mid = lo.midpoint(hi);
                match probe(make(mid))? {
                    Ok(()) => hi = mid,
                    Err(code) if code == err => lo = mid.saturating_add(1),
                    Err(other) => return Err(format!("unexpected {other:?} at {mid}")),
                }
            }
            assert_eq!(probe(make(lo))?, Ok(()));
            if lo > 0 {
                assert_eq!(probe(make(lo.saturating_sub(1)))?, Err(err));
            }
            Ok(lo)
        };
        let base = Limits {
            max_steps: 1 << 20,
            max_nodes: 1 << 18,
            max_depth: 1 << 12,
        };
        let steps = cliff(base.max_steps, Code::STEPS, &|max_steps| Limits {
            max_steps,
            ..base
        })?;
        let nodes = cliff(u64::from(base.max_nodes), Fail::Nodes.into(), &|n| Limits {
            max_nodes: u32::try_from(n).unwrap_or(u32::MAX),
            ..base
        })?;
        let depth = cliff(u64::from(base.max_depth), Code::DEPTH, &|n| Limits {
            max_depth: u32::try_from(n).unwrap_or(u32::MAX),
            ..base
        })?;
        Ok((
            steps,
            u32::try_from(nodes).unwrap_or(u32::MAX),
            u32::try_from(depth).unwrap_or(u32::MAX),
        ))
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= none.0 && all.1 <= none.1 && all.2 <= none.2,
        "ALL={all:?} NONE={none:?}"
    );
    Ok(())
}

#[test]
fn speculative_proj_comparison_matches_depth_and_step_bounds() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let measure = |on: Switches| -> Made<(u64, usize, usize)> {
        let mut out = (0_u64, 0_usize, 0_usize);
        let limits = Limits {
            max_depth: 4,
            max_steps: 1 << 16,
            max_nodes: 1 << 16,
        };
        with_core(&script, limits, on, |core| {
            let s_name = named(core, "S")?;
            let a_val = const_val(core, "a")?;
            let b_val = const_val(core, "b")?;
            let lhs = proj_val_chain(core, s_name, a_val, 32)?;
            let rhs = proj_val_chain(core, s_name, b_val, 32)?;
            let before_steps = core.steps;
            let before_heap = core.heap.size();
            let before_cache: usize = core.caches.held().into_iter().sum();
            let res = core.attempt(128, |c| c.conv(lhs, rhs))?;
            assert_eq!(res, None);
            out = (
                core.steps.saturating_sub(before_steps),
                core.heap.size().saturating_sub(before_heap),
                core.caches
                    .held()
                    .into_iter()
                    .sum::<usize>()
                    .saturating_sub(before_cache),
            );
            Ok(())
        })?;
        Ok(out)
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= none.0 && all.1 <= none.1,
        "ALL={all:?} NONE={none:?}"
    );
    Ok(())
}

#[test]
fn speculative_proj_exact_parity_with_origin_main_bounds() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 4,
            max_steps: 1 << 16,
            max_nodes: 1 << 16,
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let a_val = const_val(core, "a")?;
            let b_val = const_val(core, "b")?;
            let t_pass = proj_term_chain(core, s_name, a_term, 3)?;
            let t_fail = proj_term_chain(core, s_name, a_term, 4)?;
            let v_three = proj_val_chain(core, s_name, a_val, 3)?;
            let v_four = proj_val_chain(core, s_name, a_val, 4)?;
            let v_five = proj_val_chain(core, s_name, a_val, 5)?;
            let v_diff_one = proj_val_chain(core, s_name, b_val, 1)?;
            let v_one = proj_val_chain(core, s_name, a_val, 1)?;
            let v_diff_five = proj_val_chain(core, s_name, b_val, 5)?;

            assert_eq!(
                core.attempt(64, |c| c.check(t_fail, &Scope::empty(), true).map(|t| t.ty))?,
                None
            );
            assert_eq!(core.attempt(64, |c| c.infer(v_four))?, None);
            assert_eq!(core.attempt(64, |c| c.quote(v_four))?, None);
            assert_eq!(core.attempt(64, |c| c.whnf(v_five, Mode::Full))?, None);
            assert_eq!(core.attempt(128, |c| c.conv(v_five, v_diff_five))?, None);

            assert!(
                core.attempt(64, |c| c.check(t_pass, &Scope::empty(), true).map(|t| t.ty))?
                    .is_some()
            );
            assert!(core.attempt(64, |c| c.infer(v_three))?.is_some());
            assert!(core.attempt(64, |c| c.quote(v_three))?.is_some());
            assert!(core.attempt(64, |c| c.whnf(v_three, Mode::Full))?.is_some());
            assert_eq!(
                core.attempt(128, |c| c.conv(v_one, v_diff_one))?,
                Some(false)
            );
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn nested_eval_and_proj_share_aggregate_live_frame_budget() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 16,
            max_nodes: 1 << 16,
            max_steps: 1 << 16,
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let s_ty = const_term(core, "S")?;
            let b0 = core.make(Node::BVar(0))?;
            let mut inner = a_term;
            for _ in 0..12 {
                inner = core.make(Node::Proj {
                    name: s_name,
                    idx: 0,
                    value: inner,
                })?;
            }
            let mut wrapped = inner;
            for _ in 0..10 {
                wrapped = core.make(Node::Let(s_ty, wrapped, b0))?;
            }
            core.limits.max_nodes = 20;
            assert_eq!(core.eval(wrapped, &Scope::empty()), Err(Fail::Nodes.into()));
            Ok(())
        })?;
    }
    Ok(())
}
