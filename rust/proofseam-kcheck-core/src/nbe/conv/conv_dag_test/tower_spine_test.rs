extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::{
    BIG_LIMITS, base_script, build_nested_dep_pair, build_pi_spine, build_pi_tower, const_term,
    eval_top, inside_ok, open_session, setup_with, without,
};
use crate::limits::Limits;

fn build_lam_spine(
    core: &mut Core<'_>,
    dom: TermId,
    leaf: TermId,
    depth: usize,
) -> Made<Vec<TermId>> {
    let mut out = Vec::with_capacity(depth.saturating_add(1));
    let mut cur = leaf;
    out.push(cur);
    for _ in 0..depth {
        cur = core
            .make(Node::lam(dom, cur))
            .map_err(|err| format!("{err:?}"))?;
        out.push(cur);
    }
    Ok(out)
}

fn run_tower_conv(
    script: &Script,
    switches: Switches,
    depth: usize,
    valid: bool,
) -> Made<(bool, u64)> {
    let mut session = open_session(script, setup_with(switches, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let rhs_leaf = const_term(core, if valid { "D" } else { "B" })?;
        let left_t = build_pi_tower(core, a, depth)?;
        let right_t = build_pi_tower(core, rhs_leaf, depth)?;
        let lv = eval_top(core, left_t)?;
        let rv = eval_top(core, right_t)?;
        core.steps = 0;
        let before = core.heap.vars_len();
        let res = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
        assert_eq!(
            core.heap.vars_len(),
            before,
            "vars leak tower depth={depth}"
        );
        Ok((res, core.steps))
    })
}

#[test]
fn shared_pi_tower_matches_none_and_scales_linearly() -> Made<()> {
    let script = base_script()?;
    for depth in [4_usize, 8, 12] {
        let (ok_all, steps_all) = run_tower_conv(&script, Switches::ALL, depth, true)?;
        let (ok_none, steps_none) = run_tower_conv(&script, Switches::NONE, depth, true)?;
        let (ok_no4, _) = run_tower_conv(&script, without(4), depth, true)?;
        let (ok_no7, _) = run_tower_conv(&script, without(7), depth, true)?;
        assert!(ok_all);
        assert_eq!(ok_all, ok_none, "depth={depth} none");
        assert_eq!(ok_all, ok_no4, "depth={depth} no4");
        assert_eq!(ok_all, ok_no7, "depth={depth} no7");
        assert!(
            steps_all < steps_none,
            "expected cache speedup at depth={depth}: all={steps_all} none={steps_none}"
        );
    }
    let (ok_no7_100, steps_no7_100) = run_tower_conv(&script, without(7), 100, true)?;
    let (ok_100, steps_100) = run_tower_conv(&script, Switches::ALL, 100, true)?;
    assert!(ok_no7_100 && ok_100);
    assert!(
        steps_100 < steps_no7_100,
        "expected fixed speedup at 100: all={steps_100} no7={steps_no7_100}"
    );
    let (ok_400, steps_400) = run_tower_conv(&script, Switches::ALL, 400, true)?;
    let (ok_800, steps_800) = run_tower_conv(&script, Switches::ALL, 800, true)?;
    let (ok_wide, steps_wide) = run_tower_conv(&script, Switches::ALL, 1600, true)?;
    assert!(ok_400 && ok_800 && ok_wide);
    assert!(
        steps_800 <= steps_400.saturating_mul(3),
        "superlinear 400->800: {steps_400} -> {steps_800}"
    );
    assert!(
        steps_wide <= steps_400.saturating_mul(6),
        "superlinear 400->1600: {steps_400} -> {steps_wide}"
    );
    Ok(())
}

#[test]
fn shared_pi_tower_fits_within_reduced_stack_headroom() -> Made<()> {
    const LIMIT: usize = 1280 * 1024;
    let handle = std::thread::Builder::new()
        .stack_size(LIMIT)
        .spawn(shared_pi_tower_matches_none_and_scales_linearly)
        .map_err(|err| format!("{err}"))?;
    handle
        .join()
        .map_err(|_| String::from("shared_pi_tower overflowed reduced stack"))?
}

fn run_spine_order(
    script: &Script,
    switches: Switches,
    depth: usize,
    is_lam: bool,
    top_down: bool,
) -> Made<(bool, u64)> {
    let mut session = open_session(script, setup_with(switches, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let (left_terms, right_terms) = if is_lam {
            let l0 = const_term(core, "a0")?;
            let r0 = const_term(core, "d0")?;
            (
                build_lam_spine(core, a, l0, depth)?,
                build_lam_spine(core, d, r0, depth)?,
            )
        } else {
            (
                build_pi_spine(core, a, a, depth)?,
                build_pi_spine(core, d, d, depth)?,
            )
        };
        let mut left_vals = Vec::with_capacity(left_terms.len());
        let mut right_vals = Vec::with_capacity(right_terms.len());
        for &lt in &left_terms {
            left_vals.push(eval_top(core, lt)?);
        }
        for &rt in &right_terms {
            right_vals.push(eval_top(core, rt)?);
        }
        core.steps = 0;
        let before = core.heap.vars_len();
        let mut all_ok = true;
        if top_down {
            for k in (1..=depth).rev() {
                let (Some(&lv), Some(&rv)) = (left_vals.get(k), right_vals.get(k)) else {
                    return Err(String::from("missing val"));
                };
                all_ok &= core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
            }
        } else {
            for k in 1..=depth {
                let (Some(&lv), Some(&rv)) = (left_vals.get(k), right_vals.get(k)) else {
                    return Err(String::from("missing val"));
                };
                all_ok &= core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
            }
        }
        Ok((all_ok, core.steps))
    })
}

#[test]
fn shared_pi_and_lam_spine_match_none_and_scale_linearly() -> Made<()> {
    let script = base_script()?;
    for is_lam in [false, true] {
        for top_down in [false, true] {
            let (ok_all, steps_all) =
                run_spine_order(&script, Switches::ALL, 200, is_lam, top_down)?;
            let (ok_none, steps_none) =
                run_spine_order(&script, Switches::NONE, 200, is_lam, top_down)?;
            assert!(ok_all);
            assert_eq!(ok_all, ok_none, "lam={is_lam} td={top_down}");
            if !top_down {
                assert!(
                    steps_all < steps_none,
                    "lam={is_lam} bu: all={steps_all} none={steps_none}"
                );
                let (ok_500, steps_500) =
                    run_spine_order(&script, Switches::ALL, 500, is_lam, false)?;
                let (ok_2000, steps_2000) =
                    run_spine_order(&script, Switches::ALL, 2000, is_lam, false)?;
                assert!(ok_500 && ok_2000);
                assert!(
                    steps_2000 <= steps_500.saturating_mul(8),
                    "superlinear lam={is_lam} bu: 500={steps_500} 2000={steps_2000}"
                );
            }
        }
    }

    let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    let steps_small = inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let tail = build_pi_spine(core, a, a, 100)?;
        let &last = tail.last().ok_or("empty")?;
        let lt = core
            .make(Node::pi(a, last))
            .map_err(|err| format!("{err:?}"))?;
        let rt = core
            .make(Node::pi(d, last))
            .map_err(|err| format!("{err:?}"))?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.steps = 0;
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        Ok(core.steps)
    })?;
    let mut big_sess = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    let steps_big = inside_ok(&mut big_sess, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let tail = build_pi_spine(core, a, a, 8000)?;
        let &last = tail.last().ok_or("empty")?;
        let lt = core
            .make(Node::pi(a, last))
            .map_err(|err| format!("{err:?}"))?;
        let rt = core
            .make(Node::pi(d, last))
            .map_err(|err| format!("{err:?}"))?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.steps = 0;
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        Ok(core.steps)
    })?;
    assert_eq!(steps_small, steps_big, "shared tail should be O(1)");
    Ok(())
}

#[test]
fn domain_mismatch_and_errors_restore_vars_len() -> Made<()> {
    let script = base_script()?;
    for is_lam in [false, true] {
        for depth in [1_usize, 5, 32, 64] {
            for mismatch in [
                None,
                Some(0),
                Some(1.min(depth.saturating_sub(1))),
                Some(depth >> 1),
                Some(depth.saturating_sub(1)),
            ] {
                let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
                inside_ok(&mut session, |core| {
                    core.reset();
                    let (lv, rv) = build_nested_dep_pair(core, depth, mismatch, is_lam)?;
                    let before = core.heap.vars_len();
                    let res = core
                        .resolve(super::super::Step::Binders(lv, rv))
                        .map_err(|err| format!("{err:?}"))?;
                    let after = core.heap.vars_len();
                    assert_eq!(
                        after, before,
                        "vars leaked lam={is_lam} depth={depth} mismatch={mismatch:?}"
                    );
                    assert_eq!(
                        res,
                        mismatch.is_none(),
                        "lam={is_lam} depth={depth} mismatch={mismatch:?}"
                    );
                    Ok(())
                })?;
            }
        }
    }

    for max_steps in [1_u64, 2, 3, 5, 10, 20, 40, 80, 160, 320] {
        let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let (lv, rv) = build_nested_dep_pair(core, 40, Some(30), false)?;
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let before = core.heap.vars_len();
            let res = core.resolve(super::super::Step::Binders(lv, rv));
            assert_eq!(core.heap.vars_len(), before, "max_steps={max_steps}");
            assert!(
                matches!(res, Ok(false) | Err(Code::STEPS)),
                "max_steps={max_steps}: {res:?}"
            );
            Ok(())
        })?;
    }

    let base_nodes = {
        let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let _ = build_nested_dep_pair(core, 40, Some(35), false)?;
            Ok(core.heap.size())
        })?
    };
    for delta in [1_usize, 4, 16, 40, 80, 160] {
        let max_nodes =
            u32::try_from(base_nodes.saturating_add(delta)).unwrap_or(BIG_LIMITS.max_nodes);
        let limits = Limits {
            max_nodes,
            ..BIG_LIMITS
        };
        let mut session = open_session(&script, setup_with(Switches::ALL, limits))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let Ok((lv, rv)) = build_nested_dep_pair(core, 40, Some(35), false) else {
                return Ok(());
            };
            let before = core.heap.vars_len();
            let res = core.resolve(super::super::Step::Binders(lv, rv));
            assert_eq!(core.heap.vars_len(), before, "nodes delta={delta}");
            assert!(
                res == Ok(false) || res == Err(Code::from(Fail::Nodes)),
                "nodes delta={delta}: {res:?}"
            );
            Ok(())
        })?;
    }
    Ok(())
}
