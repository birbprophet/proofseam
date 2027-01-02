use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Session};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::super::value::{Cell, Shape};
use super::{
    BIG_LIMITS, base_script, build_closed_telescope, build_open_telescope, close_pi_chain,
    format_sort, infer_pi_ref, make_const_term, open_and_run, without,
};

#[test]
fn closed_shared_pi_telescope_scales_linearly_and_matches_ref() -> Made<()> {
    let script = base_script()?;
    let count = 200_usize;
    let measure = |switches: Switches, use_ref: bool| -> Made<(Vec<String>, u64, usize, usize)> {
        let mut s = open_and_run(&script, switches, BIG_LIMITS)?;
        let mut out: Made<(Vec<String>, u64, usize, usize)> = Err("uninitialized".into());
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                let res = (|| -> Res<(Vec<String>, u64, usize, usize)> {
                    let (top, scope) = build_closed_telescope(core, count, false)?;
                    let vals = close_pi_chain(core, top, &scope, count)?;
                    core.steps = 0;
                    let before_vars = core.heap.vars_len();
                    let mut results = Vec::with_capacity(vals.len());
                    for val in vals {
                        let sort = if use_ref {
                            infer_pi_ref(core, val)?
                        } else {
                            core.infer_pi(val)?
                        };
                        if core.heap.vars_len() != before_vars {
                            return Err(Fail::Invalid.into());
                        }
                        results.push(format_sort(core, sort));
                    }
                    Ok((
                        results,
                        core.steps,
                        core.caches.recall.held(),
                        core.caches.infer_pi.held(),
                    ))
                })();
                out = res.map_err(|e| format!("{e:?}"));
            })
            .map_err(|e| format!("{e:?}"))?;
        out
    };
    let (res_ref, steps_ref, _, _) = measure(Switches::NONE, true)?;
    let (res_none, steps_none, recall_none, pi_none) = measure(Switches::NONE, false)?;
    let (res_no0, _, recall_no0, pi_no0) = measure(without(0), false)?;
    let (res_all, steps_all, recall_all, pi_all) = measure(Switches::ALL, false)?;
    assert_eq!(res_all, res_ref);
    assert_eq!(res_none, res_ref);
    assert_eq!(res_no0, res_ref);
    assert_eq!(recall_none, 0);
    assert_eq!(recall_no0, 0);
    assert_eq!(recall_all, 0, "infer_pi must never write Recall");
    assert_eq!(pi_none, 0);
    assert_eq!(pi_no0, 0);
    assert!(pi_all > 0, "expected InferPiCache entries under ALL");
    assert!(
        steps_all.saturating_mul(10) < steps_none,
        "expected linear speedup: all={steps_all} none={steps_none} ref={steps_ref}"
    );
    Ok(())
}

fn run_diamond_case(s: &mut Session) -> Made<(String, u64)> {
    let mut out = (String::new(), 0_u64);
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let z = core.levels.zero();
            let s1 = core.levels.succ(z).unwrap_or(z);
            let Ok(mut cur) = core.make(Node::Sort(s1)) else {
                return;
            };
            for _ in 0..12 {
                cur = match core.make(Node::pi(cur, cur)) {
                    Ok(v) => v,
                    Err(_) => return,
                };
            }
            let Ok(scope) = core.heap.scope(0) else {
                return;
            };
            let Ok(val) = core.heap.close(Shape::Pi, cur, &scope) else {
                return;
            };
            core.steps = 0;
            let before_vars = core.heap.vars_len();
            let Ok(sort) = core.infer_pi(val) else {
                return;
            };
            assert_eq!(core.heap.vars_len(), before_vars);
            out = (format_sort(core, sort), core.steps);
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(out)
}

fn run_piof_case(s: &mut Session) -> Made<(String, usize, usize)> {
    let mut out: Made<(String, usize, usize)> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<(String, usize, usize)> {
                let a_term = make_const_term(core, "A", 0)?;
                let p_term = make_const_term(core, "P", 0)?;
                let b_term = make_const_term(core, "B", 0)?;
                let mut body = b_term;
                for idx in (1..12_usize).rev() {
                    let shift = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
                    let bv = core.make(Node::BVar(shift))?;
                    let dom = core.make(Node::app(p_term, bv))?;
                    body = core.make(Node::lam(dom, body))?;
                }
                let lam_term = core.make(Node::lam(a_term, body))?;
                let scope = core.heap.scope(0)?;
                let lam = core.eval(lam_term, &scope)?;
                let pi_of = core.heap.make(Cell::PiOf(lam))?;
                let before_recall = core.caches.recall.held();
                let before_pi = core.caches.infer_pi.held();
                let before_vars = core.heap.vars_len();
                let sort = core.infer_pi(pi_of)?;
                if core.heap.vars_len() != before_vars {
                    return Err(Fail::Invalid.into());
                }
                Ok((
                    format_sort(core, sort),
                    core.caches.recall.held().saturating_sub(before_recall),
                    core.caches.infer_pi.held().saturating_sub(before_pi),
                ))
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    out
}

#[test]
fn diamond_and_open_and_multi_closure_and_piof_match_ref() -> Made<()> {
    let script = base_script()?;
    let mut s_all = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut s_none = open_and_run(&script, Switches::NONE, BIG_LIMITS)?;
    let (d_all, d_all_steps) = run_diamond_case(&mut s_all)?;
    let (d_none, d_none_steps) = run_diamond_case(&mut s_none)?;
    assert_ne!(d_all, "");
    assert_eq!(d_all, d_none);
    assert!(
        d_all_steps < d_none_steps,
        "diamond steps all={d_all_steps} none={d_none_steps}"
    );
    for (free_vars, tail_len) in [(3_usize, 40_usize), (14, 30), (16, 24), (36, 44)] {
        let run_open = |s: &mut Session, use_ref: bool| -> Made<Vec<String>> {
            let mut out: Made<Vec<String>> = Err("uninitialized".into());
            s.checker
                .inside(&mut s.own.store, |core| {
                    core.reset();
                    let res = (|| -> Res<Vec<String>> {
                        let (vals, _) = build_open_telescope(core, free_vars, tail_len)?;
                        let before_vars = core.heap.vars_len();
                        let mut sorts = Vec::with_capacity(vals.len());
                        for val in vals {
                            let sort = if use_ref {
                                infer_pi_ref(core, val)?
                            } else {
                                core.infer_pi(val)?
                            };
                            if core.heap.vars_len() != before_vars {
                                return Err(Fail::Invalid.into());
                            }
                            sorts.push(format_sort(core, sort));
                        }
                        Ok(sorts)
                    })();
                    out = res.map_err(|e| format!("{e:?}"));
                })
                .map_err(|e| format!("{e:?}"))?;
            out
        };
        assert_eq!(
            run_open(&mut s_all, false)?,
            run_open(&mut s_none, true)?,
            "open mismatch for free={free_vars} tail={tail_len}"
        );
    }
    let (piof_sort, piof_recall_added, piof_pi_added) = run_piof_case(&mut s_all)?;
    assert_eq!(piof_sort, "(Sort (s 0))");
    assert_eq!(piof_recall_added, 0, "PiOf(lam) must never write recall");
    assert_eq!(piof_pi_added, 0, "PiOf(lam) must never write infer_pi");
    Ok(())
}

#[test]
fn pending_rollback_and_error_unwinding_leave_recall_and_vars_clean() -> Made<()> {
    let script = base_script()?;
    let mut s = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut out: Made<()> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<()> {
                let (top, scope) = build_closed_telescope(core, 40, false)?;
                let val = core.heap.close(Shape::Pi, top, &scope)?;
                let before_recall = core.caches.recall.held();
                let before_pi = core.caches.infer_pi.held();
                let before_vars = core.heap.vars_len();
                core.caches.begin_pending();
                let ok = core.infer_pi(val);
                if ok.is_err()
                    || core.heap.vars_len() != before_vars
                    || core.caches.recall.held() != before_recall
                    || core.caches.infer_pi.held() <= before_pi
                {
                    core.caches.end_pending();
                    return Err(Fail::Invalid.into());
                }
                core.caches.end_pending();
                if core.caches.recall.held() != before_recall
                    || core.caches.infer_pi.held() != before_pi
                {
                    return Err(Fail::Invalid.into());
                }
                let a_term = make_const_term(core, "A", 0)?;
                let x0_term = make_const_term(core, "x0", 0)?;
                let mut bad = x0_term;
                for _ in 0..25 {
                    bad = core.make(Node::pi(a_term, bad))?;
                }
                let bad_val = core.heap.close(Shape::Pi, bad, &scope)?;
                let before_bad_recall = core.caches.recall.held();
                let before_bad_pi = core.caches.infer_pi.held();
                let err = core.infer_pi(bad_val);
                if err.is_ok()
                    || core.heap.vars_len() != before_vars
                    || core.caches.recall.held() != before_bad_recall
                    || core.caches.infer_pi.held() != before_bad_pi
                {
                    return Err(Fail::Invalid.into());
                }
                let saved_limit = core.limits.max_steps;
                core.limits.max_steps = core.steps.saturating_add(5);
                core.ceiling = core.limits.max_steps;
                let step_err = core.infer_pi(val);
                core.limits.max_steps = saved_limit;
                core.ceiling = saved_limit;
                if step_err.is_ok()
                    || core.heap.vars_len() != before_vars
                    || core.caches.recall.held() != before_bad_recall
                    || core.caches.infer_pi.held() != before_bad_pi
                {
                    return Err(Fail::Invalid.into());
                }
                Ok(())
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    out
}
