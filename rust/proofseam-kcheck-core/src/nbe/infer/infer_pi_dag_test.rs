use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::recall::{Found, Key};
use super::super::state::{Core, Side, Switches};
use super::super::table::{hash1, pair};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Shape, Val};
use crate::level::{Level as Known, LevelId, NameId};
use crate::limits::Limits;

const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 100_000,
    max_nodes: 2_000_000,
};

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        limits,
        switches,
        v320: false,
        resets: false,
    }
}

fn infer_pi_ref(core: &mut Core<'_>, at: Val) -> Res<Val> {
    let mut at = at;
    let mut domains = Vec::new();
    while matches!(core.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
        let domain = core.domain(at)?;
        domains.push(core.sort_of(domain)?);
        let local = core.open_with(&[at], domain)?;
        at = core.codomain(at, local)?;
    }
    let mut level = core.sort_of(at)?;
    for &domain in domains.iter().rev() {
        level = core.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
    }
    core.sort(level)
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

fn format_sort(core: &Core<'_>, val: Val) -> String {
    let mut out = String::new();
    match core.heap.cell(val) {
        Cell::Sort(level) => {
            out.push_str("(Sort ");
            format_level(core, level, &mut out);
            out.push(')');
        }
        other => {
            let _ = write!(out, "{other:?}");
        }
    }
    out
}

fn base_script() -> Made<Script> {
    Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Prop)\n\
         (axiom P () (-> A Type))\n\
         (axiom Q () (-> A Prop))\n\
         (axiom x0 () A)\n\
         (def TWrap () (S (s (s 0))) Type)\n\
         (def PWrap () Type Prop)\n\
         (axiom PolyA (u) (S u))\n",
    )
}

fn lookup_name(core: &Core<'_>, name: &str) -> Res<NameId> {
    core.names.lookup(name).ok_or_else(|| Fail::Invalid.into())
}

fn make_const_term(core: &mut Core<'_>, name: &str, levels: u32) -> Res<TermId> {
    let id = lookup_name(core, name)?;
    core.make(Node::Const { name: id, levels })
}

fn close_pi_chain(core: &mut Core<'_>, term: TermId, scope: &Scope, count: usize) -> Res<Vec<Val>> {
    let mut cur = term;
    let mut vals = Vec::with_capacity(count);
    for _ in 0..count {
        let v = core.heap.close(Shape::Pi, cur, scope)?;
        vals.push(v);
        match core.node(cur) {
            Node::Pi(_, body) => cur = body,
            _ => break,
        }
    }
    Ok(vals)
}

fn build_closed_telescope(core: &mut Core<'_>, len: usize, use_wrap: bool) -> Res<(TermId, Scope)> {
    let dom = make_const_term(core, "A", 0)?;
    let mut cur = if use_wrap {
        make_const_term(core, "TWrap", 0)?
    } else {
        let z = core.levels.zero();
        core.make(Node::Sort(z))?
    };
    for _ in 0..len {
        cur = core.make(Node::Pi(dom, cur))?;
    }
    let scope = core.heap.scope(0)?;
    Ok((cur, scope))
}

fn build_open_telescope(
    core: &mut Core<'_>,
    free_vars: usize,
    tail_len: usize,
) -> Res<(Vec<Val>, Scope)> {
    let a_term = make_const_term(core, "A", 0)?;
    let p_term = make_const_term(core, "P", 0)?;
    let a_val = core.heap.make(Cell::Const {
        name: lookup_name(core, "A")?,
        levels: 0,
    })?;
    let mut scope = core.heap.scope(0)?;
    for i in 0..free_vars.saturating_add(tail_len) {
        let lvl = u32::try_from(i).unwrap_or(0);
        let local = core.heap.local(lvl, a_val)?;
        scope = core.heap.deepen(&scope, local)?;
    }
    let z = core.levels.zero();
    let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
    let mut tail = core.make(Node::Sort(s1))?;
    for h in 0..tail_len {
        let dom = if free_vars == 0 {
            a_term
        } else {
            let depth_above = tail_len.saturating_sub(1).saturating_sub(h);
            let free_idx = h.checked_rem(free_vars).unwrap_or(0);
            let shift = u32::try_from(depth_above.saturating_add(free_idx)).unwrap_or(0);
            let bv = core.make(Node::BVar(shift))?;
            core.make(Node::App(p_term, bv))?
        };
        tail = core.make(Node::Pi(dom, tail))?;
    }
    let mut vals = Vec::with_capacity(tail_len.min(64));
    let mut cur = tail;
    for _ in 0..tail_len.min(64) {
        vals.push(core.heap.close(Shape::Pi, cur, &scope)?);
        match core.node(cur) {
            Node::Pi(_, body) => cur = body,
            _ => break,
        }
    }
    Ok((vals, scope))
}

fn build_poly_telescope(core: &mut Core<'_>, tail_len: usize, params: usize) -> Res<Vec<Val>> {
    let z = core.levels.zero();
    let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
    let s2 = core.levels.succ(s1).ok_or(Fail::Nodes)?;
    let s3 = core.levels.succ(s2).ok_or(Fail::Nodes)?;
    let p_levels = [s1, s2, s3];
    let mut lvl_lists = Vec::with_capacity(params);
    for &lvl in p_levels.iter().take(params) {
        lvl_lists.push(core.heap.terms.level_list(&[lvl])?);
    }
    let mut doms = Vec::with_capacity(params);
    for &list in &lvl_lists {
        doms.push(make_const_term(core, "PolyA", list)?);
    }
    let last_lvl = p_levels.get(params.saturating_sub(1)).copied().unwrap_or(z);
    let mut tail = core.make(Node::Sort(last_lvl))?;
    for i in 0..tail_len {
        let dom = doms
            .get(i.checked_rem(params.max(1)).unwrap_or(0))
            .copied()
            .unwrap_or(tail);
        tail = core.make(Node::Pi(dom, tail))?;
    }
    let scope = core.heap.scope(0)?;
    close_pi_chain(core, tail, &scope, tail_len.min(48))
}

fn build_true_poly_script() -> Made<Script> {
    Script::parse(
        "(axiom PolyU (u) (S u))\n\
         (axiom T0 (u v w) (S w))\n",
    )
}

fn open_and_run(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let mut session =
        Session::open(script, setup_with(switches, limits)).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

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
                cur = match core.make(Node::Pi(cur, cur)) {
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
                    let dom = core.make(Node::App(p_term, bv))?;
                    body = core.make(Node::Lam(dom, body))?;
                }
                let lam_term = core.make(Node::Lam(a_term, body))?;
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
                    bad = core.make(Node::Pi(a_term, bad))?;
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

struct CrossShare {
    steps1: u64,
    recall_added: usize,
    recall_only_infer: usize,
    pi_only_infer: usize,
    check_ty1: String,
    infer_ty1: String,
    infer_ty2: String,
    check_ty2: String,
}

#[test]
fn check_pi_and_infer_pi_cross_share_recall_and_copies() -> Made<()> {
    let script = base_script()?;
    let mut s = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut out: Made<CrossShare> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<CrossShare> {
                let (top, scope) = build_closed_telescope(core, 80, false)?;
                let checked = core.check(top, &scope, false)?;
                let recall_after_check = core.caches.recall.held();
                let val = core.heap.close(Shape::Pi, top, &scope)?;
                core.steps = 0;
                let inferred = core.infer_pi(val)?;
                let steps1 = core.steps;
                let recall_after_infer = core.caches.recall.held();
                let (infer_ty1, check_ty1) =
                    (format_sort(core, inferred), format_sort(core, checked.ty));
                core.reset();
                let (top2, scope2) = build_closed_telescope(core, 80, false)?;
                let val2 = core.heap.close(Shape::Pi, top2, &scope2)?;
                let inferred2 = core.infer_pi(val2)?;
                let recall_only_infer = core.caches.recall.held();
                let pi_only_infer = core.caches.infer_pi.held();
                let checked2 = core.check(top2, &scope2, false)?;
                Ok(CrossShare {
                    steps1,
                    recall_added: recall_after_infer.saturating_sub(recall_after_check),
                    recall_only_infer,
                    pi_only_infer,
                    check_ty1,
                    infer_ty1,
                    infer_ty2: format_sort(core, inferred2),
                    check_ty2: format_sort(core, checked2.ty),
                })
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    let share = out?;
    assert_eq!(share.infer_ty1, share.check_ty1);
    assert_eq!(share.infer_ty2, share.check_ty2);
    assert_eq!(share.recall_added, 0, "infer_pi must never write recall");
    assert_eq!(
        share.recall_only_infer, 0,
        "infer_pi alone must leave recall empty"
    );
    assert!(
        share.pi_only_infer > 0,
        "infer_pi must populate InferPiCache"
    );
    assert!(
        share.steps1 <= 4,
        "expected immediate read-only recall hit from check_pi, got {} steps",
        share.steps1
    );
    Ok(())
}

#[test]
fn astra_p0_infer_pi_never_poisons_check_recall() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n",
    )?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut s = open_and_run(&script, switches, BIG_LIMITS)?;
        let mut out: Made<(bool, bool, usize)> = Err("uninitialized".into());
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                let res = (|| -> Res<(bool, bool, usize)> {
                    let a_term = make_const_term(core, "A", 0)?;
                    let p_term = make_const_term(core, "P", 0)?;
                    let bad_app = core.make(Node::App(p_term, a_term))?;
                    let t_term = core.make(Node::Pi(a_term, bad_app))?;
                    let outer_term = core.make(Node::Pi(a_term, t_term))?;
                    let scope = core.heap.scope(0)?;
                    let outer_val = core.heap.close(Shape::Pi, outer_term, &scope)?;
                    let infer_ok = core.infer_pi(outer_val).is_ok();
                    let recall_held = core.caches.recall.held();
                    let check_ok = core.check(t_term, &scope, false).is_ok();
                    Ok((infer_ok, check_ok, recall_held))
                })();
                out = res.map_err(|e| format!("{e:?}"));
            })
            .map_err(|e| format!("{e:?}"))?;
        let (infer_ok, check_ok, recall_held) = out?;
        assert!(
            infer_ok,
            "expected infer_pi to return Sort for {switches:?}"
        );
        assert_eq!(recall_held, 0, "infer_pi must never write recall");
        assert!(
            !check_ok,
            "check(T) must reject ill-typed (P A) even after infer_pi under {switches:?}"
        );
    }
    let mut fresh = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut fresh_ok = true;
    fresh
        .checker
        .inside(&mut fresh.own.store, |core| {
            core.reset();
            let res = (|| -> Res<bool> {
                let a_term = make_const_term(core, "A", 0)?;
                let p_term = make_const_term(core, "P", 0)?;
                let bad_app = core.make(Node::App(p_term, a_term))?;
                let t_term = core.make(Node::Pi(a_term, bad_app))?;
                let scope = core.heap.scope(0)?;
                Ok(core.check(t_term, &scope, false).is_ok())
            })();
            fresh_ok = res.unwrap_or(true);
        })
        .map_err(|e| format!("{e:?}"))?;
    assert!(!fresh_ok, "fresh checker must reject ill-typed T");
    Ok(())
}

#[test]
fn astra_p1_infer_pi_never_evicts_recall_near() -> Made<()> {
    let script = Script::parse("(axiom K () (-> Type Type Type Type))\n")?;
    let mut s = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut out: Made<(u64, u64, usize, usize, usize)> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<(u64, u64, usize, usize, usize)> {
                let k_term = make_const_term(core, "K", 0)?;
                let z = core.levels.zero();
                let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
                let type0_val = core.heap.make(Cell::Sort(s1))?;
                let type0 = core.make(Node::Sort(s1))?;
                let mut scope = core.heap.scope(0)?;
                for i in 0..324_u32 {
                    let local = core.heap.local(i, type0_val)?;
                    scope = core.heap.deepen(&scope, local)?;
                }
                let bv0 = core.make(Node::BVar(0))?;
                let bv1 = core.make(Node::BVar(1))?;
                let bv2 = core.make(Node::BVar(2))?;
                let app1 = core.make(Node::App(k_term, bv0))?;
                let app2 = core.make(Node::App(app1, bv1))?;
                let app3 = core.make(Node::App(app2, bv2))?;
                let _ = core.check(app3, &scope, false)?;
                core.steps = 0;
                let _ = core.check(app3, &scope, false)?;
                let warm_steps = core.steps;
                let recall_before = core.caches.recall.held();
                let mut tail = type0;
                for height in 0..320_u32 {
                    let arg0 = core.make(Node::BVar(height))?;
                    let arg1 = core.make(Node::BVar(height.saturating_add(1)))?;
                    let arg2 = core.make(Node::BVar(height.saturating_add(2)))?;
                    let d1 = core.make(Node::App(k_term, arg0))?;
                    let d2 = core.make(Node::App(d1, arg1))?;
                    let d3 = core.make(Node::App(d2, arg2))?;
                    tail = core.make(Node::Pi(d3, tail))?;
                }
                let pi_val = core.heap.close(Shape::Pi, tail, &scope)?;
                let _ = core.infer_pi(pi_val)?;
                let recall_after = core.caches.recall.held();
                let pi_held = core.caches.infer_pi.held();
                core.steps = 0;
                let saved = core.limits.max_steps;
                core.limits.max_steps = 120;
                core.ceiling = 120;
                let _ = core.check(app3, &scope, false)?;
                core.limits.max_steps = saved;
                core.ceiling = saved;
                let recheck_steps = core.steps;
                Ok((
                    warm_steps,
                    recheck_steps,
                    recall_before,
                    recall_after,
                    pi_held,
                ))
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    let (warm_steps, recheck_steps, recall_before, recall_after, pi_held) = out?;
    assert!(recall_before > 0, "expected Recall::near entry for app3");
    assert_eq!(
        recall_after, recall_before,
        "infer_pi must never write to or evict Recall::near"
    );
    assert!(pi_held > 0, "expected InferPiCache entries");
    assert!(
        recheck_steps <= 120 && recheck_steps == warm_steps,
        "Recall::near entry evicted: warm={warm_steps} recheck={recheck_steps}"
    );
    Ok(())
}

#[test]
fn multi_closure_chain_hits_side_type_and_preserves_domains() -> Made<()> {
    let script = base_script()?;
    let mut s = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut out: Made<(String, String)> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<(String, String)> {
                let (inner_top, scope) = build_closed_telescope(core, 30, false)?;
                let inner_val = core.heap.close(Shape::Pi, inner_top, &scope)?;
                let inner_ty = core.infer(inner_val)?;
                let a_term = make_const_term(core, "A", 0)?;
                let outer_term = core.make(Node::Pi(a_term, inner_top))?;
                let outer_val = core.heap.close(Shape::Pi, outer_term, &scope)?;
                let _ = core.caches.get(Side::Type, inner_val);
                let before_vars = core.heap.vars_len();
                let outer_ty = core.infer_pi(outer_val)?;
                if core.heap.vars_len() != before_vars {
                    return Err(Fail::Invalid.into());
                }
                Ok((format_sort(core, outer_ty), format_sort(core, inner_ty)))
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    let (outer_ty, inner_ty) = out?;
    assert_eq!(outer_ty, inner_ty);
    Ok(())
}

type ShapeBuild = dyn Fn(&mut Core<'_>) -> Res<Vec<Val>>;

fn find_min_budget(sc: &Script, switches: Switches, kind: u8, build: &ShapeBuild) -> Made<u64> {
    let mut lo = 1_u64;
    let mut hi = 500_000_u64;
    let ok_at = |cap: u64| -> Made<bool> {
        let limits = Limits {
            max_steps: if kind == 0 { cap } else { BIG_LIMITS.max_steps },
            max_nodes: if kind == 1 {
                u32::try_from(cap).unwrap_or(BIG_LIMITS.max_nodes)
            } else {
                BIG_LIMITS.max_nodes
            },
            max_depth: if kind == 2 {
                u32::try_from(cap).unwrap_or(BIG_LIMITS.max_depth)
            } else {
                BIG_LIMITS.max_depth
            },
        };
        let Ok(mut s) = Session::open(sc, setup_with(switches, limits)) else {
            return Ok(false);
        };
        if s.run(sc).is_err() {
            return Ok(false);
        }
        let mut ok = false;
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                let Ok(vals) = build(core) else {
                    ok = false;
                    return;
                };
                let mut all_ok = true;
                for val in vals {
                    if core.infer_pi(val).is_err() {
                        all_ok = false;
                        break;
                    }
                }
                ok = all_ok;
            })
            .map_err(|e| format!("{e:?}"))?;
        Ok(ok)
    };
    assert!(ok_at(hi)?, "upper bound did not pass for kind={kind}");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if ok_at(mid)? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(ok_at(lo)?, "min {lo} must pass");
    if lo > 1 {
        assert!(!ok_at(lo.saturating_sub(1))?, "min-1 must fail");
    }
    Ok(lo)
}

#[test]
fn tight_budget_cliffs_are_monotone_across_shapes() -> Made<()> {
    let script = base_script()?;
    let poly_script = build_true_poly_script()?;
    let shapes: Vec<(&str, &Script, &ShapeBuild)> = vec![
        ("small_closed", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 8, false)?;
            close_pi_chain(core, t, &sc, 8)
        }),
        ("medium_closed", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 64, false)?;
            close_pi_chain(core, t, &sc, 32)
        }),
        ("wrapped_sort", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 24, true)?;
            close_pi_chain(core, t, &sc, 24)
        }),
        ("open_narrow_6", &script, &|core| {
            Ok(build_open_telescope(core, 6, 20)?.0)
        }),
        ("open_edge_14", &script, &|core| {
            Ok(build_open_telescope(core, 14, 20)?.0)
        }),
        ("open_wide_16", &script, &|core| {
            Ok(build_open_telescope(core, 16, 24)?.0)
        }),
        ("open_far_36", &script, &|core| {
            Ok(build_open_telescope(core, 36, 44)?.0)
        }),
        ("poly_3", &script, &|core| build_poly_telescope(core, 20, 3)),
        ("poly_uv_param", &poly_script, &|core| {
            let u = lookup_name(core, "u").unwrap_or(NameId(0));
            let v = lookup_name(core, "v").unwrap_or(NameId(0));
            let w = lookup_name(core, "w").unwrap_or(NameId(0));
            let lu = core.levels.param(u).ok_or(Fail::Nodes)?;
            let lv = core.levels.param(v).ok_or(Fail::Nodes)?;
            let lw = core.levels.param(w).ok_or(Fail::Nodes)?;
            let su = core.levels.succ(lu).ok_or(Fail::Nodes)?;
            let sv = core.levels.succ(lv).ok_or(Fail::Nodes)?;
            let sw = core.levels.succ(lw).ok_or(Fail::Nodes)?;
            let du = core.make(Node::Sort(su))?;
            let dv = core.make(Node::Sort(sv))?;
            let dw = core.make(Node::Sort(sw))?;
            let mut cur = dw;
            for dom in [dv, dv, dv, du] {
                cur = core.make(Node::Pi(dom, cur))?;
            }
            let sc = core.heap.scope(0)?;
            close_pi_chain(core, cur, &sc, 4)
        }),
    ];

    for (label, sc, build) in shapes {
        for kind in 0..3_u8 {
            let min_none = find_min_budget(sc, Switches::NONE, kind, build)?;
            let min_all = find_min_budget(sc, Switches::ALL, kind, build)?;
            assert!(
                min_all <= min_none,
                "budget regression shape={label} kind={kind}: all={min_all} none={min_none}"
            );
        }
    }
    Ok(())
}

#[test]
fn randomized_differential_and_fresh_negative_controls() -> Made<()> {
    let script = base_script()?;
    let mut rng = Random::new(0x5019_d0bc_2e77_0359);
    let mut s_all = open_and_run(&script, Switches::ALL, LIMITS)?;
    let mut s_none = open_and_run(&script, Switches::NONE, LIMITS)?;
    let mut s_no0 = open_and_run(&script, without(0), LIMITS)?;
    let mut s_no7 = open_and_run(&script, without(7), LIMITS)?;

    let mut valid_rounds = 0_usize;
    let mut tampered_rounds = 0_usize;
    for round in 0..64_usize {
        let len = 4_usize.saturating_add(rng.below(32));
        let seed = u64::try_from(rng.below(1_000_000)).unwrap_or(0);
        let bad = if round.checked_rem(8) == Some(7) {
            Some(rng.below(len))
        } else {
            None
        };
        let run_case = |s: &mut Session, use_ref: bool| -> Made<Result<String, Code>> {
            let mut out: Made<Result<String, Code>> = Err("uninitialized".into());
            s.checker
                .inside(&mut s.own.store, |core| {
                    core.reset();
                    let build_res = (|| -> Res<Val> {
                        let mut local_rng = Random::new(seed);
                        let a = make_const_term(core, "A", 0)?;
                        let b = make_const_term(core, "B", 0)?;
                        let x0 = make_const_term(core, "x0", 0)?;
                        let z = core.levels.zero();
                        let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
                        let t0 = core.make(Node::Sort(z))?;
                        let t1 = core.make(Node::Sort(s1))?;
                        let mut pool = vec![t0, t1, a, b];
                        for idx in 0..len {
                            let dom = if bad == Some(idx) {
                                x0
                            } else {
                                let pick = local_rng.below(pool.len());
                                pool.get(pick).copied().unwrap_or(a)
                            };
                            let body = pool.last().copied().unwrap_or(t0);
                            pool.push(core.make(Node::Pi(dom, body))?);
                        }
                        let scope = core.heap.scope(0)?;
                        let top = pool.last().copied().ok_or(Fail::Invalid)?;
                        core.heap.close(Shape::Pi, top, &scope)
                    })();
                    let val = match build_res {
                        Ok(val) => val,
                        Err(err) => {
                            out = Err(format!("build failed round={round}: {err:?}"));
                            return;
                        }
                    };
                    let before_vars = core.heap.vars_len();
                    let res = if use_ref {
                        infer_pi_ref(core, val)
                    } else {
                        core.infer_pi(val)
                    };
                    assert_eq!(core.heap.vars_len(), before_vars);
                    out = Ok(res.map(|v| format_sort(core, v)));
                })
                .map_err(|e| format!("{e:?}"))?;
            out
        };
        let expected = run_case(&mut s_none, true)?;
        let got_all = run_case(&mut s_all, false)?;
        let got_no0 = run_case(&mut s_no0, false)?;
        let got_no7 = run_case(&mut s_no7, false)?;
        assert_eq!(got_all.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no0.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no7.is_ok(), expected.is_ok(), "round={round}");
        if let Ok(ref exp) = expected {
            valid_rounds = valid_rounds.saturating_add(1);
            assert_eq!(got_all.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no0.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no7.as_ref().ok(), Some(exp), "round={round}");
        } else {
            tampered_rounds = tampered_rounds.saturating_add(1);
        }
        if bad.is_some() {
            assert!(expected.is_err(), "tampered round={round} must fail");
            let mut fresh = open_and_run(&script, Switches::ALL, LIMITS)?;
            let got_fresh = run_case(&mut fresh, false)?;
            assert!(
                got_fresh.is_err(),
                "fresh checker must reject tampered round={round}"
            );
        }
    }
    assert_eq!(valid_rounds, 56);
    assert_eq!(tampered_rounds, 8);
    Ok(())
}

fn captured_scope(core: &mut Core<'_>, depth: u32, root: u32, bad: Option<u32>) -> Res<Scope> {
    let prop = core.sort(core.levels.zero())?;
    let proof = core.heap.local(0, prop)?;
    let mut scope = core.heap.scope(root)?;
    for i in (0..depth).rev() {
        let value = if bad == Some(i) {
            core.heap.local(1, proof)?
        } else {
            prop
        };
        scope = core.heap.deepen(&scope, value)?;
    }
    Ok(scope)
}

fn captured_tail(core: &mut Core<'_>, depth: u32, n: u32) -> Res<TermId> {
    let mut tail = core.make(Node::BVar(n.saturating_add(depth.saturating_sub(1))))?;
    for i in (0..n).rev() {
        let dom = core.make(Node::BVar(i.saturating_add(i.min(depth.saturating_sub(1)))))?;
        tail = core.make(Node::Pi(dom, tail))?;
    }
    Ok(tail)
}

fn captured_run(core: &mut Core<'_>, depth: u32, n: u32) -> Res<(Val, u64)> {
    let scope = captured_scope(core, depth, 0, None)?;
    let term = captured_tail(core, depth, n)?;
    let pi = core.heap.close(Shape::Pi, term, &scope)?;
    let vars = core.heap.vars_len();
    let sort = core.infer_pi(pi)?;
    let cold = core.steps;
    for _ in 1..n {
        assert_eq!(core.infer_pi(pi)?, sort);
        assert_eq!(core.heap.vars_len(), vars);
    }
    Ok((sort, cold))
}

fn fresh_cliffs(switches: Switches, run: impl Fn(&mut Core<'_>) -> Res<()>) -> [u64; 3] {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    [0, 1, 2].map(|kind| {
        let accepts = |cap: u32| {
            let mut limits = BIG_LIMITS;
            match kind {
                0 => limits.max_steps = u64::from(cap),
                1 => limits.max_nodes = cap,
                _ => limits.max_depth = cap,
            }
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            run(&mut core).is_ok()
        };
        let (mut lo, mut hi) = (0_u32, 65_536_u32);
        while lo < hi {
            let mid = u32::midpoint(lo, hi);
            if accepts(mid) {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(accepts(lo));
        assert!(lo > 0 && !accepts(lo.saturating_sub(1)));
        u64::from(lo)
    })
}

#[test]
fn captured_cliff_model() {
    for (depth, nodes) in [
        (16, 129),
        (36, 129),
        (63, 129),
        (64, 129),
        (128, 130),
        (512, 513),
        (2048, 2049),
    ] {
        let main = [4033, nodes, 1];
        let run = |core: &mut Core<'_>| captured_run(core, depth, 64).map(|_| ());
        let all = fresh_cliffs(Switches::ALL, run);
        let none = fresh_cliffs(Switches::NONE, run);
        for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
            assert!(
                got <= limit && got <= uncached,
                "depth={depth} all={all:?} main={main:?} none={none:?}"
            );
        }
    }
}

#[test]
fn shared_captured_tails_match_uncached_sorts_and_scale_linearly() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for depth in [16, 36, 63, 64, 128, 512, 2048] {
        for n in [64, 128] {
            let mut expected = None;
            for switches in [Switches::NONE, without(0), Switches::ALL] {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
                let (sort, cold) = captured_run(&mut core, depth, n)?;
                let result = format_sort(&core, sort);
                assert_eq!(expected.get_or_insert_with(|| result.clone()), &result);
                assert_eq!(core.caches.recall.held(), 0);
                let len = u64::from(n);
                assert!(cold >= len.saturating_sub(1));
                if switches == Switches::ALL {
                    assert!(core.caches.infer_pi.held() > 0);
                    assert_eq!(core.steps, cold, "depth={depth} n={n}");
                    assert!(cold <= len.saturating_mul(4));
                } else {
                    assert_eq!(core.caches.infer_pi.size(), 0);
                    assert_eq!(core.steps, cold.saturating_mul(len));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn captured_cache_respects_pending_clear_and_both_near_tables() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let sort = core.sort(one)?;
    let scope = captured_scope(&mut core, 2048, 0, None)?;
    let near = captured_tail(&mut core, 3, 3)?;
    let mut key = Key::EMPTY;
    core.heap.key(near, &scope, &mut key)?;
    assert_eq!(key.used, 5);
    core.caches.infer_pi.store(&key, one, false);
    core.caches.recall.store(
        &key,
        Found {
            value: Val::NONE,
            ty: sort,
        },
        false,
    );
    let committed = captured_tail(&mut core, 64, 1)?;
    let pi = core.heap.close(Shape::Pi, committed, &scope)?;
    let before = core.heap.size();
    assert_eq!(core.infer_pi(pi)?, sort);
    assert_eq!(core.heap.size(), before);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.begin_pending();
    let pending = captured_tail(&mut core, 65, 1)?;
    let mut last = core.heap.close(Shape::Pi, pending, &scope)?;
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 3);
    core.caches.end_pending();
    assert_eq!(core.caches.infer_pi.held(), 2);
    assert_eq!(core.infer_pi(pi)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.infer_pi.clear();
    core.caches.infer_pi.store(&key, one, false);
    core.caches.begin_pending();
    for depth in 65..=2048 {
        let term = captured_tail(&mut core, depth, 1)?;
        last = core.heap.close(Shape::Pi, term, &scope)?;
        let size = core.heap.size();
        assert_eq!(core.infer_pi(last)?, sort);
        assert_eq!(core.heap.size(), size);
        assert_eq!(core.caches.infer_pi.find(&key), Some(one));
        assert_eq!(core.caches.recall.find(&key).ty, sort);
    }
    let occupied = core.caches.infer_pi.held();
    assert!((3..=513).contains(&occupied));
    core.caches.end_pending();
    assert_eq!(core.caches.infer_pi.held(), 1);
    assert_eq!(core.caches.infer_pi.find(&key), Some(one));
    assert_eq!(core.caches.recall.held(), 1);
    assert_eq!(core.caches.recall.find(&key).ty, sort);
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.infer_pi.clear();
    assert_eq!(core.caches.infer_pi.held(), 0);
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 1);
    Ok(())
}

#[test]
fn captured_domain_and_body_mismatches_fail_warm_and_fresh() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for idx in [15_u32, 30, 31, 35, 62, 63, 64, 127, 511, 2047] {
        for body in [false, true] {
            for warm in [false, true] {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
                let depth = idx.saturating_add(1);
                let mut term = if body {
                    core.make(Node::BVar(idx.saturating_add(15)))?
                } else {
                    core.make(Node::Sort(core.levels.zero()))?
                };
                if !body {
                    let bad = core.make(Node::BVar(idx.saturating_add(15)))?;
                    term = core.make(Node::Pi(bad, term))?;
                }
                for i in (0_u32..15).rev() {
                    let dom = core.make(Node::BVar(i.saturating_mul(2)))?;
                    term = core.make(Node::Pi(dom, term))?;
                }
                if warm {
                    let scope = captured_scope(&mut core, depth, 0, None)?;
                    let pi = core.heap.close(Shape::Pi, term, &scope)?;
                    core.infer_pi(pi)?;
                    assert!(core.caches.infer_pi.held() > 0);
                }
                let scope = captured_scope(&mut core, depth, 0, Some(idx))?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let held = core.caches.infer_pi.held();
                assert!(
                    core.infer_pi(pi).is_err(),
                    "idx={idx} body={body} warm={warm}"
                );
                assert_eq!(core.caches.infer_pi.held(), held);
                assert!(core.check(term, &scope, false).is_err());
            }
        }
    }
    Ok(())
}

#[test]
fn captured_roots_distinguish_sorts_and_reject_the_wrong_goal() -> Made<()> {
    let mut tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let mut library = Library::new(Vec::new());
    let u = tables.intern_name("u").ok_or("name")?;
    let param = tables.push_level(Known::Param(u)).ok_or("param")?;
    let zero = tables.push_level(Known::Zero).ok_or("zero")?;
    let one = tables.push_level(Known::Succ(zero)).ok_or("one")?;
    let first = tables.intern_levels(&[zero]).ok_or("first")?;
    let second = tables.intern_levels(&[one]).ok_or("second")?;
    let params = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
    for warm in [false, true] {
        let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
        let run = (|| -> Res<()> {
            let r1 = core.root(params, first.0)?;
            let r2 = core.root(params, second.0)?;
            assert_ne!(r1, r2);
            let dom = core.make(Node::BVar(64))?;
            let body = core.make(Node::Sort(param))?;
            let term = core.make(Node::Pi(dom, body))?;
            let goal = core.sort(one)?;
            if warm {
                let scope = captured_scope(&mut core, 65, r1, None)?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                assert_eq!(core.infer_pi(pi)?, goal);
            }
            let scope = captured_scope(&mut core, 65, r2, None)?;
            let pi = core.heap.close(Shape::Pi, term, &scope)?;
            let got = core.infer_pi(pi)?;
            assert!(!core.conv(got, goal)?);
            assert!(core.check_goal(term, &scope, goal, false).is_err());
            if warm {
                let captured = core.heap.peek(&scope, 64);
                core.reset();
                assert_eq!(core.caches.infer_pi.held(), 0);
                let root = core.root(params, second.0)?;
                assert_eq!(root, r1);
                let dom = core.make(Node::BVar(64))?;
                let body = core.make(Node::Sort(param))?;
                assert_eq!(core.make(Node::Pi(dom, body))?, term);
                assert_eq!(core.sort(one)?, goal);
                let reused = captured_scope(&mut core, 65, root, None)?;
                assert_eq!(core.heap.peek(&reused, 64), captured);
                let pi = core.heap.close(Shape::Pi, term, &reused)?;
                let result = core.infer_pi(pi)?;
                assert!(!core.conv(result, goal)?);
                assert_eq!(core.caches.infer_pi.held(), 1);
            }
            Ok(())
        })();
        run.map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn mixed_run(core: &mut Core<'_>) -> Res<()> {
    let zero = core.levels.zero();
    let s = core.make(Node::Sort(zero))?;
    let mut t = s;
    let mut tails = Vec::new();
    for _ in 1..=4 {
        t = core.make(Node::Pi(s, t))?;
        tails.push(t);
    }
    let far = core.make(Node::BVar(31))?;
    let a = core.make(Node::Pi(far, t))?;
    assert_eq!(a.scratch_index(), Some(6));
    let scope = captured_scope(core, 32, 0, None)?;
    let mut next = 7;
    let mut level = zero;
    let mut colliders = [s; 4];
    for (slot, idx) in [(2, 60_u32), (3, 66), (0, 275), (1, 302)] {
        for i in next..idx.saturating_sub(1) {
            core.make(Node::BVar(i.saturating_add(100)))?;
        }
        level = core.levels.succ(level).ok_or(Fail::Nodes)?;
        let body = core.make(Node::Sort(level))?;
        let c = core.make(Node::Pi(s, body))?;
        assert_eq!(c.scratch_index(), usize::try_from(idx).ok());
        let mut key = Key::EMPTY;
        core.heap.key(c, &scope, &mut key)?;
        let home = key.hash & 255;
        core.heap
            .key(*tails.get(slot).ok_or(Fail::Invalid)?, &scope, &mut key)?;
        assert_eq!(key.hash & 255, home);
        *colliders.get_mut(slot).ok_or(Fail::Invalid)? = c;
        next = idx.saturating_add(1);
    }
    let [c1, c2, c3, c4] = colliders;
    for term in [a, c4, a, c3, c2, c1, t] {
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let sort = core.infer_pi(pi)?;
        if term == a || term == t {
            assert_eq!(format_sort(core, sort), "(Sort (s 0))");
        }
    }
    Ok(())
}

#[test]
fn mixed_inline_far_cliff_model() {
    let all = fresh_cliffs(Switches::ALL, mixed_run);
    let none = fresh_cliffs(Switches::NONE, mixed_run);
    let main = [16, 303, 1];
    for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
        assert!(
            got <= limit && got <= uncached,
            "all={all:?} main={main:?} none={none:?}"
        );
    }
}

#[test]
fn nested_inline_probes_exclude_far_parents() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for warm in [false, true] {
        for domain in [false, true] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
            let scope = captured_scope(&mut core, 32, 0, None)?;
            let s = core.make(Node::Sort(core.levels.zero()))?;
            let inline = core.make(Node::Pi(s, s))?;
            let pi = core.heap.close(Shape::Pi, inline, &scope)?;
            if warm {
                core.infer_pi(pi)?;
            }
            let node = if domain {
                Node::Pi(inline, core.make(Node::BVar(32))?)
            } else {
                Node::Pi(core.make(Node::BVar(31))?, inline)
            };
            let parent = core.make(node)?;
            let at = core.heap.close(Shape::Pi, parent, &scope)?;
            let sort = core.infer_pi(at)?;
            assert_eq!(format_sort(&core, sort), "(Sort (s 0))");
            assert_eq!(core.caches.infer_pi.held(), 1);
            let mut key = Key::EMPTY;
            core.heap.key(inline, &scope, &mut key)?;
            assert_eq!(core.caches.infer_pi.find(&key), core.heap.cell_sort(sort));
        }
    }
    Ok(())
}

#[test]
fn colliding_far_window_preserves_committed_sorts_across_rollback() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, without(7), true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let low = core.sort(one)?;
    let high = core.sort(two)?;
    let dom = core.make(Node::BVar(31))?;
    let body = core.make(Node::Sort(zero))?;
    let term = core.make(Node::Pi(dom, body))?;
    for id in 3..=76_543 {
        let (level, ty) = if id == 76_543 {
            (11_816, high)
        } else {
            (id, low)
        };
        assert_eq!(core.heap.local(level, ty)?, Val(id));
    }
    let mut cases = Vec::new();
    for id in [11_816, 76_543, 213, 821, 1221, 1409, 1515, 2512, 2814, 3057] {
        let hash = hash1(super::infer_pi_memo::mix(pair(term.0, 0), id));
        assert_eq!(hash & 511, 324);
        if matches!(id, 11_816 | 76_543) {
            assert_eq!(hash, 3_204_678_980);
        }
        let mut scope = core.heap.scope(0)?;
        scope = core.heap.deepen(&scope, Val(id))?;
        for _ in 0..31 {
            scope = core.heap.deepen(&scope, Val::NONE)?;
        }
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        cases.push((pi, if id == 76_543 { high } else { low }));
    }
    for count in [7, 8] {
        core.caches.infer_pi.clear();
        let (committed, pending) = cases.split_at(count);
        for &(pi, sort) in committed {
            assert_eq!(core.infer_pi(pi)?, sort);
        }
        assert_eq!(core.caches.infer_pi.held(), count);
        core.caches.begin_pending();
        for &(pi, sort) in pending {
            let before = core.steps;
            assert_eq!(core.infer_pi(pi)?, sort);
            assert!(core.steps > before);
            let cold = core.steps;
            assert_eq!(core.infer_pi(pi)?, sort);
            assert_eq!(core.steps == cold, count == 7);
        }
        core.caches.end_pending();
        assert_eq!(core.caches.infer_pi.held(), count);
        let before = core.steps;
        for &(pi, sort) in committed {
            assert_eq!(core.infer_pi(pi)?, sort);
            assert_eq!(core.steps, before);
        }
    }
    Ok(())
}

fn sparse_scope(core: &mut Core<'_>, depth: u32, indices: &[u32]) -> Res<Scope> {
    let prop = core.sort(core.levels.zero())?;
    let mut scope = core.heap.scope(0)?;
    for i in (0..depth).rev() {
        let value = if indices.contains(&i) {
            prop
        } else {
            Val::NONE
        };
        scope = core.heap.deepen(&scope, value)?;
    }
    Ok(scope)
}

#[test]
fn sparse_far_range_model() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for range in [4096_u32, 4097] {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            let dom = core.make(Node::BVar(31))?;
            let body = core.make(Node::BVar(range))?;
            let term = core.make(Node::Pi(dom, body))?;
            let last = range.saturating_sub(1);
            for (a, b) in [
                (31, last),
                (32, last),
                (31, last.saturating_sub(1)),
                (31, last),
            ] {
                let scope = sparse_scope(&mut core, range, &[a, b])?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let result = core.infer_pi(pi);
                if a == 31 && b == last {
                    assert_eq!(format_sort(&core, result?), "(Sort (s 0))");
                } else {
                    assert_eq!(result, Err(Fail::Loose.into()));
                }
                let cached = switches == Switches::ALL && range == 4096;
                assert_eq!(core.caches.infer_pi.held(), usize::from(cached));
            }
        }
    }
    Ok(())
}

#[test]
fn far_scratch_boundary_model() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for extra in 8_u32..=10 {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            let s = core.make(Node::Sort(core.levels.zero()))?;
            let mut term = core.make(Node::BVar(4069))?;
            let outer = 4004_u32.saturating_add(extra);
            let first = core.make(Node::BVar(outer))?;
            let mut words = 0_u32;
            for i in (0..65).rev() {
                term = core.make(Node::Pi(if i == 0 { first } else { s }, term))?;
                let info = core.heap.terms.get(term);
                let range = core.heap.terms.range(term, info);
                assert!((32..=4096).contains(&range));
                words = words
                    .saturating_add(range.saturating_sub(31))
                    .saturating_add((info.mask & 0x7fff_ffff).count_ones())
                    .saturating_add(3);
            }
            assert_eq!(words, 262_135_u32.saturating_add(extra));
            let mut held = 0;
            for last in [4003, 4004, 4003] {
                let scope = sparse_scope(&mut core, 4020, &[outer, last])?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let vars = core.heap.vars_len();
                let result = core.infer_pi(pi);
                assert_eq!(core.heap.vars_len(), vars);
                if last == 4004 {
                    assert_eq!(format_sort(&core, result?), "(Sort (s 0))");
                    if switches == Switches::ALL {
                        held = if words > 262_144 { 64 } else { 65 };
                    }
                } else {
                    assert_eq!(result, Err(Fail::Loose.into()));
                }
                assert_eq!(core.caches.infer_pi.held(), held);
            }
        }
    }
    Ok(())
}

#[test]
fn far_publication_requires_last_fold_and_result_sort() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for (fuel, full) in [(1, false), (2, true), (2, false)] {
        let limits = Limits {
            max_nodes: 64,
            ..BIG_LIMITS
        };
        let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
        let zero = core.levels.zero();
        let u = core.levels.param(NameId(1)).ok_or(Fail::Nodes)?;
        let v = core.levels.param(NameId(2)).ok_or(Fail::Nodes)?;
        let result = core.levels.mk_imax(u, v).ok_or(Fail::Nodes)?;
        assert_eq!(core.levels.mk_imax(zero, result), Some(result));
        let mut scope = core.heap.scope(0)?;
        for level in [v, u, zero] {
            let sort = core.sort(level)?;
            let local = core.heap.local(0, sort)?;
            scope = core.heap.deepen(&scope, local)?;
        }
        for _ in 0..31 {
            scope = core.heap.deepen(&scope, Val::NONE)?;
        }
        let first = core.make(Node::BVar(31))?;
        let second = core.make(Node::BVar(33))?;
        let tail = core.make(Node::BVar(35))?;
        let inner = core.make(Node::Pi(second, tail))?;
        let term = core.make(Node::Pi(first, inner))?;
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let mut level = 1_u32;
        while core.heap.local(level, Val::NONE)?.0 < if full { 63 } else { 62 } {
            level = level.saturating_add(1);
        }
        let vars = core.heap.vars_len();
        core.levels.refuel(fuel);
        let inferred = core.infer_pi(pi);
        assert_eq!(core.heap.vars_len(), vars);
        assert_eq!(core.levels.exhausted(), fuel == 1);
        if fuel == 1 || full {
            assert_eq!(inferred, Err(Fail::Nodes.into()));
            assert_eq!(core.caches.infer_pi.size(), 0);
            assert_eq!(core.caches.infer_pi.held(), 0);
            assert_eq!(core.sort(result).is_err(), full);
        } else {
            assert_eq!(core.heap.cell_sort(inferred?), Some(result));
            assert_eq!(core.caches.infer_pi.held(), 2);
        }
    }
    Ok(())
}

fn warmed_domain(max_depth: u32, application: bool) -> Res<Val> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let limits = Limits {
        max_depth,
        ..BIG_LIMITS
    };
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let sort_term = core.make(Node::Sort(core.levels.zero()))?;
    let bound = core.make(Node::BVar(0))?;
    let empty = core.heap.scope(0)?;
    let prop = core.eval(sort_term, &empty)?;
    let sort = core.infer(prop)?;
    let (x, base) = if application {
        let ty = core.make(Node::Pi(sort_term, sort_term))?;
        let arrow = core.eval(ty, &empty)?;
        let function_local = core.heap.local(0, arrow)?;
        let function = core.local_term(function_local)?;
        (
            core.make(Node::App(function, bound))?,
            core.heap.level(function_local),
        )
    } else {
        (core.make(Node::Pi(bound, sort_term))?, 0)
    };
    let far = core.make(Node::BVar(130))?;
    let inner = core.make(Node::Pi(x, far))?;
    let outer = core.make(Node::Pi(sort_term, inner))?;
    let nested = core.make(Node::Pi(if application { bound } else { x }, sort_term))?;
    let final_term = core.make(Node::Pi(nested, sort_term))?;
    let l0 = core.heap.local(base, prop)?;
    let l1 = core.heap.local(base.saturating_add(1), prop)?;
    let first = core.heap.deepen(&empty, l0)?;
    let x0 = core.eval(x, &first)?;
    let x_type = core.infer(x0)?;
    assert_eq!(x_type, if application { prop } else { sort });
    let mut prefix = empty;
    for _ in 0..128 {
        prefix = core.heap.deepen(&prefix, prop)?;
    }
    for (last, level) in [(prop, base), (l0, base.saturating_add(1))] {
        let scope = core.heap.deepen(&prefix, last)?;
        let pi = core.eval(outer, &scope)?;
        assert_eq!(core.heap.level(pi), level);
        assert_eq!(core.infer(pi)?, sort);
        if !application && last == prop {
            assert_eq!(core.caches.infer_pi.held(), 1);
        }
    }
    let second = core.heap.deepen(&empty, l1)?;
    let x1 = core.eval(x, &second)?;
    let warmed = core.caches.get(Side::Type, x1);
    let final_scope = if application {
        core.heap.deepen(&empty, x1)?
    } else {
        second
    };
    let goal = core.eval(final_term, &final_scope)?;
    let result = core.infer(goal)?;
    assert_eq!(warmed, x_type);
    Ok(result)
}

#[test]
fn warmed_pi_domain_preserves_depth_cliff_across_closure_levels() {
    assert_eq!(warmed_domain(2, false), Ok(Val(2)));
    assert_eq!(warmed_domain(1, false), Err(Code::DEPTH));
}

#[test]
fn warmed_app_domain_preserves_depth_cliff_across_closure_levels() {
    assert_eq!(warmed_domain(2, true), Ok(Val(2)));
    assert_eq!(warmed_domain(1, true), Err(Code::DEPTH));
}

fn one_binder_far_pi(core: &mut Core<'_>, range: u32) -> Res<TermId> {
    let dom = core.make(Node::BVar(range.saturating_sub(1)))?;
    let body = core.make(Node::BVar(range))?;
    let pi = core.make(Node::Pi(dom, body))?;
    let _ = core.make(Node::Pi(pi, pi))?;
    Ok(pi)
}

fn one_binder_far_run(core: &mut Core<'_>, range: u32, repeats: u32, vary_dead: bool) -> Res<Val> {
    let pi_term = one_binder_far_pi(core, range)?;
    let last = range.saturating_sub(1);
    let prop = core.sort(core.levels.zero())?;
    let base = sparse_scope(core, range, &[last])?;
    let mut first_sort = None;
    let mut tail = core.heap.scope(0)?;
    for i in (1..range).rev() {
        let value = if i == last { prop } else { Val::NONE };
        tail = core.heap.deepen(&tail, value)?;
    }
    for i in 0..repeats {
        let pi = if vary_dead {
            let tag = core.heap.make(Cell::Const {
                name: NameId(i.saturating_add(1)),
                levels: 0,
            })?;
            let dead = core.heap.local(0, tag)?;
            let scope = core.heap.deepen(&tail, dead)?;
            core.heap.close(Shape::Pi, pi_term, &scope)?
        } else {
            core.heap.close(Shape::Pi, pi_term, &base)?
        };
        let vars = core.heap.vars_len();
        let got = core.infer_pi(pi)?;
        assert_eq!(core.heap.vars_len(), vars);
        match first_sort {
            None => first_sort = Some(got),
            Some(expected) => assert_eq!(got, expected),
        }
    }
    first_sort.ok_or_else(|| Fail::Invalid.into())
}

#[test]
fn shared_one_binder_far_4096_matches_uncached_and_cliffs_monotone() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for range in [4096_u32, 4097] {
        for vary_dead in [false, true] {
            let mut expected = None;
            let mut steps = [0_u64; 2];
            for (idx, switches) in [Switches::ALL, Switches::NONE].into_iter().enumerate() {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
                let sort = one_binder_far_run(&mut core, range, 800, vary_dead)?;
                let rendered = format_sort(&core, sort);
                assert_eq!(expected.get_or_insert_with(|| rendered.clone()), &rendered);
                assert_eq!(rendered, "(Sort (s 0))");
                assert_eq!(core.caches.recall.held(), 0);
                let held = usize::from(switches == Switches::ALL && range == 4096);
                assert_eq!(core.caches.infer_pi.held(), held);
                if let Some(slot) = steps.get_mut(idx) {
                    *slot = core.steps;
                }
            }
            let [all_steps, none_steps] = steps;
            if range == 4096 {
                assert!(
                    all_steps < none_steps,
                    "range={range} vary_dead={vary_dead}"
                );
            } else {
                assert!(
                    all_steps <= none_steps,
                    "range={range} vary_dead={vary_dead}"
                );
            }
            if !vary_dead {
                let all = fresh_cliffs(Switches::ALL, |core| {
                    one_binder_far_run(core, range, 16, false).map(|_| ())
                });
                let none = fresh_cliffs(Switches::NONE, |core| {
                    one_binder_far_run(core, range, 16, false).map(|_| ())
                });
                for (got, uncached) in all.into_iter().zip(none) {
                    assert!(got <= uncached, "range={range} all={all:?} none={none:?}");
                }
            }
        }
    }
    for warm in [false, true] {
        let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
        let pi_term = one_binder_far_pi(&mut core, 4096)?;
        if warm {
            let valid = sparse_scope(&mut core, 4096, &[4095])?;
            let pi = core.heap.close(Shape::Pi, pi_term, &valid)?;
            let sort = core.infer_pi(pi)?;
            assert_eq!(format_sort(&core, sort), "(Sort (s 0))");
            assert_eq!(core.caches.infer_pi.held(), 1);
        }
        let held = core.caches.infer_pi.held();
        let bad = sparse_scope(&mut core, 4096, &[])?;
        let bad_pi = core.heap.close(Shape::Pi, pi_term, &bad)?;
        assert_eq!(core.infer_pi(bad_pi), Err(Fail::Loose.into()));
        assert_eq!(core.caches.infer_pi.held(), held);
        assert_eq!(
            core.check(pi_term, &bad, false).err(),
            Some(Fail::Loose.into())
        );
    }
    Ok(())
}

#[test]
fn far_val_hint_isolates_pending_rollback_and_reset() -> Made<()> {
    let mut tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let mut library = Library::new(Vec::new());
    let u = tables.intern_name("u").ok_or("name")?;
    let param = tables.push_level(Known::Param(u)).ok_or("param")?;
    let zero = tables.push_level(Known::Zero).ok_or("zero")?;
    let one = tables.push_level(Known::Succ(zero)).ok_or("one")?;
    let first = tables.intern_levels(&[zero]).ok_or("first")?;
    let second = tables.intern_levels(&[one]).ok_or("second")?;
    let params = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let run = (|| -> Res<()> {
        let r1 = core.root(params, first.0)?;
        let r2 = core.root(params, second.0)?;
        let dom = core.make(Node::BVar(4095))?;
        let body = core.make(Node::Sort(param))?;
        let term = core.make(Node::Pi(dom, body))?;
        let _ = core.make(Node::Pi(term, term))?;
        let prop = core.sort(zero)?;
        let goal = core.sort(one)?;
        let mut tail = core.heap.scope(r1)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            tail = core.heap.deepen(&tail, value)?;
        }
        let d0 = core.heap.local(0, prop)?;
        let committed_scope = core.heap.deepen(&tail, d0)?;
        let committed = core.heap.close(Shape::Pi, term, &committed_scope)?;
        let cold_sort = core.infer_pi(committed)?;
        assert_eq!(cold_sort, goal);
        assert_eq!(core.caches.infer_pi.held(), 1);
        let before = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before);
        let committed_bucket = hash1(u64::from(committed.0)) & 1023;
        core.caches.begin_pending();
        let mut r2_tail = core.heap.scope(r2)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            r2_tail = core.heap.deepen(&r2_tail, value)?;
        }
        let mut colliding = None;
        let mut lvl = 1_u32;
        while colliding.is_none() && lvl < 20_000 {
            let dead = core.heap.local(lvl, prop)?;
            let scope = core.heap.deepen(&r2_tail, dead)?;
            let candidate = core.heap.close(Shape::Pi, term, &scope)?;
            if candidate != committed && (hash1(u64::from(candidate.0)) & 1023) == committed_bucket
            {
                colliding = Some(candidate);
            }
            lvl = lvl.saturating_add(1);
        }
        let pending_pi = colliding.ok_or(Fail::Invalid)?;
        let pending_before = core.steps;
        let pending_sort = core.infer_pi(pending_pi)?;
        assert!(!core.conv(pending_sort, goal)?);
        assert!(core.steps > pending_before);
        assert_eq!(core.caches.infer_pi.held(), 2);
        let before_c = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before_c);
        core.caches.end_pending();
        assert_eq!(core.caches.infer_pi.held(), 1);
        let before_after_rb = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before_after_rb);
        let before_retry = core.steps;
        assert_eq!(core.infer_pi(pending_pi)?, pending_sort);
        assert!(core.steps > before_retry);
        assert_eq!(core.caches.infer_pi.held(), 2);
        core.reset();
        assert_eq!(core.caches.infer_pi.held(), 0);
        let reused_root = core.root(params, second.0)?;
        assert_eq!(reused_root, r1);
        let dom = core.make(Node::BVar(4095))?;
        let body = core.make(Node::Sort(param))?;
        assert_eq!(core.make(Node::Pi(dom, body))?, term);
        let _ = core.make(Node::Pi(term, term))?;
        let prop = core.sort(zero)?;
        assert_eq!(core.sort(one)?, goal);
        let mut reused_tail = core.heap.scope(reused_root)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            reused_tail = core.heap.deepen(&reused_tail, value)?;
        }
        let d0 = core.heap.local(0, prop)?;
        let reused_scope = core.heap.deepen(&reused_tail, d0)?;
        let reused_pi = core.heap.close(Shape::Pi, term, &reused_scope)?;
        assert_eq!(reused_pi, committed);
        let reused_sort = core.infer_pi(reused_pi)?;
        assert!(!core.conv(reused_sort, goal)?);
        assert!(core.check_goal(term, &reused_scope, goal, false).is_err());
        Ok(())
    })();
    run.map_err(|e| format!("{e:?}"))
}

fn higher_order_run(core: &mut Core<'_>, range: u32, mixed: bool) -> Res<()> {
    let zero = core.levels.zero();
    let prop = core.sort(zero)?;
    let s = core.make(Node::Sort(zero))?;
    let far = core.make(Node::BVar(range.saturating_sub(1)))?;
    let body = core.make(Node::BVar(range))?;
    let domain = if mixed {
        let inner = core.make(Node::Pi(s, s))?;
        let _ = core.make(Node::Pi(inner, inner))?;
        inner
    } else {
        far
    };
    let mut term = core.make(Node::Pi(domain, body))?;
    for _ in 0..6 {
        term = core.make(Node::Pi(term, term))?;
    }
    let _ = core.make(Node::Pi(term, term))?;
    let mut tail = core.heap.scope(0)?;
    for _ in 1..range {
        tail = core.heap.deepen(&tail, prop)?;
    }
    for i in 1..=12 {
        let tag = core.heap.make(Cell::Const {
            name: NameId(i),
            levels: 0,
        })?;
        let dead = core.heap.local(0, tag)?;
        let scope = core.heap.deepen(&tail, dead)?;
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let vars = core.heap.vars_len();
        let before = core.steps;
        let sort = core.infer_pi(pi)?;
        assert_eq!(format_sort(core, sort), "(Sort (s 0))");
        assert_eq!(core.heap.vars_len(), vars);
        assert_eq!(core.caches.recall.held(), 0);
        let enabled = core.caches.enabled(0);
        let size = match (enabled, mixed, range) {
            (false, _, _) => 0,
            (true, true, _) => 256,
            (true, false, 135) => 2404,
            _ => 37187,
        };
        assert!(core.caches.infer_pi.size() <= size);
        if enabled && !mixed && range == 4096 && i > 1 {
            assert_eq!(before, core.steps);
        }
    }
    Ok(())
}

#[test]
fn higher_order_far_cliffs_match_uncached_sorts_and_fit_main() {
    for (range, mixed, main) in [
        (135, false, [1237, 529, 7]),
        (135, true, [1240, 529, 8]),
        (4096, false, [1237, 4168, 7]),
        (4096, true, [1240, 4168, 8]),
    ] {
        let run = |core: &mut Core<'_>| higher_order_run(core, range, mixed);
        let all = fresh_cliffs(Switches::ALL, run);
        let none = fresh_cliffs(Switches::NONE, run);
        for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
            assert!(
                got <= limit && got <= uncached,
                "{range} {mixed} {all:?} {none:?}"
            );
        }
    }
}
