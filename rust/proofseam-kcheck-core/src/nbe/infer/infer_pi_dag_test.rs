use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Side, Switches};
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
    let measure = |switches: Switches, use_ref: bool| -> Made<(Vec<String>, u64, usize)> {
        let mut s = open_and_run(&script, switches, BIG_LIMITS)?;
        let mut out: Made<(Vec<String>, u64, usize)> = Err("uninitialized".into());
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                let res = (|| -> Res<(Vec<String>, u64, usize)> {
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
                    Ok((results, core.steps, core.caches.recall.held()))
                })();
                out = res.map_err(|e| format!("{e:?}"));
            })
            .map_err(|e| format!("{e:?}"))?;
        out
    };
    let (res_ref, steps_ref, _) = measure(Switches::NONE, true)?;
    let (res_none, steps_none, held_none) = measure(Switches::NONE, false)?;
    let (res_no0, _, held_no0) = measure(without(0), false)?;
    let (res_all, steps_all, held_all) = measure(Switches::ALL, false)?;
    assert_eq!(res_all, res_ref);
    assert_eq!(res_none, res_ref);
    assert_eq!(res_no0, res_ref);
    assert_eq!(held_none, 0);
    assert_eq!(held_no0, 0);
    assert!(held_all > 0, "expected recall entries under ALL");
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

fn run_piof_case(s: &mut Session) -> Made<(String, usize)> {
    let mut out = (String::new(), 0_usize);
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let Ok(a_term) = make_const_term(core, "A", 0) else {
                return;
            };
            let Ok(p_term) = make_const_term(core, "P", 0) else {
                return;
            };
            let Ok(b_term) = make_const_term(core, "B", 0) else {
                return;
            };
            let mut body = b_term;
            for idx in (1..12_usize).rev() {
                let shift = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
                let Ok(bv) = core.make(Node::BVar(shift)) else {
                    return;
                };
                let Ok(dom) = core.make(Node::App(p_term, bv)) else {
                    return;
                };
                let Ok(next) = core.make(Node::Lam(dom, body)) else {
                    return;
                };
                body = next;
            }
            let Ok(lam_term) = core.make(Node::Lam(a_term, body)) else {
                return;
            };
            let Ok(scope) = core.heap.scope(0) else {
                return;
            };
            let Ok(lam) = core.eval(lam_term, &scope) else {
                return;
            };
            let Ok(pi_of) = core.heap.make(Cell::PiOf(lam)) else {
                return;
            };
            let before_recall = core.caches.recall.held();
            let before_vars = core.heap.vars_len();
            let Ok(sort) = core.infer_pi(pi_of) else {
                return;
            };
            assert_eq!(core.heap.vars_len(), before_vars);
            out = (
                format_sort(core, sort),
                core.caches.recall.held().saturating_sub(before_recall),
            );
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(out)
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
    let (piof_sort, piof_added) = run_piof_case(&mut s_all)?;
    assert_eq!(piof_sort, "(Sort (s 0))");
    assert_eq!(piof_added, 0, "PiOf(lam) must never write recall");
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
                let before_vars = core.heap.vars_len();
                core.caches.begin_pending();
                let ok = core.infer_pi(val);
                if ok.is_err()
                    || core.heap.vars_len() != before_vars
                    || core.caches.recall.held() <= before_recall
                {
                    core.caches.end_pending();
                    return Err(Fail::Invalid.into());
                }
                core.caches.end_pending();
                if core.caches.recall.held() != before_recall {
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
                let err = core.infer_pi(bad_val);
                if err.is_ok()
                    || core.heap.vars_len() != before_vars
                    || core.caches.recall.held() != before_bad_recall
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

#[test]
fn check_pi_and_infer_pi_cross_share_recall_and_copies() -> Made<()> {
    let script = base_script()?;
    let mut s = open_and_run(&script, Switches::ALL, BIG_LIMITS)?;
    let mut out: Made<(u64, u64, String, String, String, String)> = Err("uninitialized".into());
    s.checker
        .inside(&mut s.own.store, |core| {
            core.reset();
            let res = (|| -> Res<(u64, u64, String, String, String, String)> {
                let (top, scope) = build_closed_telescope(core, 80, false)?;
                let checked = core.check(top, &scope, false)?;
                let val = core.heap.close(Shape::Pi, top, &scope)?;
                core.steps = 0;
                let inferred = core.infer_pi(val)?;
                let steps1 = core.steps;
                let (s1, s2) = (format_sort(core, inferred), format_sort(core, checked.ty));
                core.reset();
                let (top2, scope2) = build_closed_telescope(core, 80, false)?;
                let val2 = core.heap.close(Shape::Pi, top2, &scope2)?;
                let inferred2 = core.infer_pi(val2)?;
                core.steps = 0;
                let checked2 = core.check(top2, &scope2, false)?;
                let steps2 = core.steps;
                Ok((
                    steps1,
                    steps2,
                    s1,
                    s2,
                    format_sort(core, inferred2),
                    format_sort(core, checked2.ty),
                ))
            })();
            out = res.map_err(|e| format!("{e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    let (steps1, steps2, s1, s2, s3, s4) = out?;
    assert_eq!(s1, s2);
    assert_eq!(s3, s4);
    assert!(
        steps1 <= 4,
        "expected immediate recall hit from check_pi, got {steps1} steps"
    );
    assert!(
        steps2 <= 4,
        "expected immediate recall hit from infer_pi, got {steps2} steps"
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

    for round in 0..64_usize {
        let len = 4_usize.saturating_add(rng.below(32));
        let seed = u64::try_from(rng.below(1_000_000)).unwrap_or(0);
        let bad = if round % 8 == 7 {
            Some(rng.below(len))
        } else {
            None
        };
        let run_case = |s: &mut Session, use_ref: bool| -> Made<Result<String, Code>> {
            let mut out = Err(Code::from(Fail::Invalid));
            s.checker
                .inside(&mut s.own.store, |core| {
                    core.reset();
                    let mut local_rng = Random::new(seed);
                    let Ok(a) = make_const_term(core, "A", 0) else {
                        return;
                    };
                    let Ok(b) = make_const_term(core, "B", 0) else {
                        return;
                    };
                    let Ok(x0) = make_const_term(core, "x0", 0) else {
                        return;
                    };
                    let z = core.levels.zero();
                    let s1 = core.levels.succ(z).unwrap_or(z);
                    let Ok(t0) = core.make(Node::Sort(z)) else {
                        return;
                    };
                    let Ok(t1) = core.make(Node::Sort(s1)) else {
                        return;
                    };
                    let mut pool = vec![t0, t1, a, b];
                    for idx in 0..len {
                        let dom = if bad == Some(idx) {
                            x0
                        } else {
                            let pick = local_rng.below(pool.len());
                            pool.get(pick).copied().unwrap_or(a)
                        };
                        let body = pool.last().copied().unwrap_or(t0);
                        let Ok(pi) = core.make(Node::Pi(dom, body)) else {
                            return;
                        };
                        pool.push(pi);
                    }
                    let Ok(scope) = core.heap.scope(0) else {
                        return;
                    };
                    let Some(&top) = pool.last() else {
                        return;
                    };
                    let Ok(val) = core.heap.close(Shape::Pi, top, &scope) else {
                        return;
                    };
                    let before_vars = core.heap.vars_len();
                    let res = if use_ref {
                        infer_pi_ref(core, val)
                    } else {
                        core.infer_pi(val)
                    };
                    assert_eq!(core.heap.vars_len(), before_vars);
                    out = res.map(|v| format_sort(core, v));
                })
                .map_err(|e| format!("{e:?}"))?;
            Ok(out)
        };
        let expected = run_case(&mut s_none, true)?;
        let got_all = run_case(&mut s_all, false)?;
        let got_no0 = run_case(&mut s_no0, false)?;
        let got_no7 = run_case(&mut s_no7, false)?;
        assert_eq!(got_all.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no0.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no7.is_ok(), expected.is_ok(), "round={round}");
        if let Ok(ref exp) = expected {
            assert_eq!(got_all.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no0.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no7.as_ref().ok(), Some(exp), "round={round}");
        }
        if bad.is_some() {
            let mut fresh = open_and_run(&script, Switches::ALL, LIMITS)?;
            let got_fresh = run_case(&mut fresh, false)?;
            assert!(
                got_fresh.is_err(),
                "fresh checker must reject tampered round={round}"
            );
        }
    }
    Ok(())
}
