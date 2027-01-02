use alloc::format;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Mode, Side, Switches};
use super::super::super::term::Node;
use super::super::super::value::{Cell, Val};
use super::{
    BIG_LIMITS, ETA_FLAGS, assert_cliff_le, build_consecutive_let_pi, check_axis, lookup_term,
    lookup_val, measure_core_cliff, parse_unit_script, run_core_tight, run_unit, with_base,
    with_inductive_flags, with_script,
};
use crate::level::LevelId;
use crate::limits::Limits;

#[test]
fn polymorphic_suffix_misses_then_hits_under_distinct_roots() -> Made<()> {
    let script = parse_unit_script(
        "(data PolyU (u) 0 0 0 - (S u) ((PolyU.mk 0 (@ PolyU u)))\n\
          ((PolyU.rec (v u) n 1 1 ((m (-> (@ PolyU u) (S v))) (i (m (@ PolyU.mk u))))\n\
           (! (t (@ PolyU u)) (m t)) ((PolyU.mk 0 i)))))\n\
         (axiom PA (u) (S u))\n",
    )?;
    let script = with_inductive_flags(script, "PolyU", ETA_FLAGS);
    with_script(&script, |outer| {
        let poly_res = run_core_tight(
            outer,
            Switches::ALL,
            BIG_LIMITS,
            |c| {
                let poly_u = c.names.lookup("PolyU").ok_or(Fail::Invalid)?;
                let poly_a = c.names.lookup("PA").ok_or(Fail::Invalid)?;
                let params = c.constant(poly_u).ok_or(Fail::Invalid)?.params;
                let param_name = *c.params(params)?.first().ok_or(Fail::Invalid)?;
                let p_lvl = c.levels.param(param_name).ok_or(Fail::Nodes)?;
                let p_list = c.heap.terms.level_list(&[p_lvl])?;
                let zero_list = c.heap.terms.level_list(&[LevelId(0)])?;
                let one = c.levels.succ(LevelId(0)).ok_or(Fail::Nodes)?;
                let one_list = c.heap.terms.level_list(&[one])?;
                let root0 = c.root(params, zero_list)?;
                let root1 = c.root(params, one_list)?;
                let pu = c.make(Node::Const {
                    name: poly_u,
                    levels: p_list,
                })?;
                let pa = c.make(Node::Const {
                    name: poly_a,
                    levels: p_list,
                })?;
                let mut suffix = pu;
                for _ in 0..32 {
                    suffix = c.make(Node::pi(pa, suffix))?;
                }
                let b_term = lookup_term(c, "B")?;
                let c_term = lookup_term(c, "C")?;
                let t1 = c.make(Node::pi(c_term, suffix))?;
                let t2 = c.make(Node::pi(b_term, suffix))?;
                let s0 = c.heap.scope(root0)?;
                let s1 = c.heap.scope(root1)?;
                let _ = c.eval(b_term, &s0)?;
                let _ = c.eval(b_term, &s1)?;
                let v1_r0 = c.eval(t1, &s0)?;
                let v2_r0 = c.eval(t2, &s0)?;
                let v2_r1 = c.eval(t2, &s1)?;
                let v1_r1 = c.eval(t1, &s1)?;
                assert_ne!(v2_r0, v2_r1);
                assert!(c.unit_like(v1_r0)?);
                Ok((v2_r0, v2_r1, v1_r1))
            },
            |c, (v2_r0, v2_r1, v1_r1)| {
                c.limits.max_steps = 1;
                c.ceiling = 1;
                c.steps = 0;
                assert!(c.unit_like(v2_r0)?);
                c.steps = 0;
                assert_eq!(c.unit_like(v2_r1), Err(Code::STEPS));
                assert_eq!(c.caches.get(Side::Unit, v2_r1), Val::NONE);
                c.limits.max_steps = BIG_LIMITS.max_steps;
                c.ceiling = BIG_LIMITS.max_steps;
                c.steps = 0;
                assert!(c.unit_like(v2_r1)?);
                c.limits.max_steps = 1;
                c.ceiling = 1;
                c.steps = 0;
                assert!(c.unit_like(v1_r1)?);
                assert_eq!(c.steps, 1);
                c.unit_like(v2_r1)
            },
        );
        assert_eq!(poly_res, Ok(true));
    })
}

#[test]
fn consecutive_lets_preserve_evaluator_depth_and_restore_scope() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for reference in [true, false] {
                let prep = |c: &mut Core<'_>| build_consecutive_let_pi(c, 600, "U");
                let op = |c: &mut Core<'_>, v| run_unit(c, v, reference);
                assert_eq!(
                    run_core_tight(outer, switches, Limits::DEFAULT, prep, op),
                    Err(Code::DEPTH)
                );
                check_axis(outer, switches, (true, Code::DEPTH, 601), prep, op, |d| {
                    Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    }
                });
            }
            for len in [16, 600] {
                let result = run_core_tight(
                    outer,
                    switches,
                    Limits {
                        max_depth: 602,
                        ..BIG_LIMITS
                    },
                    |c| build_consecutive_let_pi(c, len, "U"),
                    |c, ty| {
                        let f = c.heap.local(0, ty)?;
                        let g = c.heap.local(1, ty)?;
                        Ok(c.unit_like(ty)? && c.unit_eta(f, g)? && c.conv(f, g)?)
                    },
                );
                assert_eq!(result, Ok(true));
            }
        }
    })
}

#[test]
fn warmed_closed_and_open_let_respect_eval_cache() -> Made<()> {
    let script = parse_unit_script("(axiom F4 () (-> A (-> A (-> A (-> A Type)))))\n")?;
    with_script(&script, |outer| {
        let prep_warmed_closed_let = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let sort1 = lookup_term(c, "Type")?;
            let mut let_chain = u;
            for _ in 0..32 {
                let_chain = c.make(Node::Let(sort1, a, let_chain))?;
            }
            let scope = c.heap.scope(0)?;
            let _ = c.eval(a, &scope)?;
            let u_val = c.eval(let_chain, &scope)?;
            assert!(c.unit_like(u_val)?);
            let pi = c.make(Node::pi(a, let_chain))?;
            c.eval(pi, &scope)
        };
        let iter_c = measure_core_cliff(
            outer,
            Switches::ALL,
            true,
            prep_warmed_closed_let,
            |c, ty| run_unit(c, ty, false),
        );
        let ref_c = measure_core_cliff(
            outer,
            Switches::ALL,
            true,
            prep_warmed_closed_let,
            |c, ty| run_unit(c, ty, true),
        );
        assert_cliff_le("warmed closed let iter<=ref", iter_c, ref_c);
        assert_eq!(iter_c.steps, 1);

        let prep_warmed_open_let = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let f4 = lookup_term(c, "F4")?;
            let u = lookup_term(c, "U")?;
            let sort1 = lookup_term(c, "Type")?;
            let bv0 = c.make(Node::BVar(0))?;
            let app1 = c.make(Node::app(f4, bv0))?;
            let app2 = c.make(Node::app(app1, bv0))?;
            let app3 = c.make(Node::app(app2, bv0))?;
            let big_val = c.make(Node::app(app3, bv0))?;
            let open_let = c.make(Node::Let(sort1, big_val, u))?;
            let pi = c.make(Node::pi(a, open_let))?;
            let scope = c.heap.scope(0)?;
            let a_val = c.eval(a, &scope)?;
            let pi_val = c.eval(pi, &scope)?;
            let local = c.open_with(&[pi_val], a_val)?;
            let opened = c.heap.opened(pi_val)?;
            let bound = c.heap.bind(&opened, local)?;
            let u_val = c.eval(open_let, &bound)?;
            assert!(c.unit_like(u_val)?);
            Ok(pi_val)
        };
        let open_iter =
            measure_core_cliff(outer, Switches::ALL, true, prep_warmed_open_let, |c, ty| {
                run_unit(c, ty, false)
            });
        let open_ref =
            measure_core_cliff(outer, Switches::ALL, true, prep_warmed_open_let, |c, ty| {
                run_unit(c, ty, true)
            });
        assert_cliff_le("warmed open let iter<=ref", open_iter, open_ref);
    })
}

#[test]
fn wrong_inductive_arity_rejected() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for use_ref in [false, true] {
                let res = run_core_tight(
                    outer,
                    switches,
                    BIG_LIMITS,
                    |c| {
                        let box_u = lookup_val(c, "BoxU")?;
                        let a = lookup_val(c, "A")?;
                        let exact = c.heap.apply(box_u, &[a])?;
                        let over = c.heap.apply(box_u, &[a, a])?;
                        let a_term = lookup_term(c, "A")?;
                        let box_u_term = lookup_term(c, "BoxU")?;
                        let pi_under = c.make(Node::pi(a_term, box_u_term))?;
                        let scope = c.heap.scope(0)?;
                        let pi_under_val = c.eval(pi_under, &scope)?;
                        Ok((box_u, exact, over, pi_under_val))
                    },
                    |c, (under, exact, over, pi_under)| {
                        Ok((
                            run_unit(c, under, use_ref)?,
                            run_unit(c, exact, use_ref)?,
                            run_unit(c, over, use_ref)?,
                            run_unit(c, pi_under, use_ref)?,
                        ))
                    },
                );
                assert_eq!(
                    res,
                    Ok((false, true, false, false)),
                    "wrong arity mismatch sw={switches:?} ref={use_ref}"
                );
            }
        }
    })
}

#[test]
fn nested_dependent_pi_of_accepts_and_matches_ref() -> Made<()> {
    let script = parse_unit_script(
        "(axiom u0 () U)\n\
         (axiom b0 () Bool)\n\
         (def depLamU () (! (x A) (! (y (P x)) (! (z (R x y)) U))) (\\ (x A) (\\ (y (P x)) (\\ (z (R x y)) u0))))\n\
         (def depLamB () (! (x A) (! (y (P x)) (! (z (R x y)) Bool))) (\\ (x A) (\\ (y (P x)) (\\ (z (R x y)) b0))))\n",
    )?;
    with_script(&script, |outer| {
        for (name, expected) in [("depLamU", true), ("depLamB", false)] {
            let prep = |c: &mut Core<'_>| {
                let lam = lookup_val(c, name)?;
                let lam = c.whnf(lam, Mode::Full)?;
                c.heap.make(Cell::PiOf(lam))
            };
            let all_iter = measure_core_cliff(outer, Switches::ALL, expected, prep, |c, ty| {
                run_unit(c, ty, false)
            });
            let all_ref = measure_core_cliff(outer, Switches::ALL, expected, prep, |c, ty| {
                run_unit(c, ty, true)
            });
            let none_iter = measure_core_cliff(outer, Switches::NONE, expected, prep, |c, ty| {
                run_unit(c, ty, false)
            });
            assert_cliff_le(&format!("piof {name} ALL iter<=ref"), all_iter, all_ref);
            assert_cliff_le(&format!("piof {name} ALL<=NONE"), all_iter, none_iter);
        }
    })
}
