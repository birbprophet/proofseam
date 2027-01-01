use alloc::format;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::term::Node;
use super::super::super::value::{Cell, Val};
use super::{
    BIG_LIMITS, alias_script, assert_cliff_le, build_consecutive_let_pi, build_pi_chain,
    build_pi_term, check_axis, check_unit, lookup_term, lookup_val, measure_core_cliff,
    parse_unit_script, run_core_tight, run_unit, unit_like_ref, with_base, with_script,
};
use crate::limits::Limits;

fn build_shared_dep_suffix_pair(core: &mut Core<'_>, suffix_len: usize) -> Res<(Val, Val)> {
    let a = lookup_term(core, "A")?;
    let b = lookup_term(core, "B")?;
    let c = lookup_term(core, "C")?;
    let p = lookup_term(core, "P")?;
    let mut suffix = lookup_term(core, "U")?;
    for idx in (0..suffix_len).rev() {
        let shift = u32::try_from(idx.saturating_add(1)).map_err(|_| Fail::Nodes)?;
        let bv = core.make(Node::BVar(shift))?;
        let dom = core.make(Node::App(p, bv))?;
        suffix = core.make(Node::Pi(dom, suffix))?;
    }
    let t1_inner = core.make(Node::Pi(b, suffix))?;
    let t1 = core.make(Node::Pi(a, t1_inner))?;
    let t2_inner = core.make(Node::Pi(c, suffix))?;
    let t2 = core.make(Node::Pi(a, t2_inner))?;
    let scope = core.heap.scope(0)?;
    Ok((core.eval(t1, &scope)?, core.eval(t2, &scope)?))
}

fn compare_with_model(
    outer: &Core<'_>,
    label: &str,
    expected: bool,
    prep: impl Fn(&mut Core<'_>) -> Res<Val> + Copy,
) {
    let [all, none] = [Switches::ALL, Switches::NONE].map(|switches| {
        let actual = measure_core_cliff(outer, switches, expected, prep, check_unit);
        let model = measure_core_cliff(outer, switches, expected, prep, unit_like_ref);
        assert_eq!(
            (actual.steps, actual.nodes),
            (model.steps, model.nodes),
            "{label} {switches:?}"
        );
        assert!(actual.depth <= model.depth, "{label} {switches:?}");
        actual
    });
    assert_cliff_le(label, all, none);
}

#[test]
fn differential_unit_like_matches_ref_and_monotone_cliffs() -> Made<()> {
    with_base(|outer| {
        for (label, count, dep, let_wrap, cod, expected) in [
            ("syn1", 1_usize, false, false, "U", true),
            ("syn8", 8, false, false, "U", true),
            ("syn32", 32, false, false, "U", true),
            ("dep1", 1, true, false, "U", true),
            ("dep8", 8, true, false, "U", true),
            ("dep32", 32, true, false, "U", true),
            ("letwrap8", 8, false, true, "U", true),
            ("letwrap32", 32, false, true, "U", true),
            ("neg_bool8", 8, false, false, "Bool", false),
            ("neg_wrap8", 8, true, false, "Wrap", false),
            ("neg_type4", 4, false, false, "Type", false),
        ] {
            compare_with_model(outer, label, expected, |c| {
                build_pi_chain(c, count, dep, let_wrap, cod)
            });
        }
        for count in [1_usize, 8, 32] {
            compare_with_model(outer, &format!("consecutive lets {count}"), true, |c| {
                build_consecutive_let_pi(c, count, "U")
            });
        }
    })?;
    for n in [1_usize, 8, 32] {
        let script = alias_script(n, "U")?;
        with_script(&script, |outer| {
            compare_with_model(outer, &format!("alias {n}"), true, |c| lookup_val(c, "F0"));
        })?;
    }
    Ok(())
}

#[test]
fn warmed_codomain_succeeds_at_single_remaining_step() -> Made<()> {
    let script = parse_unit_script(
        "(axiom u0 () U)\n\
         (def idU () (-> A U) (\\ (x A) u0))\n",
    )?;
    with_script(&script, |outer| {
        let prep_pi = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let scope = c.heap.scope(0)?;
            let _ = c.eval(a, &scope)?;
            let u_val = c.eval(u, &scope)?;
            assert!(c.unit_like(u_val)?);
            let t_term = c.make(Node::Pi(a, u))?;
            c.eval(t_term, &scope)
        };
        for use_ref in [false, true] {
            let ok = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 1,
                    ..BIG_LIMITS
                },
                prep_pi,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(
                ok,
                Ok(true),
                "warmed codomain failed at 1 step (ref={use_ref})"
            );
            let oos = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 0,
                    ..BIG_LIMITS
                },
                prep_pi,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(oos, Err(Code::STEPS));
        }

        let prep_piof = |c: &mut Core<'_>| {
            let u = lookup_term(c, "U")?;
            let scope = c.heap.scope(0)?;
            let u_val = c.eval(u, &scope)?;
            assert!(c.unit_like(u_val)?);
            let id_u = lookup_val(c, "idU")?;
            let id_u = c.whnf(id_u, Mode::Full)?;
            let pi_of = c.heap.make(Cell::PiOf(id_u))?;
            let _ = c.domain(pi_of)?;
            let a = lookup_val(c, "A")?;
            let local = c.open_with(&[pi_of], a)?;
            let body = c.codomain(id_u, local)?;
            let _ = c.infer(body)?;
            Ok(pi_of)
        };
        let iter_c = measure_core_cliff(outer, Switches::ALL, true, prep_piof, |c, ty| {
            run_unit(c, ty, false)
        });
        let ref_c = measure_core_cliff(outer, Switches::ALL, true, prep_piof, |c, ty| {
            run_unit(c, ty, true)
        });
        assert_cliff_le("piof warmed codomain iter<=ref", iter_c, ref_c);
    })
}

#[test]
fn warmed_closed_suffix_succeeds_in_one_step() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        let prep_warmed_s = |c: &mut Core<'_>| {
            let s_term = build_pi_term(c, 64, false, false, "U")?;
            let b_term = lookup_term(c, "B")?;
            let scope = c.heap.scope(0)?;
            let s_val = c.eval(s_term, &scope)?;
            let _ = c.eval(b_term, &scope)?;
            assert!(c.unit_like(s_val)?);
            let t_term = c.make(Node::Pi(b_term, s_term))?;
            c.eval(t_term, &scope)
        };
        for use_ref in [false, true] {
            let ok1 = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 1,
                    ..BIG_LIMITS
                },
                prep_warmed_s,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(ok1, Ok(true));
            let oos = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 0,
                    ..BIG_LIMITS
                },
                prep_warmed_s,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(oos, Err(Code::STEPS));
        }
        let c_iter = measure_core_cliff(outer, Switches::ALL, true, prep_warmed_s, |c, ty| {
            run_unit(c, ty, false)
        });
        let c_ref = measure_core_cliff(outer, Switches::ALL, true, prep_warmed_s, |c, ty| {
            run_unit(c, ty, true)
        });
        assert_cliff_le("warmed suffix iter<=ref", c_iter, c_ref);
    })
}

#[test]
fn shared_closed_suffix_preserves_one_step_hits() -> Made<()> {
    with_base(|outer| {
        for (len, preloaded) in [(32, 2), (33, 1), (34, 0), (64, 0)] {
            let prep = |c: &mut Core<'_>| {
                for name in ["P", "Q"].into_iter().take(preloaded) {
                    lookup_term(c, name)?;
                }
                let a = lookup_term(c, "A")?;
                let b = lookup_term(c, "B")?;
                let cc = lookup_term(c, "C")?;
                let mut suffix = lookup_term(c, "U")?;
                for _ in 0..len {
                    suffix = c.make(Node::Pi(a, suffix))?;
                }
                let first = c.make(Node::Pi(cc, suffix))?;
                let second = c.make(Node::Pi(b, suffix))?;
                let scope = c.heap.scope(0)?;
                c.eval(b, &scope)?;
                Ok((c.eval(first, &scope)?, c.eval(second, &scope)?, suffix))
            };
            let pair = |c: &mut Core<'_>, (first, second, _)| {
                Ok(c.unit_like(first)? && c.unit_like(second)?)
            };
            let all = measure_core_cliff(outer, Switches::ALL, true, prep, pair);
            let none = measure_core_cliff(outer, Switches::NONE, true, prep, pair);
            assert_cliff_le("two prefixes", all, none);
            for reference in [true, false] {
                let warm = |c: &mut Core<'_>| {
                    let (first, second, suffix) = prep(c)?;
                    assert!(run_unit(c, first, reference)?);
                    Ok((second, suffix))
                };
                check_axis(
                    outer,
                    Switches::ALL,
                    (true, Code::STEPS, 1),
                    warm,
                    |c, (second, _)| run_unit(c, second, reference),
                    |max_steps| Limits {
                        max_steps,
                        ..BIG_LIMITS
                    },
                );
                let hit = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_steps: 0,
                        ..BIG_LIMITS
                    },
                    |c| {
                        let (_, suffix) = warm(c)?;
                        let scope = c.heap.scope(0)?;
                        c.eval(suffix, &scope)
                    },
                    |c, v| run_unit(c, v, reference),
                );
                assert_eq!(hit, Ok(true));
            }
            let model =
                measure_core_cliff(outer, Switches::ALL, true, prep, |c, (first, second, _)| {
                    Ok(unit_like_ref(c, first)? && unit_like_ref(c, second)?)
                });
            assert_cliff_le("two prefixes vs reference", all, model);
        }
    })
}

#[test]
fn shared_dependent_suffix_reuses_cache() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        let prep_dep_pair = |c: &mut Core<'_>| build_shared_dep_suffix_pair(c, 24);
        let dep_all_iter =
            measure_core_cliff(outer, Switches::ALL, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(c.unit_like(t1)? && c.unit_like(t2)?)
            });
        let dep_all_ref =
            measure_core_cliff(outer, Switches::ALL, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(unit_like_ref(c, t1)? && unit_like_ref(c, t2)?)
            });
        let dep_none_iter =
            measure_core_cliff(outer, Switches::NONE, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(c.unit_like(t1)? && c.unit_like(t2)?)
            });
        assert_cliff_le("dep shared ALL iter<=ref", dep_all_iter, dep_all_ref);
        assert_cliff_le("dep shared ALL<=NONE", dep_all_iter, dep_none_iter);

        for reference in [true, false] {
            let prep = |c: &mut Core<'_>| {
                let (t1, t2) = prep_dep_pair(c)?;
                let scope = c.heap.scope(0)?;
                let a_term = lookup_term(c, "A")?;
                let c_term = lookup_term(c, "C")?;
                c.eval(a_term, &scope)?;
                c.eval(c_term, &scope)?;
                assert!(run_unit(c, t1, reference)?);
                Ok(t2)
            };
            check_axis(
                outer,
                Switches::ALL,
                (true, Code::STEPS, 4),
                prep,
                |c, v| run_unit(c, v, reference),
                |max_steps| Limits {
                    max_steps,
                    ..BIG_LIMITS
                },
            );
        }

        let dep_far_t2_steps = run_core_tight(
            outer,
            Switches::ALL,
            Limits {
                max_steps: 2,
                ..BIG_LIMITS
            },
            |c| {
                let a = lookup_term(c, "A")?;
                let b = lookup_term(c, "B")?;
                let cc = lookup_term(c, "C")?;
                let p = lookup_term(c, "P")?;
                let mut suffix = lookup_term(c, "U")?;
                for idx in (0..40_usize).rev() {
                    let shift = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
                    let bv = c.make(Node::BVar(shift))?;
                    let dom = c.make(Node::App(p, bv))?;
                    suffix = c.make(Node::Pi(dom, suffix))?;
                }
                let ax = c.make(Node::Pi(a, suffix))?;
                let t1 = c.make(Node::Pi(b, ax))?;
                let t2 = c.make(Node::Pi(cc, ax))?;
                let scope = c.heap.scope(0)?;
                let _ = c.eval(a, &scope)?;
                let _ = c.eval(cc, &scope)?;
                let v1 = c.eval(t1, &scope)?;
                let v2 = c.eval(t2, &scope)?;
                assert!(c.unit_like(v1)?);
                Ok(v2)
            },
            check_unit,
        );
        assert_eq!(dep_far_t2_steps, Ok(true));
    })
}
