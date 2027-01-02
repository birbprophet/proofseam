use alloc::vec::Vec;

use super::super::super::fail::{Code, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::term::Node;
use super::super::super::value::Val;
use super::{
    BIG_LIMITS, assert_cliff_le, build_pi_chain, check_axis, check_unit, lookup_term, lookup_val,
    measure_core_cliff, parse_unit_script, run_core_tight, run_in_fresh, run_unit, setup_v320,
    unit_like_ref, with_base,
};
use crate::limits::Limits;

#[test]
fn negative_controls_reject_non_unit_and_mismatched_types() -> Made<()> {
    let script = parse_unit_script(
        "(axiom fb () (! (x A) Bool))\n\
         (axiom gb () (! (x A) Bool))\n\
         (axiom fn_ () (! (x A) Nat))\n\
         (axiom gn_ () (! (x A) Nat))\n\
         (axiom fno () (! (x A) NoEta))\n\
         (axiom gno () (! (x A) NoEta))\n\
         (axiom fw () (! (x A) Wrap))\n\
         (axiom gw () (! (x A) Wrap))\n\
         (axiom d1 () (! (x A) (y (P x)) U))\n\
         (axiom d2 () (! (x A) (y (Q x)) U))\n",
    )?;
    for cod in ["Bool", "Nat", "NoEta", "Wrap", "Type"] {
        let (res, before, after) = run_in_fresh(
            &script,
            setup_v320(Switches::ALL, Limits::DEFAULT),
            |core| {
                let ty = build_pi_chain(core, 512, false, false, cod)?;
                let f = core.heap.local(0, ty)?;
                let g = core.heap.local(1, ty)?;
                Ok((core.unit_like(ty)?, core.conv(f, g)?))
            },
        )?;
        assert_eq!(after, before);
        assert_eq!(res, Ok((false, false)), "cod={cod} must be rejected");
    }
    let (res, before, after) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let d1 = lookup_val(core, "d1")?;
            let d2 = lookup_val(core, "d2")?;
            core.conv(d1, d2)
        },
    )?;
    assert_eq!(after, before);
    assert_eq!(res, Ok(false), "mismatched dependent domain must reject");

    let (res_old, before_old, after_old) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            core.v320 = false;
            let ty = build_pi_chain(core, 4, false, false, "U")?;
            core.unit_like(ty)
        },
    )?;
    assert_eq!(after_old, before_old);
    assert_eq!(res_old, Ok(false), "pre-v320 must not unit-eta Pi types");

    for (lhs, rhs) in [("fb", "gb"), ("fn_", "gn_"), ("fno", "gno"), ("fw", "gw")] {
        let (res, b, a) = run_in_fresh(
            &script,
            setup_v320(Switches::ALL, Limits::DEFAULT),
            |core| {
                let l = lookup_val(core, lhs)?;
                let r = lookup_val(core, rhs)?;
                core.conv(l, r)
            },
        )?;
        assert_eq!(a, b);
        assert_eq!(res, Ok(false), "tampered {lhs}!={rhs} must reject");
    }
    Ok(())
}

#[test]
fn non_unit_and_unit_sharing_prefix_never_cross_contaminate() -> Made<()> {
    let script = parse_unit_script("")?;
    let (res, before, after) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let bad_ty = build_pi_chain(core, 16, true, false, "Bool")?;
            let good_ty = build_pi_chain(core, 16, true, false, "U")?;
            let bad = core.unit_like(bad_ty)?;
            let good = core.unit_like(good_ty)?;
            let bad2 = core.unit_like(bad_ty)?;
            let good2 = core.unit_like(good_ty)?;
            Ok((bad, good, bad2, good2))
        },
    )?;
    assert_eq!(after, before);
    assert_eq!(res, Ok((false, true, false, true)));
    Ok(())
}

#[test]
fn pending_suffixes_preserve_all_committed_one_step_hits() -> Made<()> {
    with_base(|outer| {
        for reference in [true, false] {
            for pending in [false, true] {
                let prep = |c: &mut Core<'_>| {
                    let a = lookup_term(c, "A")?;
                    let b = lookup_term(c, "B")?;
                    let cc = lookup_term(c, "C")?;
                    let mut suffix = lookup_term(c, "U")?;
                    let scope = c.heap.scope(0)?;
                    c.eval(b, &scope)?;
                    let mut suffixes = Vec::new();
                    for _ in 0..16 {
                        suffix = c.make(Node::pi(a, suffix))?;
                        suffixes.push(suffix);
                    }
                    let first = c.make(Node::pi(cc, suffix))?;
                    let first = c.eval(first, &scope)?;
                    assert!(run_unit(c, first, reference)?);
                    let mut probes = Vec::new();
                    for term in suffixes {
                        let probe = c.make(Node::pi(b, term))?;
                        probes.push(c.eval(probe, &scope)?);
                    }
                    if pending {
                        c.caches.begin_pending();
                        let other = build_pi_chain(c, 256, false, false, "Bool")?;
                        assert!(!run_unit(c, other, reference)?);
                        c.caches.end_pending();
                        assert_eq!(c.caches.get(Side::Unit, other), Val::NONE);
                    }
                    Ok(probes)
                };
                let result = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_steps: 1,
                        ..BIG_LIMITS
                    },
                    prep,
                    |c, probes| {
                        for probe in probes {
                            c.steps = 0;
                            assert!(run_unit(c, probe, reference)?);
                            assert_eq!(c.steps, 1);
                        }
                        Ok(())
                    },
                );
                assert_eq!(result, Ok(()), "reference={reference}, pending={pending}");
            }
        }
    })
}

#[test]
fn closed_let_codomain_warms_next_domain_at_eight_steps() -> Made<()> {
    with_base(|outer| {
        let prep = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let ty = lookup_term(c, "Type")?;
            let l = c.make(Node::Let(ty, a, u))?;
            let t1 = c.make(Node::pi(a, l))?;
            let t2 = c.make(Node::pi(l, u))?;
            let scope = c.heap.scope(0)?;
            Ok((c.eval(t1, &scope)?, c.eval(t2, &scope)?, l))
        };
        for reference in [true, false] {
            let op = |c: &mut Core<'_>, (first, second, l)| {
                assert!(run_unit(c, first, reference)?);
                let warmed = c.fixed.get(l);
                let answer = run_unit(c, second, reference)?;
                assert_ne!(warmed, Val::NONE);
                Ok(answer)
            };
            let cliff = measure_core_cliff(outer, Switches::ALL, true, prep, op);
            assert_eq!(cliff.steps, 8);
        }
    })
}

#[test]
fn repeated_dependent_pairs_reuse_locals_at_twelve_nodes() -> Made<()> {
    with_base(|outer| {
        let prep = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let p = lookup_term(c, "P")?;
            let x = c.make(Node::BVar(0))?;
            let px = c.make(Node::app(p, x))?;
            let mut ty = lookup_term(c, "U")?;
            for _ in 0..2 {
                ty = c.make(Node::pi(px, ty))?;
                ty = c.make(Node::pi(a, ty))?;
            }
            let scope = c.heap.scope(0)?;
            let root = c.eval(ty, &scope)?;
            let mut at = root;
            for _ in 0..4 {
                let domain = c.domain(at)?;
                let local = c.open_with(&[at], domain)?;
                at = c.codomain(at, local)?;
            }
            Ok(root)
        };
        for reference in [true, false] {
            let cliff = measure_core_cliff(outer, Switches::ALL, true, prep, |c, v| {
                run_unit(c, v, reference)
            });
            assert_eq!(cliff.nodes, 12);
        }
    })
}

fn unrelated_far_let(c: &mut Core<'_>) -> Res<Val> {
    let ty = lookup_term(c, "Type")?;
    let a = lookup_term(c, "A")?;
    let u = lookup_term(c, "U")?;
    let far = c.make(Node::BVar(32))?;
    let mut body = u;
    for _ in 0..12 {
        body = c.make(Node::Let(ty, a, body))?;
    }
    let target = c.make(Node::Let(ty, far, body))?;
    let mut other = a;
    for _ in 0..4 {
        other = c.make(Node::Let(ty, a, other))?;
    }
    let warm = c.make(Node::Let(ty, far, other))?;
    let start = c.heap.vars_len();
    let mut scope = c.heap.scope(0)?;
    let value = c.eval(a, &scope)?;
    for _ in 0..33 {
        scope = c.heap.bind(&scope, value)?;
    }
    c.eval(warm, &scope)?;
    assert_eq!(c.caches.recall.soft_far.len > 0, c.caches.enabled(7));
    c.heap.truncate_vars(start);
    let mut root = target;
    for _ in 0..33 {
        root = c.make(Node::pi(ty, root))?;
    }
    let scope = c.heap.scope(0)?;
    c.eval(root, &scope)
}

#[test]
fn unrelated_far_memo_preserves_let_depth() -> Made<()> {
    with_base(|outer| {
        let [all, none] = [Switches::ALL, Switches::NONE].map(|switches| {
            let cliff = measure_core_cliff(outer, switches, true, unrelated_far_let, check_unit);
            let model = measure_core_cliff(outer, switches, true, unrelated_far_let, unit_like_ref);
            assert_cliff_le("far let vs reference", cliff, model);
            cliff
        });
        assert_cliff_le("unrelated far memo", all, none);
        assert_eq!((all.depth, none.depth), (14, 14));
    })
}

#[test]
fn deep_unit_eta_keeps_constant_kernel_depth() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for len in [512, 2048, 4096, 32_765] {
                let prep = |c: &mut Core<'_>| {
                    let ty = build_pi_chain(c, len, false, false, "U")?;
                    Ok((c.heap.local(0, ty)?, c.heap.local(1, ty)?))
                };
                check_axis(
                    outer,
                    switches,
                    (true, Code::DEPTH, 2),
                    prep,
                    |c, (f, g)| c.unit_eta(f, g),
                    |d| Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    },
                );
                check_axis(
                    outer,
                    switches,
                    (true, Code::DEPTH, 3),
                    prep,
                    |c, (f, g)| c.conv(f, g),
                    |d| Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    },
                );
            }
        }
    })
}
