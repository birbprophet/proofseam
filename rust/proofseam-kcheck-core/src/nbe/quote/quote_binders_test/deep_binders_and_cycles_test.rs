use alloc::format;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::Val;
use super::super::super::words::Word;
use super::{
    BIG_LIMITS, SMALL_DEPTH_LIMITS, build_deep_pi_term, find_min_depth_for_quote,
    find_min_nodes_for_quote, fresh_core, measure_quote, with_session, without_quote_cache,
};
use crate::level::NameId;
use crate::limits::Limits;

const CORE_DEFAULT_DEPTH: u32 = 512;

fn build_deep_lam_term(core: &mut Core<'_>, vec_name: NameId, depth: usize) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let vec_const = core.con(vec_name, &[])?;
    let last_dist = u32::try_from(depth.saturating_sub(1)).unwrap_or(0);
    let body_bvar = core.make(Node::BVar(last_dist))?;
    let mut term = core.app(vec_const, body_bvar)?;
    for idx in (1..depth).rev() {
        let dist = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist))?;
        let domain = core.app(vec_const, bvar)?;
        term = core.make(Node::lam(domain, term))?;
    }
    core.make(Node::lam(nat, term))
}

fn build_const_telescope(core: &mut Core<'_>, depth: usize, is_lam: bool) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let mut term = nat;
    for _ in 0..depth {
        term = core.make(if is_lam {
            Node::lam(nat, term)
        } else {
            Node::pi(nat, term)
        })?;
    }
    Ok(term)
}

fn build_self_application(core: &mut Core<'_>) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let x = core.make(Node::BVar(1))?;
    let xx = core.app(x, x)?;
    let lam_y = core.make(Node::lam(nat, xx))?;
    let f = core.make(Node::lam(nat, lam_y))?;
    let b0 = core.make(Node::BVar(0))?;
    let ff = core.app(b0, b0)?;
    core.make(Node::Let(nat, f, ff))
}

fn check_deep_pi_512_cliffs(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    limits: Limits,
    used_steps: u64,
) -> Made<u32> {
    let build_val = |c: &mut Core<'_>| -> Res<Val> {
        let t = build_deep_pi_term(c, vec_name, 512)?;
        c.open_term(t)
    };
    let pr_n = find_min_nodes_for_quote(core, switches, false, 16_384, &build_val)?;
    let ref_n = find_min_nodes_for_quote(core, switches, true, 16_384, &build_val)?;
    assert_eq!(
        pr_n, ref_n,
        "pi 512 nodes {switches:?} pr_n={pr_n} ref_n={ref_n}"
    );

    core.reset();
    let pi_term2 = build_deep_pi_term(core, vec_name, 512).map_err(|e| format!("{e:?}"))?;
    let pi_val2 = core.open_term(pi_term2).map_err(|e| format!("{e:?}"))?;
    let exact = core.steps.saturating_add(used_steps);
    core.limits = Limits {
        max_steps: exact,
        ..limits
    };
    core.ceiling = exact;
    assert_eq!(core.quote(pi_val2), Ok(pi_term2));
    assert_eq!(core.depth, 0);

    core.reset();
    core.limits = limits;
    core.ceiling = limits.max_steps;
    let pi_term3 = build_deep_pi_term(core, vec_name, 512).map_err(|e| format!("{e:?}"))?;
    let pi_val3 = core.open_term(pi_term3).map_err(|e| format!("{e:?}"))?;
    let short = core.steps.saturating_add(used_steps.saturating_sub(1));
    core.limits = Limits {
        max_steps: short,
        ..limits
    };
    core.ceiling = short;
    assert_eq!(core.quote(pi_val3), Err(Code::STEPS));
    assert_eq!(core.depth, 0);
    assert_eq!(core.caches.get(Side::Quote, pi_val3), Val::NONE);
    Ok(pr_n)
}

#[test]
fn deep_open_binders_pass_at_constant_kernel_depth_under_all_and_none() -> Made<()> {
    for (len, max_depth) in [
        (512_usize, CORE_DEFAULT_DEPTH),
        (2_048_usize, 16_u32),
        (32_770_usize, 16_u32),
    ] {
        let mut all_m = None;
        let mut none_m = None;
        let mut all_n = None;
        let mut none_n = None;
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = Limits {
                max_steps: 50_000_000,
                max_depth,
                max_nodes: 1 << 22,
            };
            let (measured, min_nodes) = with_session(switches, limits, |core, vec_name| {
                let pi_term =
                    build_deep_pi_term(core, vec_name, len).map_err(|e| format!("{e:?}"))?;
                let pi_val = core.open_term(pi_term).map_err(|e| format!("{e:?}"))?;
                let measured = measure_quote(core, pi_val, false).map_err(|e| format!("{e:?}"))?;
                assert_eq!(measured.term, pi_term, "pi len={len} {switches:?}");
                assert_eq!(measured.depth_after, 0);
                assert_eq!(measured.vars_after, 0);
                if switches.has(7) {
                    assert_eq!(measured.cached, Val(pi_term.0));
                } else {
                    assert_eq!(measured.cached, Val::NONE);
                }
                let min_nodes = if len == 512 {
                    Some(check_deep_pi_512_cliffs(
                        core,
                        vec_name,
                        switches,
                        limits,
                        measured.steps,
                    )?)
                } else {
                    None
                };
                Ok((measured, min_nodes))
            })?;
            if switches == Switches::ALL {
                all_m = Some(measured);
                all_n = min_nodes;
            } else {
                none_m = Some(measured);
                none_n = min_nodes;
            }
        }
        let all_m = all_m.ok_or("missing ALL")?;
        let none_m = none_m.ok_or("missing NONE")?;
        assert!(all_m.steps <= none_m.steps, "pi len={len} steps");
        assert!(all_m.terms <= none_m.terms, "pi len={len} terms");
        assert!(all_m.cells <= none_m.cells, "pi len={len} cells");
        if let (Some(an), Some(nn)) = (all_n, none_n) {
            assert!(an <= nn, "pi len={len} min_nodes {an} > {nn}");
        }
    }

    let mut lam_all = None;
    let mut lam_none = None;
    for switches in [Switches::ALL, Switches::NONE] {
        let measured = with_session(switches, SMALL_DEPTH_LIMITS, |core, vec_name| {
            let lam_term =
                build_deep_lam_term(core, vec_name, 2_048).map_err(|e| format!("{e:?}"))?;
            let lam_val = core.open_term(lam_term).map_err(|e| format!("{e:?}"))?;
            let measured = measure_quote(core, lam_val, false).map_err(|e| format!("{e:?}"))?;
            assert_eq!(measured.term, lam_term, "lam 2048 {switches:?}");
            assert_eq!(measured.depth_after, 0);
            assert_eq!(measured.vars_after, 0);
            Ok(measured)
        })?;
        if switches == Switches::ALL {
            lam_all = Some(measured);
        } else {
            lam_none = Some(measured);
        }
    }
    let lam_all = lam_all.ok_or("missing lam ALL")?;
    let lam_none = lam_none.ok_or("missing lam NONE")?;
    assert!(lam_all.steps <= lam_none.steps);
    assert!(lam_all.terms <= lam_none.terms);
    assert!(lam_all.cells <= lam_none.cells);
    Ok(())
}

#[test]
fn cyclic_self_application_is_bounded_by_max_nodes_well_below_max_steps() -> Made<()> {
    let nodes_err = Code::from(Fail::Nodes);
    for switches in [Switches::ALL, Switches::NONE, without_quote_cache()] {
        let limits = Limits {
            max_steps: 100_000,
            max_depth: 16,
            max_nodes: 64,
        };
        let steps_64 = with_session(switches, BIG_LIMITS, |base, _| {
            let mut core = fresh_core(base, limits, switches);
            let term = build_self_application(&mut core).map_err(|e| format!("{e:?}"))?;
            let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
            let vars_before = core.heap.vars_len();
            let steps_before = core.steps;
            let res = core.quote(val);
            let used = core.steps.saturating_sub(steps_before);
            assert_eq!(res, Err(nodes_err), "{switches:?}");
            assert_eq!(core.depth, 0, "{switches:?}");
            assert_eq!(core.heap.vars_len(), vars_before, "{switches:?}");
            assert_eq!(core.caches.get(Side::Quote, val), Val::NONE, "{switches:?}");
            assert!(used < 1_000, "too many steps {used} under {switches:?}");
            assert!(
                used < limits.max_steps,
                "hit max_steps instead of nodes bound under {switches:?}"
            );
            if switches == Switches::ALL {
                assert!(
                    core.heap.size() < 64,
                    "expected interned closure cells < 64, got {}",
                    core.heap.size()
                );
            }
            Ok(used)
        })?;
        if switches == Switches::ALL {
            let steps_32 = with_session(switches, BIG_LIMITS, |base, _| {
                let smaller = Limits {
                    max_steps: 100_000,
                    max_depth: 16,
                    max_nodes: 32,
                };
                let mut core = fresh_core(base, smaller, switches);
                let term = build_self_application(&mut core).map_err(|e| format!("{e:?}"))?;
                let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                let vars_before = core.heap.vars_len();
                let steps_before = core.steps;
                let res = core.quote(val);
                let used = core.steps.saturating_sub(steps_before);
                assert_eq!(res, Err(nodes_err));
                assert_eq!(core.depth, 0);
                assert_eq!(core.heap.vars_len(), vars_before);
                assert_eq!(core.caches.get(Side::Quote, val), Val::NONE);
                assert!(core.heap.size() < 32);
                Ok(used)
            })?;
            let delta = steps_64.saturating_sub(steps_32);
            assert!(
                delta >= 32,
                "expected linear binder bound scaling: {steps_32} -> {steps_64}"
            );
            assert_eq!(
                delta.checked_rem(32),
                Some(0),
                "expected exact 32-binder step delta: {steps_32} -> {steps_64}"
            );
            let step_per_binder = delta.checked_div(32).ok_or("zero divisor")?;
            assert!(
                steps_64 <= step_per_binder.saturating_mul(64).saturating_add(16),
                "binder count exceeded max_nodes=64: steps_64={steps_64} per_binder={step_per_binder}"
            );
        }
    }

    with_session(Switches::ALL, BIG_LIMITS, |core, _| {
        let two_binders = build_const_telescope(core, 2, false).map_err(|e| format!("{e:?}"))?;
        let val = core.open_term(two_binders).map_err(|e| format!("{e:?}"))?;
        for cap in [0_u32, 1_u32] {
            let vars_before = core.heap.vars_len();
            let saved = core.limits;
            core.limits = Limits {
                max_nodes: cap,
                ..saved
            };
            let res = core.quote(val);
            core.limits = saved;
            assert_eq!(res, Err(nodes_err), "cap={cap}");
            assert_eq!(core.depth, 0, "cap={cap}");
            assert_eq!(core.heap.vars_len(), vars_before, "cap={cap}");
            assert_eq!(core.caches.get(Side::Quote, val), Val::NONE, "cap={cap}");
        }
        Ok(())
    })
}

#[test]
fn constant_body_telescopes_preserve_depth_and_node_budgets() -> Made<()> {
    for is_lam in [false, true] {
        for len in [2_usize, 16, 64, 512] {
            let depth_upper = u32::try_from(len.saturating_add(16)).unwrap_or(1024);
            let nodes_upper =
                u32::try_from(len.saturating_mul(8).saturating_add(128)).unwrap_or(8192);
            let mut all_res = None;
            let mut none_res = None;
            for switches in [Switches::ALL, Switches::NONE] {
                let (pr, pr_d, pr_n) = with_session(switches, BIG_LIMITS, |core, _| {
                    let build_val = |c: &mut Core<'_>| -> Res<Val> {
                        let t = build_const_telescope(c, len, is_lam)?;
                        c.open_term(t)
                    };
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let pr = measure_quote(core, val, false).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(pr.term, term);
                    assert_eq!(pr.depth_after, 0);
                    assert_eq!(pr.vars_after, 0);
                    let pr_d =
                        find_min_depth_for_quote(core, switches, false, depth_upper, &build_val)?;
                    let pr_n =
                        find_min_nodes_for_quote(core, switches, false, nodes_upper, &build_val)?;
                    Ok((pr, pr_d, pr_n))
                })?;
                let (rf, ref_d, ref_n) = with_session(switches, BIG_LIMITS, |core, _| {
                    let build_val = |c: &mut Core<'_>| -> Res<Val> {
                        let t = build_const_telescope(c, len, is_lam)?;
                        c.open_term(t)
                    };
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let rf = measure_quote(core, val, true).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(rf.term, term);
                    let ref_d =
                        find_min_depth_for_quote(core, switches, true, depth_upper, &build_val)?;
                    let ref_n =
                        find_min_nodes_for_quote(core, switches, true, nodes_upper, &build_val)?;
                    Ok((rf, ref_d, ref_n))
                })?;
                assert_eq!(pr.term, rf.term);
                assert_eq!(pr.steps, rf.steps);
                assert_eq!(pr.terms, rf.terms);
                assert_eq!(pr.cells, rf.cells);
                assert!(
                    pr_d <= ref_d,
                    "const is_lam={is_lam} len={len} {switches:?} pr_d={pr_d} ref_d={ref_d}"
                );
                assert_eq!(
                    pr_n, ref_n,
                    "const is_lam={is_lam} len={len} {switches:?} pr_n={pr_n} ref_n={ref_n}"
                );
                if switches == Switches::ALL {
                    all_res = Some((pr, pr_d, pr_n));
                } else {
                    none_res = Some((pr, pr_d, pr_n));
                }
            }
            let (all_m, all_d, all_n) = all_res.ok_or("missing ALL")?;
            let (none_m, none_d, none_n) = none_res.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
            assert!(all_d <= none_d);
            assert!(all_n <= none_n);
        }

        for len in [2_048_usize, 32_770] {
            let mut all_m = None;
            let mut none_m = None;
            for switches in [Switches::ALL, Switches::NONE] {
                let measured = with_session(switches, SMALL_DEPTH_LIMITS, |core, _| {
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let measured = measure_quote(core, val, false).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(measured.term, term);
                    assert_eq!(measured.depth_after, 0);
                    assert_eq!(measured.vars_after, 0);
                    Ok(measured)
                })?;
                if switches == Switches::ALL {
                    all_m = Some(measured);
                } else {
                    none_m = Some(measured);
                }
            }
            let all_m = all_m.ok_or("missing ALL")?;
            let none_m = none_m.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
        }
    }
    Ok(())
}
