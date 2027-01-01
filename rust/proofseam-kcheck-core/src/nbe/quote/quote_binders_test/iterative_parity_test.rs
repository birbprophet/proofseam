use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, Reach, Val};
use super::super::super::words::Word;
use super::super::{BinderView, LocalIndex};
use super::reference_model_test::{abstract_at_ref, abstracted_with_ref};
use super::{
    BIG_LIMITS, Measure, Rng, SMALL_DEPTH_LIMITS, assert_step_cliff, build_deep_pi_term,
    build_mixed_telescope, find_min_depth_for_quote, find_min_nodes_for_quote, measure_quote,
    with_session, without_quote_cache,
};
use crate::level::NameId;
use crate::limits::Limits;

fn build_deep_abstract_dag(
    core: &mut Core<'_>,
    vec_name: NameId,
    depth: usize,
) -> Made<(TermId, Vec<u32>, Reach)> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let mut locals = Vec::with_capacity(4);
    let mut min_level = Reach::VOID;
    for _ in 0..4_usize {
        let var = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let Node::FVar { id, level } = core.node(var) else {
            return Err(String::from("expected fvar"));
        };
        locals.push(id);
        min_level = min_level.either(level);
    }
    let fvar0 = core
        .local_term(Val(*locals.first().ok_or("missing local")?))
        .map_err(|e| format!("{e:?}"))?;
    let fvar3 = core
        .local_term(Val(*locals.last().ok_or("missing local")?))
        .map_err(|e| format!("{e:?}"))?;
    let mut term = core.app(fvar0, fvar3).map_err(|e| format!("{e:?}"))?;
    for idx in 0..depth {
        let branch = idx & 3;
        term = match branch {
            0 => core.make(Node::Pi(nat, term)),
            1 => core.make(Node::Lam(fvar0, term)),
            2 => core.make(Node::Let(nat, fvar3, term)),
            _ => {
                let proj = core.make(Node::Proj {
                    name: vec_name,
                    idx: 0,
                    value: term,
                });
                match proj {
                    Ok(p) => core.app(vec_const, p),
                    Err(e) => Err(e),
                }
            }
        }
        .map_err(|e| format!("{e:?}"))?;
    }
    Ok((term, locals, min_level))
}

fn measure_mixed_case(
    switches: Switches,
    seed_rng: Rng,
    len: usize,
    include_let: bool,
    use_ref: bool,
) -> Made<(Measure, u32, u32)> {
    let depth_upper = u32::try_from(len.saturating_add(16)).unwrap_or(64);
    let nodes_upper = u32::try_from(len.saturating_mul(16).saturating_add(256)).unwrap_or(4096);
    with_session(switches, BIG_LIMITS, |core, vec_name| {
        let build_val = |c: &mut Core<'_>| -> Res<Val> {
            let mut r = seed_rng;
            let term = build_mixed_telescope(c, vec_name, &mut r, len, include_let)?;
            c.open_term(term)
        };
        let mut r1 = seed_rng;
        let term = build_mixed_telescope(core, vec_name, &mut r1, len, include_let)
            .map_err(|e| format!("{e:?}"))?;
        let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
        let m = measure_quote(core, val, use_ref).map_err(|e| format!("{e:?}"))?;
        if !include_let {
            assert_eq!(m.term, term, "len={len} let={include_let} {switches:?}");
        }
        assert_eq!(m.depth_after, 0);
        assert_eq!(m.vars_after, 0);
        if !use_ref {
            if switches.has(7) {
                assert_eq!(m.cached, Val(m.term.0));
            } else {
                assert_eq!(m.cached, Val::NONE);
            }
        }
        let min_d = find_min_depth_for_quote(core, switches, use_ref, depth_upper, &build_val)?;
        let min_n = find_min_nodes_for_quote(core, switches, use_ref, nodes_upper, &build_val)?;
        if !use_ref {
            assert_step_cliff(core, val, m.steps, |c| {
                build_val(c).map_err(|e| format!("{e:?}"))
            })?;
        }
        Ok((m, min_d, min_n))
    })
}

#[test]
fn iterative_quote_and_abstract_match_recursive_reference_and_cliffs() -> Made<()> {
    let mut rng = Rng::new(0x277e_76c3_953a_cbf9);
    for len in [1_usize, 2, 15, 16, 17, 32, 48] {
        for include_let in [false, true] {
            let seed_rng = rng;
            let mut pr_all = None;
            let mut pr_none = None;
            for switches in [Switches::ALL, Switches::NONE, without_quote_cache()] {
                let (pr, pr_d, pr_n) =
                    measure_mixed_case(switches, seed_rng, len, include_let, false)?;
                let (rf, ref_d, ref_n) =
                    measure_mixed_case(switches, seed_rng, len, include_let, true)?;
                assert_eq!(pr.term, rf.term);
                assert_eq!(
                    pr.steps, rf.steps,
                    "steps len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert_eq!(
                    pr.terms, rf.terms,
                    "terms len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert_eq!(
                    pr.cells, rf.cells,
                    "cells len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert!(
                    pr_d <= ref_d,
                    "depth len={len} let={include_let} {switches:?} pr_d={pr_d} ref_d={ref_d}"
                );
                assert_eq!(
                    pr_n, ref_n,
                    "nodes len={len} let={include_let} {switches:?} pr_n={pr_n} ref_n={ref_n}"
                );
                if switches == Switches::ALL {
                    pr_all = Some((pr, pr_d, pr_n, ref_n));
                } else if switches == Switches::NONE {
                    pr_none = Some((pr, pr_d, pr_n, ref_n));
                }
            }
            let _ = rng.next_u32();
            let (all_m, all_d, all_n, all_ref_n) = pr_all.ok_or("missing ALL")?;
            let (none_m, none_d, none_n, none_ref_n) = pr_none.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
            assert!(all_d <= none_d);
            if all_ref_n <= none_ref_n {
                assert!(
                    all_n <= none_n,
                    "len={len} let={include_let} all_n={all_n} none_n={none_n}"
                );
            } else {
                assert_eq!(len, 48);
                assert!(include_let);
                assert_eq!(all_n, all_ref_n);
                assert_eq!(none_n, none_ref_n);
            }
        }
    }
    Ok(())
}

#[test]
fn iterative_quote_handles_piof_pending_rollback_reset_and_cycles() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let mut lam_term = nat;
        for _ in 0..24_usize {
            lam_term = core
                .make(Node::Lam(nat, lam_term))
                .map_err(|e| format!("{e:?}"))?;
        }
        let lam_val = core.open_term(lam_term).map_err(|e| format!("{e:?}"))?;
        let pi_of = core
            .heap
            .make(Cell::PiOf(lam_val))
            .map_err(|e| format!("{e:?}"))?;
        let pr_res = measure_quote(core, pi_of, false).map_err(|e| format!("{e:?}"))?;
        core.reset();
        let nat2 = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let mut lam_term2 = nat2;
        for _ in 0..24_usize {
            lam_term2 = core
                .make(Node::Lam(nat2, lam_term2))
                .map_err(|e| format!("{e:?}"))?;
        }
        let lam_val2 = core.open_term(lam_term2).map_err(|e| format!("{e:?}"))?;
        let pi_of2 = core
            .heap
            .make(Cell::PiOf(lam_val2))
            .map_err(|e| format!("{e:?}"))?;
        let rf_res = measure_quote(core, pi_of2, true).map_err(|e| format!("{e:?}"))?;
        assert_eq!(pr_res.term, rf_res.term);
        assert_eq!(pr_res.steps, rf_res.steps);
        assert_eq!(pr_res.terms, rf_res.terms);
        assert_eq!(pr_res.cells, rf_res.cells);

        core.reset();
        let deep = build_deep_pi_term(core, vec_name, 32).map_err(|e| format!("{e:?}"))?;
        let deep_val = core.open_term(deep).map_err(|e| format!("{e:?}"))?;
        core.caches.begin_pending();
        let pending_quoted = core.quote(deep_val);
        assert_eq!(pending_quoted, Ok(deep));
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val(deep.0));
        core.caches.end_pending();
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val::NONE);

        let warmed = core.quote(deep_val);
        assert_eq!(warmed, Ok(deep));
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val(deep.0));
        let steps_before = core.steps;
        assert_eq!(core.quote(deep_val), Ok(deep));
        assert_eq!(core.steps, steps_before);
        core.reset();
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val::NONE);
        assert_eq!(core.quote_map.held(), 0);

        let err_term = build_deep_pi_term(core, vec_name, 64).map_err(|e| format!("{e:?}"))?;
        let err_val = core.open_term(err_term).map_err(|e| format!("{e:?}"))?;
        let vars_before = core.heap.vars_len();
        let cap = core.steps.saturating_add(5);
        core.limits = Limits {
            max_steps: cap,
            ..BIG_LIMITS
        };
        core.ceiling = cap;
        let exhausted = core.quote(err_val);
        assert_eq!(exhausted, Err(Code::STEPS));
        assert_eq!(core.depth, 0);
        assert_eq!(core.heap.vars_len(), vars_before);
        assert_eq!(core.caches.get(Side::Quote, err_val), Val::NONE);
        Ok(())
    })
}

#[test]
fn iterative_abstract_matches_reference_with_outer_view_and_overflow() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let a = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let b = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let c = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let (
            Node::FVar { id: aid, level: al },
            Node::FVar { id: bid, level: bl },
            Node::FVar { id: cid, level: cl },
        ) = (core.node(a), core.node(b), core.node(c))
        else {
            return Err(String::from("expected fvar"));
        };
        let outer = [aid];
        let locals = [bid, cid];
        let min_level = al.either(bl).either(cl);
        let pair_ab = core.app(a, b).map_err(|e| format!("{e:?}"))?;
        let dag = core.app(pair_ab, pair_ab).map_err(|e| format!("{e:?}"))?;
        let with_proj = core
            .make(Node::Proj {
                name: vec_name,
                idx: 0,
                value: dag,
            })
            .map_err(|e| format!("{e:?}"))?;
        let with_let = core
            .make(Node::Let(nat, c, with_proj))
            .map_err(|e| format!("{e:?}"))?;
        let with_pi = core
            .make(Node::Pi(with_proj, with_let))
            .map_err(|e| format!("{e:?}"))?;
        let root = core.app(vec_const, with_pi).map_err(|e| format!("{e:?}"))?;
        let view = BinderView {
            locals: &locals,
            min_level,
            lookup: None,
            outer: Some((&outer, None)),
        };
        let before_pr = core.steps;
        let pr = core.abstracted_with(root, view);
        let pr_steps = core.steps.saturating_sub(before_pr);
        let before_rf = core.steps;
        let rf = abstracted_with_ref(core, root, view);
        let rf_steps = core.steps.saturating_sub(before_rf);
        assert_eq!(pr, rf);
        assert_eq!(pr_steps, rf_steps);
        assert_eq!(core.depth, 0);

        let closed = core.app(vec_const, nat).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.abstracted_with(closed, view), Ok(closed));

        let ovf_pr = core.abstract_at(root, view, u32::MAX);
        let ovf_rf = abstract_at_ref(core, root, view, u32::MAX);
        assert_eq!(ovf_pr, ovf_rf);
        assert_eq!(ovf_pr, Err(Fail::Nodes.into()));
        assert_eq!(core.depth, 0);

        let (deep_term, deep_locals, deep_min) = build_deep_abstract_dag(core, vec_name, 32_770)?;
        let lookup = LocalIndex::build(&deep_locals).map_err(|e| format!("{e:?}"))?;
        let deep_view = BinderView::local(&deep_locals, deep_min, lookup.as_ref());
        core.limits = SMALL_DEPTH_LIMITS;
        core.depth = 0;
        let abstracted = core.abstracted_with(deep_term, deep_view);
        assert!(abstracted.is_ok(), "deep abstract failed: {abstracted:?}");
        assert_eq!(core.depth, 0);
        assert_ne!(abstracted, Ok(deep_term));
        Ok(())
    })
}

#[test]
fn tampered_abstraction_shift_is_rejected_against_reference() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let Node::FVar { id, level } = core.node(x) else {
            return Err(String::from("expected fvar"));
        };
        let body = core.app(vec_const, x).map_err(|e| format!("{e:?}"))?;
        let wrapped = core
            .make(Node::Pi(nat, body))
            .map_err(|e| format!("{e:?}"))?;
        let ids = [id];
        let view = BinderView::local(&ids, level, None);
        let expected = abstracted_with_ref(core, wrapped, view).map_err(|e| format!("{e:?}"))?;
        let actual = core
            .abstracted_with(wrapped, view)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(actual, expected);
        let wrong_bvar = core.make(Node::BVar(0)).map_err(|e| format!("{e:?}"))?;
        let wrong_body = core
            .app(vec_const, wrong_bvar)
            .map_err(|e| format!("{e:?}"))?;
        let tampered = core
            .make(Node::Pi(nat, wrong_body))
            .map_err(|e| format!("{e:?}"))?;
        assert_ne!(actual, tampered);
        Ok(())
    })
}
