use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::Checker;
use super::super::super::fail::Code;
use super::super::super::model::script::{Made, Random, Script};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::term::Node;
use super::super::super::value::{Val, pair_key};
use super::{
    BIG_LIMITS, base_script, build_nested_dep_pair, build_pi_spine, build_pi_tower, const_term,
    eval_top, inside_ok, open_session, setup_with, without,
};
use crate::env::{Declaration, DeclarationHeader, ReducibilityHint, Safety};
use crate::expr::{ExportNode, ExprId};
use crate::level::Level;
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

fn check_tight_tower_budgets(script: &Script) -> Made<()> {
    let (min_steps, base_nodes) = {
        let mut s = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut s, |core| {
            core.reset();
            let a = const_term(core, "A")?;
            let d = const_term(core, "D")?;
            let lt = build_pi_tower(core, a, 80)?;
            let rt = build_pi_tower(core, d, 80)?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            let nodes = core.heap.size();
            core.steps = 0;
            assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
            Ok((core.steps, nodes))
        })?
    };
    let mut s_exact = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut s_exact, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.limits.max_steps = min_steps;
        core.ceiling = min_steps;
        core.steps = 0;
        let before = core.heap.vars_len();
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        assert_eq!(core.heap.vars_len(), before);
        Ok(())
    })?;
    let mut s_under = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut s_under, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.limits.max_steps = min_steps.saturating_sub(1);
        core.ceiling = core.limits.max_steps;
        core.steps = 0;
        let before = core.heap.vars_len();
        assert_eq!(core.conv(lv, rv), Err(Code::STEPS));
        assert_eq!(core.heap.vars_len(), before);
        Ok(())
    })?;
    let tight_limits = Limits {
        max_nodes: u32::try_from(base_nodes.saturating_add(16)).unwrap_or(BIG_LIMITS.max_nodes),
        ..BIG_LIMITS
    };
    let mut s_nodes = open_session(script, setup_with(Switches::ALL, tight_limits))?;
    inside_ok(&mut s_nodes, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        let before = core.heap.vars_len();
        let res = core.conv(lv, rv);
        assert_eq!(core.heap.vars_len(), before);
        assert_eq!(res, Ok(true));
        Ok(())
    })
}

fn admit_seven_decl_batch(max_steps: u64, switches: Switches) -> Result<(), String> {
    let limits = Limits {
        max_steps,
        ..BIG_LIMITS
    };
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let empty_lv = tables.intern_levels(&[]).ok_or("lv")?;
    let n_a = tables.intern_name("A").ok_or("A")?;
    let n_d = tables.intern_name("D").ok_or("D")?;
    let n_e = tables.intern_name("E").ok_or("E")?;
    let n_f = tables.intern_name("F").ok_or("F")?;
    let n_x = tables.intern_name("x").ok_or("x")?;
    let mut push = |node| tables.push_export(node).ok_or("push");
    let prop = push(ExportNode::Sort(zero))?;
    let e_a = push(ExportNode::Const(n_a, empty_lv))?;
    let e_d = push(ExportNode::Const(n_d, empty_lv))?;
    let e_e = push(ExportNode::Const(n_e, empty_lv))?;
    let e_f = push(ExportNode::Const(n_f, empty_lv))?;
    let e_x = push(ExportNode::Const(n_x, empty_lv))?;
    let e_aa = push(ExportNode::Forall(e_a, e_a))?;
    let inner_a = push(ExportNode::Forall(e_aa, e_a))?;
    let ty_x = push(ExportNode::Forall(e_a, inner_a))?;
    let ty_y = push(ExportNode::Forall(e_d, inner_a))?;
    let inner_f = push(ExportNode::Forall(e_aa, e_f))?;
    let ty_z = push(ExportNode::Forall(e_a, inner_f))?;
    let expr = |tables: &Tables, id| tables.resolve_export(id).unwrap_or(ExprId(0));
    let header = |name: &str, ty| DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    };
    let abbrev = |name: &str, ty, value| Declaration::Definition {
        header: header(name, ty),
        value,
        hints: ReducibilityHint::Abbrev,
        safety: Safety::Safe,
        all: alloc::vec![String::from(name)],
    };
    let decls = [
        Declaration::Axiom {
            header: header("A", expr(&tables, prop)),
            is_unsafe: false,
        },
        abbrev("D", expr(&tables, prop), expr(&tables, e_a)),
        abbrev("E", expr(&tables, prop), expr(&tables, e_d)),
        abbrev("F", expr(&tables, prop), expr(&tables, e_e)),
        Declaration::Axiom {
            header: header("x", expr(&tables, ty_x)),
            is_unsafe: false,
        },
        abbrev("y", expr(&tables, ty_y), expr(&tables, e_x)),
        abbrev("z", expr(&tables, ty_z), expr(&tables, e_x)),
    ];
    let policy = AxiomPolicy::custom(["A", "x"]);
    let mut checker =
        Checker::new(&mut tables, policy, limits, switches, true).map_err(|e| format!("{e:?}"))?;
    checker
        .admit(&mut tables, &decls)
        .map_err(|e| format!("{e:?}"))
}

#[test]
fn astra_seven_decl_batch_accepts_at_max_steps_18() -> Made<()> {
    admit_seven_decl_batch(18, Switches::ALL)?;
    assert!(admit_seven_decl_batch(17, Switches::ALL).is_err());
    Ok(())
}

#[test]
fn switches_none_never_shortcuts_identical_inner_pi() -> Made<()> {
    let script = base_script()?;
    let run = |switches: Switches, depth: usize| -> Made<(bool, u64)> {
        let mut session = open_session(&script, setup_with(switches, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let a = const_term(core, "A")?;
            let d = const_term(core, "D")?;
            let tail = build_pi_spine(core, a, a, depth)?;
            let &inner = tail.last().ok_or("tail")?;
            let lt = core
                .make(Node::Pi(a, inner))
                .map_err(|err| format!("{err:?}"))?;
            let rt = core
                .make(Node::Pi(d, inner))
                .map_err(|err| format!("{err:?}"))?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            core.steps = 0;
            let before = core.heap.vars_len();
            let ok = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
            assert_eq!(core.heap.vars_len(), before);
            Ok((ok, core.steps))
        })
    };
    let (tiny_all, _tiny_all_steps) = run(Switches::ALL, 1)?;
    let (tiny_none, tiny_none_steps) = run(Switches::NONE, 1)?;
    assert!(tiny_all && tiny_none);
    let (deep_all, deep_all_steps) = run(Switches::ALL, 40)?;
    let (deep_none, deep_none_steps) = run(Switches::NONE, 40)?;
    let (deep_no4, deep_no4_steps) = run(without(4), 40)?;
    assert!(deep_all && deep_none && deep_no4);
    assert!(
        deep_all_steps < deep_none_steps,
        "all={deep_all_steps} none={deep_none_steps}"
    );
    assert!(
        deep_none_steps > tiny_none_steps.saturating_add(40),
        "none unexpectedly shortcut: deep={deep_none_steps} tiny={tiny_none_steps}"
    );
    assert!(
        deep_no4_steps > deep_all_steps.saturating_add(35),
        "no4 unexpectedly shortcut: no4={deep_no4_steps} all={deep_all_steps}"
    );
    let _ = (tiny_all, tiny_none);
    Ok(())
}

#[test]
fn caches_conv_eviction_guard_preserves_sentinels_and_random_parity() -> Made<()> {
    let script = base_script()?;
    let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let sentinel_count = 131_069_usize;
        for idx in 0..sentinel_count {
            let lo = u32::try_from(idx.saturating_add(1_000_000)).map_err(|_| "lo")?;
            let hi = lo.saturating_add(1);
            core.caches.conv.set(pair_key(Val(lo), Val(hi)), 1);
        }
        assert_eq!(core.caches.conv.held(), sentinel_count);
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let l_terms = build_pi_spine(core, a, a, 2000)?;
        let r_terms = build_pi_spine(core, d, d, 2000)?;
        for (&lt, &rt) in l_terms.iter().zip(r_terms.iter()) {
            let _ = eval_top(core, lt)?;
            let _ = eval_top(core, rt)?;
        }
        let (&lt, &rt) = l_terms.last().zip(r_terms.last()).ok_or("empty")?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        let before = core.heap.vars_len();
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        assert_eq!(core.heap.vars_len(), before);
        assert_eq!(
            core.caches.conv.held(),
            sentinel_count.saturating_add(2),
            "intermediate binder entries polluted caches.conv"
        );
        for idx in 0..sentinel_count {
            let lo = u32::try_from(idx.saturating_add(1_000_000)).map_err(|_| "lo")?;
            let hi = lo.saturating_add(1);
            assert_eq!(
                core.caches.conv.get(pair_key(Val(lo), Val(hi))),
                Some(1),
                "sentinel evicted at {idx}"
            );
        }
        Ok(())
    })?;

    let mut rng = Random::new(0xC0B1_0314);
    for case in 0..24_usize {
        let depth = 4_usize.saturating_add(rng.below(90));
        let is_lam = rng.below(2) == 0;
        let mismatch = if rng.below(2) == 0 {
            None
        } else {
            Some(rng.below(depth))
        };
        let mut results = Vec::new();
        let mut steps_all = 0_u64;
        let mut steps_none = 0_u64;
        for switches in [Switches::ALL, Switches::NONE, without(4), without(7)] {
            let mut s = open_session(&script, setup_with(switches, BIG_LIMITS))?;
            let (res, steps) = inside_ok(&mut s, |core| {
                core.reset();
                let (lv, rv) = build_nested_dep_pair(core, depth, mismatch, is_lam)?;
                core.steps = 0;
                let before = core.heap.vars_len();
                let ok = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
                Ok((ok, core.steps))
            })?;
            if switches == Switches::ALL {
                steps_all = steps;
            }
            if switches == Switches::NONE {
                steps_none = steps;
            }
            results.push(res);
        }
        let expected = mismatch.is_none();
        assert!(
            results.iter().all(|&r| r == expected),
            "case={case} depth={depth} lam={is_lam} mismatch={mismatch:?} got={results:?}"
        );
        assert!(
            steps_all <= steps_none,
            "case={case}: all={steps_all} > none={steps_none}"
        );
    }
    check_tight_tower_budgets(&script)
}
