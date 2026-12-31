use alloc::format;
use alloc::string::String;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::{Side, Switches};
use super::super::super::term::Node;
use super::super::super::value::{Cell, Shape};
use super::{
    BIG_LIMITS, base_script, build_closed_telescope, format_sort, make_const_term, open_and_run,
};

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
