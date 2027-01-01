use alloc::format;
use alloc::string::String;
use alloc::vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Script, Setup};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::super::value::{Reach, Shape};
use super::harness_test::{lookup_const, open_and_run, pure_let_deep_script};

fn run_astra_r1_same_heap(
    script: &Script,
    switches: Switches,
    copies: usize,
) -> Made<Result<Reach, Code>> {
    let tight = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        script,
        Setup {
            limits: tight,
            switches,
            ..Setup::PLAIN
        },
    )?;
    let mut outcome: Option<Result<Reach, Code>> = None;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight.max_steps;
            core.limits = tight;
            let (Ok((name, _)), Ok((_, subj))) =
                (lookup_const(core, "PureLetDeep"), lookup_const(core, "s0"))
            else {
                check_err = Some(String::from("lookup PureLetDeep/s0 failed"));
                return;
            };
            let Ok(ty) = core.infer(subj) else {
                check_err = Some(String::from("infer s0 failed"));
                return;
            };
            if let Err(err) = core.projected_type(name, 199, subj, ty) {
                check_err = Some(format!("proj s0.199 failed: {err:?}"));
                return;
            }
            if switches == Switches::NONE {
                assert_eq!(core.caches.proj.held(), 0);
                assert_eq!(core.heap.anchor_contexts(), 0);
            } else {
                assert!(core.caches.proj.held() > 0);
                assert!(core.heap.anchor_contexts() > 0);
            }
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..copies {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            outcome = Some(
                core.heap
                    .close(Shape::Lam, bvar_128, frame.scope())
                    .map(|v| core.heap.level(v)),
            );
        })
        .map_err(|err| format!("{err:?}"))?;
    if let Some(err) = check_err {
        return Err(err);
    }
    outcome.ok_or_else(|| String::from("missing close outcome"))
}

fn verify_anchor_promotion_boundary() -> Made<()> {
    let tight = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 200,
    };
    let mut promo_session = open_and_run(
        &Script::parse("(axiom A () Type)")?,
        Setup {
            limits: tight,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    promo_session
        .checker
        .inside(&mut promo_session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight.max_steps;
            core.limits = tight;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(b_val) = core.heap.local(1, a_val) else {
                check_err = Some(String::from("local b failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let Ok(Some(anchor_chain)) = core.heap.extend_chain(0, &[b_val]) else {
                check_err = Some(String::from("anchor [b] failed"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..199 {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow a failed: {err:?}"));
                    return;
                }
            }
            assert!(core.heap.close(Shape::Lam, bvar_128, frame.scope()).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(mut hit_frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("hit_frame failed"));
                return;
            };
            for _ in 0..129 {
                if let Err(err) = core.heap.grow(&mut hit_frame, b_val) {
                    check_err = Some(format!("grow b failed: {err:?}"));
                    return;
                }
            }
            assert_eq!(
                core.heap.close(Shape::Lam, bvar_128, hit_frame.scope()),
                Err(Fail::Nodes.into())
            );
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(anchor_scope) = core.heap.chain_scope(0, anchor_chain, 0) else {
                check_err = Some(String::from("anchor_scope failed"));
                return;
            };
            assert_eq!(core.heap.peek(&anchor_scope, 0), b_val);
            core.heap.clear();
            let Ok((_, a2)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A2 failed"));
                return;
            };
            let Ok(bvar_128_b) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128_b failed"));
                return;
            };
            let vals = vec![a2; 150];
            let Ok(Some(c150)) = core.heap.extend_chain(0, &vals) else {
                check_err = Some(String::from("extend_chain 150 failed"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 150);
            let Ok(s150) = core.heap.chain_scope(0, c150, 0) else {
                check_err = Some(String::from("chain_scope 150 failed"));
                return;
            };
            assert!(core.heap.close(Shape::Lam, bvar_128_b, &s150).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn astra_r1_pure_let_deep_does_not_starve_mandatory_close() -> Made<()> {
    let script = pure_let_deep_script()?;
    let all_ok = run_astra_r1_same_heap(&script, Switches::ALL, 19_900)?;
    let none_ok = run_astra_r1_same_heap(&script, Switches::NONE, 19_900)?;
    assert!(all_ok.is_ok(), "ALL failed at 19_900 copies: {all_ok:?}");
    assert_eq!(all_ok, none_ok);

    let all_edge = run_astra_r1_same_heap(&script, Switches::ALL, 19_999)?;
    let none_edge = run_astra_r1_same_heap(&script, Switches::NONE, 19_999)?;
    assert_eq!(all_edge, none_edge);
    assert!(
        all_edge.is_ok(),
        "ALL failed at exact max_nodes edge: {all_edge:?}"
    );

    let all_over = run_astra_r1_same_heap(&script, Switches::ALL, 20_000)?;
    let none_over = run_astra_r1_same_heap(&script, Switches::NONE, 20_000)?;
    assert_eq!(all_over, Err(Fail::Nodes.into()));
    assert_eq!(none_over, Err(Fail::Nodes.into()));

    verify_anchor_promotion_boundary()
}

#[test]
fn reach_and_capture_chain_upper_bound_and_budget() -> Made<()> {
    let script = pure_let_deep_script()?;
    let big_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 1 << 18,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits: big_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = big_limits.max_steps;
            core.limits = big_limits;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(hi) = core.heap.local(5_000, a_val) else {
                check_err = Some(String::from("high local failed"));
                return;
            };
            let Ok(lo) = core.heap.local(2, a_val) else {
                check_err = Some(String::from("low local failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let mut vars = vec![lo; 129];
            if let Some(last) = vars.last_mut() {
                *last = hi;
            }
            let Ok(Some(chain)) = core.heap.extend_chain(0, &vars) else {
                check_err = Some(String::from("extend_chain failed"));
                return;
            };
            let Ok(chain_scope) = core.heap.chain_scope(0, chain, 0) else {
                check_err = Some(String::from("chain_scope failed"));
                return;
            };
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for &v in &vars {
                if let Err(err) = core.heap.grow(&mut frame, v) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            let ref_scope = *frame.scope();
            let Ok(reach_chain) = core.heap.reach(bvar_128, &chain_scope) else {
                check_err = Some(String::from("reach chain failed"));
                return;
            };
            let Ok(reach_ref) = core.heap.reach(bvar_128, &ref_scope) else {
                check_err = Some(String::from("reach ref failed"));
                return;
            };
            assert_eq!(reach_chain, core.heap.level(hi));
            assert_eq!(reach_ref, core.heap.level(lo));
            assert!(!reach_chain.within(reach_ref));
            assert!(core.heap.capture_chain(&chain_scope, 129).is_some());
            assert!(core.heap.capture_chain(&ref_scope, 129).is_none());
            let Ok(lam_chain) = core.heap.close(Shape::Lam, bvar_128, &chain_scope) else {
                check_err = Some(String::from("close chain failed"));
                return;
            };
            let Ok(lam_ref) = core.heap.close(Shape::Lam, bvar_128, &ref_scope) else {
                check_err = Some(String::from("close ref failed"));
                return;
            };
            assert_eq!(core.heap.level(lam_chain), core.heap.level(lam_ref));
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}
