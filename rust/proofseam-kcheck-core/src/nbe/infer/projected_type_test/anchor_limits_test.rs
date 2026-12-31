use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::model::script::{Made, Setup};
use super::super::super::state::Core;
use super::super::super::term::Node;
use super::super::super::value::{Cell, Heap, Shape, Val};
use super::harness_test::{lookup_const, open_and_run, pure_let_deep_script};
use crate::level::LevelId;

fn verify_lookup_growth_failure_case(
    core: &mut Core<'_>,
    parent: u32,
    val: Val,
    expected_size: usize,
) {
    let ctx_before = core.heap.contexts_len();
    let anchors_before = core.heap.anchor_contexts();
    let stats_before = core.heap.known_contexts_stats();
    let mut requested = None;
    assert_eq!(
        core.heap.link_anchor_with(parent, val, |size| {
            requested = Some(size);
            false
        }),
        Ok(None)
    );
    assert_eq!(requested, Some(expected_size));
    assert_eq!(core.heap.contexts_len(), ctx_before);
    assert_eq!(core.heap.anchor_contexts(), anchors_before);
    assert_eq!(core.heap.known_contexts_stats(), stats_before);
    assert!(core.heap.known_contexts_seek(parent, val).is_err());
}

#[test]
fn link_anchor_lookup_growth_failure_rolls_back_cleanly() -> Made<()> {
    let script = pure_let_deep_script()?;
    let limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = limits.max_steps;
            core.limits = limits;
            core.heap.clear();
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
            verify_lookup_growth_failure_case(core, 0, a_val, 64);

            let mut inserted = Vec::new();
            let mut parent = 0_u32;
            for step in 0..32_usize {
                let val = if step % 2 == 0 { a_val } else { b_val };
                let Ok(Some(id)) = core.heap.link_anchor_with(parent, val, |_| true) else {
                    check_err = Some(format!("link_anchor_with step={step} failed"));
                    return;
                };
                inserted.push((parent, val, id));
                parent = id;
            }
            assert_eq!(core.heap.known_contexts_stats().0, 64);
            assert_eq!(core.heap.known_contexts_stats().1, 32);
            assert_eq!(core.heap.anchor_contexts(), 32);

            verify_lookup_growth_failure_case(core, parent, a_val, 128);
            for &(p, v, id) in &inserted {
                assert_eq!(core.heap.known_contexts_seek(p, v), Ok(id));
            }

            let Ok(Some(grown_id)) = core.heap.link_anchor_with(parent, a_val, |_| true) else {
                check_err = Some(String::from("recovery link_anchor_with failed"));
                return;
            };
            assert_eq!(core.heap.known_contexts_stats().0, 128);
            assert_eq!(core.heap.known_contexts_stats().1, 33);
            assert_eq!(core.heap.known_contexts_seek(parent, a_val), Ok(grown_id));
            assert_eq!(core.heap.anchor_contexts(), 33);

            let mut vars = vec![a_val; 96];
            vars.push(b_val);
            let Ok(Some(chain)) = core.heap.extend_chain(grown_id, &vars) else {
                check_err = Some(String::from("recovery extend_chain failed"));
                return;
            };
            let Ok(scope) = core.heap.chain_scope(0, chain, 0) else {
                check_err = Some(String::from("recovery chain_scope failed"));
                return;
            };
            assert!(core.heap.close(Shape::Lam, bvar_128, &scope).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn anchor_cap_bounded_by_id_limit_and_zero_at_limit() -> Made<()> {
    let id_limit = (1_u32 << 31) - 1;
    assert_eq!(Heap::anchor_cap_for_test(id_limit), 0);
    assert_eq!(Heap::anchor_cap_for_test(u32::MAX), 0);
    assert_eq!(Heap::anchor_cap_for_test(id_limit - 1), 1);
    assert_eq!(Heap::anchor_cap_for_test(id_limit - 5), 5);
    assert_eq!(Heap::anchor_cap_for_test(20_000), 1 << 16);

    let script = pure_let_deep_script()?;
    let limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.heap.clear();
            core.heap.set_max_nodes_for_test(id_limit);
            assert_eq!(core.heap.anchor_context_cap(), 0);
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            assert_eq!(core.heap.extend_chain(0, &[a_val]), Ok(None));
            assert_eq!(core.heap.anchor_contexts(), 0);
            assert_eq!(core.heap.contexts_len(), 1);
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..129 {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            assert!(core.heap.close(Shape::Lam, bvar_128, frame.scope()).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
            assert!(core.heap.contexts_len() > 1);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)?;

    let source = super::super::super::source::Source::new(1024);
    let mut shared = Heap::new(&source, u32::MAX, true, true);
    let mut unshared = Heap::new(&source, u32::MAX, true, false);
    assert_eq!(shared.anchor_context_cap(), 0);
    assert_eq!(unshared.anchor_context_cap(), 0);
    let s_ty = shared
        .make(Cell::Sort(LevelId(0)))
        .map_err(|e| format!("{e:?}"))?;
    let u_ty = unshared
        .make(Cell::Sort(LevelId(0)))
        .map_err(|e| format!("{e:?}"))?;
    let s1 = shared.local(0, s_ty).map_err(|e| format!("{e:?}"))?;
    let s2 = shared.local(0, s_ty).map_err(|e| format!("{e:?}"))?;
    let u1 = unshared.local(0, u_ty).map_err(|e| format!("{e:?}"))?;
    let u2 = unshared.local(0, u_ty).map_err(|e| format!("{e:?}"))?;
    assert_eq!(s1, s2);
    assert_ne!(u1, u2);
    Ok(())
}
