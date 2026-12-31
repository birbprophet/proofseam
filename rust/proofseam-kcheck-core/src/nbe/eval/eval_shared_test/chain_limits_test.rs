use alloc::format;
use alloc::string::String;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::term::TermId;
use super::super::super::value::Scope;
use super::helpers_test::{target_far, wrapped_dag, wrapped_scope};
use super::{make_core, val_tree_eq};
use crate::limits::Limits;

fn chain_locals(core: &mut Core<'_>, ty: TermId, range: u32) -> Res<Scope> {
    let ty = core.eval(ty, &Scope::empty())?;
    let mut scope = Scope::empty();
    for i in 0..range {
        let local = core.heap.local(i, ty)?;
        scope = core.heap.deepen(&scope, local)?;
    }
    Ok(scope)
}

fn check_wrapped_cliffs(range: u32, wrappers: u32, is_proj: bool) -> Made<()> {
    let (tables, library, term, ty) = wrapped_dag(range, wrappers, is_proj)?;
    let deep = range > 512;
    let projections = if is_proj {
        wrappers.saturating_add(23)
    } else {
        0
    };
    let exact = Limits {
        max_steps: u64::from(wrappers)
            .saturating_add(70)
            .saturating_add(u64::from(is_proj)),
        max_nodes: range.saturating_add(26).saturating_add(projections),
        max_depth: 46,
    };
    let uncached = Limits {
        max_steps: u64::from(wrappers).saturating_add(25_165_822),
        ..exact
    };
    let run = |switches, limits| {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = if range > 16_384 {
            chain_locals(&mut core, ty, range).map_err(|e| format!("{e:?}"))?
        } else {
            wrapped_scope(&mut core, ty, range)?
        };
        let base = core.heap.vars_len();
        let result = core.eval(term, &scope);
        assert_eq!(
            (core.depth, core.args.len(), core.heap.vars_len()),
            (0, 0, base)
        );
        assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        if range > 16_384 {
            assert_eq!(core.caches.recall.soft_deep.slots.capacity(), 0);
            assert_eq!(core.caches.recall.soft_far.slots.capacity(), 0);
        }
        assert_eq!(target_far(&core.caches.recall, deep).buf.len(), 0);
        assert_eq!(target_far(&core.caches.recall, !deep).held(), 0);
        Ok::<_, String>((core, result))
    };
    let (all, value) = run(Switches::ALL, uncached)?;
    let (none, reference) = run(Switches::NONE, uncached)?;
    let value = value.map_err(|e| format!("{e:?}"))?;
    assert_eq!(reference, Ok(value));
    assert!(val_tree_eq(&all, value, &none, value));
    assert_eq!(all.heap.size(), none.heap.size());
    assert_eq!(all.steps, exact.max_steps);
    assert_eq!(none.steps, uncached.max_steps);
    assert!(all.steps.saturating_mul(10_000) < none.steps);
    let key_len = usize::try_from(range.saturating_sub(29)).map_err(|_| "range")?;
    let sf = target_far(&all.caches.recall, deep);
    assert!(sf.buf.capacity() <= key_len.saturating_add(1).saturating_mul(2));
    assert_eq!(target_far(&none.caches.recall, deep).held(), 0);
    assert_eq!(run(Switches::ALL, exact)?.1, Ok(value));
    assert_eq!(run(Switches::NONE, exact)?.1, Err(Code::STEPS));
    for (switches, exact) in [(Switches::ALL, exact), (Switches::NONE, uncached)] {
        for (limits, error) in [
            (
                Limits {
                    max_steps: exact.max_steps.saturating_sub(1),
                    ..exact
                },
                Fail::Steps,
            ),
            (
                Limits {
                    max_nodes: exact.max_nodes.saturating_sub(1),
                    ..exact
                },
                Fail::Nodes,
            ),
            (
                Limits {
                    max_depth: exact.max_depth.saturating_sub(1),
                    ..exact
                },
                Fail::Depth,
            ),
        ] {
            assert_eq!(run(switches, limits)?.1, Err(Code::from(error)));
        }
    }
    Ok(())
}

#[test]
fn chain_dags_match_uncached_let_16385_0_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(16_385, 0, false)
}

#[test]
fn chain_dags_match_uncached_proj_20000_80_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(20_000, 80, true)
}

#[test]
fn nested_shared_far_keys_let_512_135_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 135, false)
}

#[test]
fn nested_shared_far_keys_let_512_136_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 136, false)
}

#[test]
fn nested_shared_far_keys_let_512_137_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 137, false)
}

#[test]
fn nested_shared_far_keys_let_512_138_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 138, false)
}

#[test]
fn nested_shared_far_keys_let_512_139_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 139, false)
}

#[test]
fn nested_shared_far_keys_let_512_140_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 140, false)
}

#[test]
fn nested_shared_far_keys_let_512_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 200, false)
}

#[test]
fn nested_shared_far_keys_let_1024_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(1024, 200, false)
}

#[test]
fn nested_shared_far_keys_proj_512_135_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 135, true)
}

#[test]
fn nested_shared_far_keys_proj_512_136_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 136, true)
}

#[test]
fn nested_shared_far_keys_proj_512_137_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 137, true)
}

#[test]
fn nested_shared_far_keys_proj_512_138_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 138, true)
}

#[test]
fn nested_shared_far_keys_proj_512_139_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 139, true)
}

#[test]
fn nested_shared_far_keys_proj_512_140_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 140, true)
}

#[test]
fn nested_shared_far_keys_proj_512_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 200, true)
}

#[test]
fn nested_shared_far_keys_proj_1024_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(1024, 200, true)
}
