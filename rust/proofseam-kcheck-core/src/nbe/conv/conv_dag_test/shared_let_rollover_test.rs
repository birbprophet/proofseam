use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::recall::{Key, WarmBinders};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use super::BIG_LIMITS;
use crate::limits::Limits;

fn compare_tail(core: &mut Core<'_>, tail: TermId, dom: Val, capture: Val, right: u32) -> Res<u64> {
    let mut scope = Scope::empty();
    for _ in 0..right {
        core.heap.extend(&mut scope, dom)?;
    }
    core.heap.extend(&mut scope, capture)?;
    let mut close = |index| {
        let var = core.make(Node::BVar(index))?;
        let pi = core.make(Node::Pi(var, tail))?;
        core.eval(pi, &scope)
    };
    let (a, b) = (close(1)?, close(right)?);
    assert_ne!(a, b);
    let start = core.steps;
    assert!(core.conv(a, b)?);
    Ok(core.steps.saturating_sub(start))
}

fn recalled_local(core: &mut Core<'_>, term: TermId, local: Val) -> Res<Val> {
    let scope = core.heap.bind(&Scope::empty(), local)?;
    let mut key = Key::EMPTY;
    core.heap.key(term, &scope, &mut key)?;
    Ok(core.caches.recall.find_soft(&key))
}

#[derive(Clone, Copy)]
enum LetTrace {
    ChangeLevel,
    Rollback,
    Evict { pending: bool, repeat: bool },
}

fn displace_local(
    core: &mut Core<'_>,
    term: TermId,
    ty: Val,
    local: Val,
    pending: bool,
) -> Res<()> {
    let mut key = Key::EMPTY;
    let scope = core.heap.bind(&Scope::empty(), local)?;
    core.heap.key(term, &scope, &mut key)?;
    let mask = (1_u32 << 14).wrapping_sub(1);
    let home = key.hash & mask;
    for level in 1..=1 << 16 {
        let other = core.heap.local(level, ty)?;
        if other == local {
            continue;
        }
        let scope = core.heap.bind(&Scope::empty(), other)?;
        core.heap.key(term, &scope, &mut key)?;
        if key.hash & mask != home {
            continue;
        }
        if pending {
            core.caches.begin_pending();
        }
        let generation = core.caches.recall.evictions;
        assert_eq!(core.eval(term, &scope)?, other);
        assert_ne!(core.caches.recall.evictions, generation);
        assert_eq!(recalled_local(core, term, local)?, Val::NONE);
        if pending {
            core.caches.end_pending();
            assert_eq!(recalled_local(core, term, other)?, Val::NONE);
        }
        assert_eq!(recalled_local(core, term, local)?, Val::NONE);
        return Ok(());
    }
    Err(Fail::Invalid.into())
}

fn shared_let_trace(limits: Limits, trace: LetTrace) -> Res<(u64, u64)> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let sort = core.make(Node::Sort(two))?;
    let var = core.make(Node::BVar(0))?;
    let outer = core.make(Node::BVar(4))?;
    let annotation = core.make(Node::Let(sort, ty, var))?;
    let d = core.make(Node::Let(annotation, var, var))?;
    let inner = core.make(Node::Pi(d, outer))?;
    let shared = core.make(Node::Pi(ty, inner))?;
    let u = core.make(Node::Pi(prop, shared))?;
    let v = core.make(Node::Pi(ty, shared))?;
    let prop_val = core.sort(zero)?;
    let type_val = core.sort(one)?;
    if matches!(trace, LetTrace::Rollback) {
        core.caches.begin_pending();
    }
    let first = compare_tail(&mut core, u, prop_val, prop_val, 2)?;
    let local = core.open_with(&[], type_val)?;
    assert_eq!(recalled_local(&mut core, d, local)?, local);
    if matches!(trace, LetTrace::Rollback) {
        core.caches.end_pending();
        assert_eq!(core.heap.warm_binders, WarmBinders::default());
        assert_eq!(recalled_local(&mut core, d, local)?, Val::NONE);
    }
    if let LetTrace::Evict { pending, repeat } = trace {
        displace_local(&mut core, d, type_val, local, pending)?;
        if repeat {
            assert_eq!(compare_tail(&mut core, u, prop_val, prop_val, 3)?, 3);
        }
    }
    let dom = if matches!(trace, LetTrace::ChangeLevel) {
        local
    } else {
        prop_val
    };
    let second = compare_tail(&mut core, v, dom, prop_val, 2)?;
    let target = core.open_with(&[dom], type_val)?;
    assert_eq!(recalled_local(&mut core, d, target)?, target);
    let scope = core.heap.bind(&Scope::empty(), target)?;
    let mut nested = |term| {
        let domain = core.make(Node::Pi(term, prop))?;
        let pi = core.make(Node::Pi(domain, prop))?;
        core.eval(pi, &scope)
    };
    let (left, right) = (nested(d)?, nested(var)?);
    assert!(core.conv(left, right)?);
    Ok((first, second))
}

fn check_one_slot_trace(
    run: impl Fn(Limits) -> Res<(u64, u64)>,
    (steps, nodes, depth): (u64, u32, u32),
    cost: (u64, u64),
) {
    for max_steps in steps.saturating_sub(3)..=steps.saturating_add(3) {
        let result = run(Limits {
            max_steps,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_steps < steps {
                Err(Code::STEPS)
            } else {
                Ok(cost)
            }
        );
    }
    for max_nodes in nodes.saturating_sub(3)..=nodes.saturating_add(3) {
        let result = run(Limits {
            max_nodes,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_nodes < nodes {
                Err(Fail::Nodes.into())
            } else {
                Ok(cost)
            }
        );
    }
    for max_depth in 0..=depth.saturating_add(3) {
        let result = run(Limits {
            max_depth,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_depth < depth {
                Err(Code::DEPTH)
            } else {
                Ok(cost)
            }
        );
    }
}

#[test]
fn shared_let_warmup_matches_one_slot_across_levels_and_rollback() {
    for trace in [LetTrace::ChangeLevel, LetTrace::Rollback] {
        check_one_slot_trace(
            |limits| shared_let_trace(limits, trace),
            (33, 21, 2),
            (10, 8),
        );
    }
}

#[test]
fn shared_let_evictions_match_one_slot_across_pending_and_committed_collisions() {
    for pending in [false, true] {
        for repeat in [false, true] {
            for max_depth in 2..=3 {
                let limits = Limits {
                    max_depth,
                    ..BIG_LIMITS
                };
                let trace = LetTrace::Evict { pending, repeat };
                assert_eq!(shared_let_trace(limits, trace), Ok((10, 8)));
            }
        }
    }
}

fn open_pair(core: &mut Core<'_>) -> Res<(TermId, Val)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut tail = core.make(Node::BVar(6))?;
    for _ in 0..5 {
        tail = core.make(Node::Pi(prop, tail))?;
    }
    Ok((tail, core.eval(prop, &Scope::empty())?))
}

fn rollover_trace(limits: Limits, used: usize) -> Res<(u64, u64)> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    core.heap.warm_binders.evictions = core.caches.recall.evictions;
    core.heap.warm_binders.words.resize(used, 0);
    let first = compare_tail(&mut core, tail, dom, dom, 2)?;
    let second = compare_tail(&mut core, tail, dom, dom, 3)?;
    let limit = super::super::binder_cache::WARM_WORDS;
    let start = if used == limit { 0 } else { used };
    assert_eq!(
        core.heap.warm_binders.words.len(),
        start.saturating_add(2).min(limit)
    );
    Ok((first, second))
}

#[test]
fn outer_tail_matches_one_slot_across_pool_rollover() {
    let limit = super::super::binder_cache::WARM_WORDS;
    let threshold = limit.saturating_sub(1 << 9);
    for used in [
        threshold.saturating_sub(1),
        threshold,
        threshold.saturating_add(1),
        limit.saturating_sub(2),
        limit.saturating_sub(1),
        limit,
    ] {
        check_one_slot_trace(|limits| rollover_trace(limits, used), (16, 13, 1), (8, 3));
    }
}

#[test]
fn committed_outer_hits_survive_growth_and_pending_misses() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    let mut level = core.levels.zero();
    let mut captures = Vec::new();
    for _ in 0..10 {
        let capture = core.sort(level)?;
        captures.push(capture);
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 2)?, 8);
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 3)?, 3);
        level = core.levels.succ(level).ok_or(Fail::Nodes)?;
    }
    assert_eq!(core.heap.warm_binders.slots.len(), 1 << 15);
    let before = core.heap.warm_binders.clone();
    let fresh = core.sort(level)?;
    core.caches.begin_pending();
    for &capture in captures.iter().skip(1).take(7) {
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 4)?, 3);
    }
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 4)?, 8);
    core.caches.end_pending();
    assert_eq!(core.heap.warm_binders, before);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 4)?, 8);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 5)?, 3);
    let previous = captures.get(1).copied().ok_or(Fail::Invalid)?;
    assert_eq!(compare_tail(&mut core, tail, dom, previous, 5)?, 3);
    core.caches.recall.clear();
    assert_eq!(compare_tail(&mut core, tail, dom, previous, 6)?, 3);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 6)?, 8);
    Ok(())
}

#[test]
fn mismatched_erased_captures_never_roll_over_a_full_pool() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    assert_eq!(compare_tail(&mut core, tail, dom, dom, 2)?, 8);
    let limit = super::super::binder_cache::WARM_WORDS;
    core.heap.warm_binders.words.resize(limit, 0);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let other = core.sort(one)?;
    let prop = core.make(Node::Sort(zero))?;
    let var = core.make(Node::BVar(2))?;
    let erased = core.make(Node::Let(var, prop, prop))?;
    let inner = core.make(Node::Pi(prop, erased))?;
    let term = core.make(Node::Pi(prop, inner))?;
    let mut close = |value| {
        let scope = core.heap.bind(&Scope::empty(), value)?;
        core.eval(term, &scope)
    };
    let (a, b) = (close(dom)?, close(other)?);
    assert_ne!(a, b);
    assert!(core.conv(a, b)?);
    assert_eq!(core.heap.warm_binders.words.len(), limit);
    assert_eq!(compare_tail(&mut core, tail, dom, dom, 3)?, 3);
    Ok(())
}
