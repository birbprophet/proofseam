use super::super::super::constant::{Constant, Form};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::super::value::Scope;
use super::super::{Cell, Code, Core, Fail, HEAVY, Kind, NameId, Proof, Res, failed_key, key};
use super::{Pair, Shape, build, fresh, prefix};
use crate::limits::Limits;

fn erased(c: &mut Core<'_>, (first, second): Pair) -> Res<Pair> {
    let zero = c.levels.zero();
    let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = c.make(Node::Sort(zero))?;
    let ty = c.make(Node::Sort(one))?;
    let arrow = c.make(Node::Pi(ty, ty))?;
    let value = c.make(Node::Lam(ty, prop))?;
    let name = NameId(u32::MAX.saturating_sub(1));
    c.own.by_name.insert(name, c.own.constants.len());
    c.own.constants.push(Constant {
        params: 0,
        arity: 0,
        ty: arrow,
        kind: Kind::Definition {
            value,
            rank: u64::MAX,
            native: None,
            method: 0,
        },
        proof: Proof::Never,
        skip: 0,
        pmask: 0,
        form: Form::plain(value),
    });
    let erase = c.heap.make(Cell::Const { name, levels: 0 })?;
    Ok((
        c.heap.apply(erase, &[first])?,
        c.heap.apply(erase, &[second])?,
    ))
}

fn ordinary(c: &mut Core<'_>) -> Res<Pair> {
    let zero = c.levels.zero();
    let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = c.make(Node::Sort(zero))?;
    let ty = c.make(Node::Sort(one))?;
    let var = c.make(Node::BVar(0))?;
    let mut left = prop;
    let mut right = c.make(Node::Let(ty, prop, var))?;
    for _ in 0..4097 {
        left = c.make(Node::Pi(prop, left))?;
        right = c.make(Node::Pi(prop, right))?;
    }
    Ok((
        c.eval(left, &Scope::empty())?,
        c.eval(right, &Scope::empty())?,
    ))
}

fn prefixes(c: &mut Core<'_>, pair: Pair, count: u32) -> Res<Pair> {
    (0..count).try_fold(pair, |tail, level| prefix(c, tail, level))
}

#[test]
fn speculative_depth_preserves_erasing_fallback() -> Res<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        for (count, depth, all, none) in [
            (0, 4, (18, 9), (25, 11)),
            (0, 8, (38, 21), (53, 27)),
            (0, 12, (58, 33), (81, 43)),
            (1, 4, (14, 5), (22, 7)),
            (4, 8, (25, 8), (41, 14)),
            (100, 108, (237, 111), (453, 126)),
        ] {
            fresh(switches, Limits::DEFAULT, |c| {
                let pair = build(c, 4096, Shape::Lambda)?;
                let tail = erased(c, pair)?;
                let (left, right) = prefixes(c, tail, count)?;
                c.limits.max_depth = depth;
                c.steps = 0;
                c.limits.max_steps = match (count, switches) {
                    (0, _) => 512,
                    (_, Switches::ALL) => 256,
                    _ => 4096,
                };
                c.ceiling = c.limits.max_steps;
                let before = c.heap.size();
                assert!(c.conv(left, right)?);
                let expected = if switches == Switches::ALL { all } else { none };
                assert_eq!((c.steps, c.heap.size().saturating_sub(before)), expected);
                assert_eq!((c.depth, c.elided_depth), (0, 0));
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn speculative_failure_marks_only_expensive_comparisons() -> Res<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        for budget in [2046, 2047, 2048, 2049, 3000] {
            fresh(switches, Limits::DEFAULT, |c| {
                let args = ordinary(c)?;
                let tail = erased(c, args)?;
                let root = prefix(c, tail, 0)?;
                c.steps = 0;
                assert_eq!(c.attempt(budget, |c| c.conv(root.0, root.1)), Ok(None));
                assert_eq!(c.depth, 0);
                assert_eq!(c.steps, budget.saturating_add(1));
                let enabled = switches == Switches::ALL;
                for ((first, second), threshold) in [(root, 2047), (tail, 2049), (args, 2050)] {
                    assert_eq!(c.caches.conv.get(key(first, second)), None);
                    assert_eq!(
                        c.caches.conv.get(failed_key(first, second)),
                        (enabled && budget >= threshold).then_some(u64::from(HEAVY))
                    );
                }
                let spent = c.steps;
                c.limits.max_steps = spent.saturating_add(64);
                c.ceiling = c.limits.max_steps;
                let answer = c.conv(tail.0, tail.1);
                if enabled && budget >= 2049 {
                    assert_eq!(answer, Ok(true));
                    assert_eq!(c.steps.saturating_sub(spent), 4);
                } else {
                    assert_eq!(answer, Err(Code::STEPS));
                }
                assert_eq!(c.depth, 0);
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn speculative_failure_markers_survive_beyond_the_success_window() -> Res<()> {
    for count in [4095, 4096, 4097, 4100] {
        fresh(Switches::ALL, Limits::DEFAULT, |c| {
            let args = ordinary(c)?;
            let tail = erased(c, args)?;
            let root = prefixes(c, tail, count)?;
            c.limits.max_depth = 6000;
            c.steps = 0;
            assert_eq!(c.attempt(12_000, |c| c.conv(root.0, root.1)), Ok(None));
            assert_eq!((c.steps, c.depth, c.elided_depth), (12_001, 0, 0));
            for (left, right) in [root, tail, args] {
                assert_eq!(c.caches.conv.get(key(left, right)), None);
                assert_eq!(
                    c.caches.conv.get(failed_key(left, right)),
                    Some(u64::from(HEAVY))
                );
            }
            let spent = c.steps;
            c.limits.max_steps = spent.saturating_add(64);
            c.ceiling = c.limits.max_steps;
            assert!(c.conv(tail.0, tail.1)?);
            assert_eq!(c.steps.saturating_sub(spent), 4);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn memo_window_keeps_the_outermost_4096_continuations() -> Res<()> {
    for (n, speculative) in [4096, 4097, 4098, 4100]
        .into_iter()
        .flat_map(|n| [(n, false), (n, true)])
    {
        fresh(Switches::ALL, Limits::DEFAULT, |c| {
            let (mut left, mut right) = build(c, n, Shape::Lambda)?;
            if speculative {
                c.limits.max_depth = 6000;
                assert_eq!(c.attempt(u64::MAX, |c| c.conv(left, right)), Ok(Some(true)));
            } else {
                assert_eq!(c.conv(left, right), Ok(true));
            }
            assert_eq!((c.depth, c.elided_depth), (0, 0));
            for index in 0..n {
                let warm = index <= 4096;
                assert_eq!(c.caches.conv.get(key(left, right)), warm.then_some(1));
                c.ceiling = c.steps;
                let result = c.conv(right, left);
                assert_eq!(result, if warm { Ok(true) } else { Err(Code::BUDGET) });
                c.ceiling = c.limits.max_steps;
                let domain = c.domain(left)?;
                let local = c.open_with(&[left, right], domain)?;
                left = c.codomain(left, local)?;
                right = c.codomain(right, local)?;
            }
            assert_eq!(left, right);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn nested_attempts_restore_logical_depth_on_every_exit() -> Res<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        fresh(switches, Limits::DEFAULT, |c| {
            let deep = build(c, 32, Shape::Lambda)?;
            let shallow = build(c, 3, Shape::Alternating)?;
            c.limits.max_depth = 8;
            let result = c.attempt(u64::MAX, |c| {
                assert_eq!(c.attempt(u64::MAX, |c| c.conv(deep.0, deep.1)), Ok(None));
                assert_eq!(c.depth, 0);
                assert!(c.conv(shallow.0, shallow.1)?);
                assert_eq!(c.depth, 0);
                let result = c.conv(deep.0, deep.1);
                assert_eq!(c.depth, 0);
                result
            });
            assert_eq!(result, Ok(None));
            assert_eq!(c.depth, 0);
            c.limits.max_depth = 2;
            assert!(c.conv(deep.0, deep.1)?);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn outer_attempt_charges_elided_depth_once_and_restores_it() -> Res<()> {
    for elided in [0, 1, 6, 7, 8, u32::MAX] {
        fresh(Switches::ALL, Limits::DEFAULT, |c| {
            c.limits.max_depth = 8;
            c.nested(|c, _| {
                c.elided_depth = elided;
                let result = c.attempt(10, |c| {
                    c.tick()?;
                    let nested = c.attempt(5, |c| Ok(c.depth))?;
                    Ok((c.depth, nested))
                })?;
                if elided <= 7 {
                    let expected = elided.saturating_add(1);
                    assert_eq!(result, Some((expected, Some(expected))));
                    assert_eq!(c.steps, 1);
                    assert_eq!(c.attempt::<()>(10, |_| Err(Code::STEPS)), Err(Code::STEPS));
                } else {
                    assert_eq!(result, None);
                    assert_eq!(c.steps, 0);
                }
                assert_eq!((c.depth, c.elided_depth, c.speculating), (1, elided, false));
                assert_eq!(c.ceiling, c.limits.max_steps);
                c.elided_depth = 0;
                Ok(())
            })
        })?;
    }
    Ok(())
}
