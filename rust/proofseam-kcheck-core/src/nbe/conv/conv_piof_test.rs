use alloc::vec::Vec;

use super::super::constant::Constant;
use super::super::library::Library;
use super::super::state::Switches;
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::{
    Cell, Code, Core, Fail, HEAVY, Kind, Mode, NameId, Outcome, Proof, Res, Scope, Side, Step, Val,
    binder_cache, failed_key, key,
};
use crate::limits::Limits;

type Pair = (Val, Val);

#[derive(Clone, Copy, Debug)]
enum Shape {
    Lambda,
    Alternating,
    Reduced,
    Dependent,
    DomainMismatch,
    CodomainMismatch,
}

const SHAPES: [Shape; 6] = [
    Shape::Lambda,
    Shape::Alternating,
    Shape::Reduced,
    Shape::Dependent,
    Shape::DomainMismatch,
    Shape::CodomainMismatch,
];

fn fresh<T>(switches: Switches, limits: Limits, f: impl FnOnce(&mut Core<'_>) -> Res<T>) -> Res<T> {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let setup = Limits {
        max_nodes: limits.max_nodes,
        ..Limits::DEFAULT
    };
    let mut core = Core::new(&tables, &library, setup, switches, true, None);
    f(&mut core)
}

fn capture(c: &mut Core<'_>, term: TermId, value: Val) -> Res<Val> {
    let start = c.heap.vars_len();
    let scope = c.heap.bind(&Scope::empty(), value)?;
    let result = c.eval(term, &scope);
    c.heap.truncate_vars(start);
    result
}

fn alternating(c: &mut Core<'_>, n: u32, prop: TermId, ty: TermId, reduced: bool) -> Res<Pair> {
    let outer = c.make(Node::BVar(1))?;
    let inner = c.make(Node::BVar(0))?;
    let lam = c.make(Node::Lam(prop, outer))?;
    let pi = c.make(Node::Pi(prop, outer))?;
    let identity = c.make(Node::Lam(ty, inner))?;
    let identity = c.eval(identity, &Scope::empty())?;
    let mut a = c.eval(prop, &Scope::empty())?;
    let mut b = a;
    for i in 0..n {
        a = capture(c, pi, a)?;
        b = if i.is_multiple_of(2) {
            let witness = c.heap.local(0, b)?;
            let lambda = capture(c, lam, witness)?;
            let value = c.heap.make(Cell::PiOf(lambda))?;
            if reduced {
                c.heap.apply(identity, &[value])?
            } else {
                value
            }
        } else {
            capture(c, pi, b)?
        };
    }
    Ok((a, b))
}

fn build(c: &mut Core<'_>, n: u32, shape: Shape) -> Res<Pair> {
    let zero = c.levels.zero();
    let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = c.make(Node::Sort(zero))?;
    let ty = c.make(Node::Sort(one))?;
    if matches!(shape, Shape::Alternating | Shape::Reduced) {
        return alternating(c, n, prop, ty, matches!(shape, Shape::Reduced));
    }
    let var = c.make(Node::BVar(0))?;
    let mut body = var;
    let mut goal = match shape {
        Shape::CodomainMismatch => ty,
        Shape::Dependent => c.make(Node::BVar(1))?,
        _ => prop,
    };
    for i in 0..n {
        let dom = if matches!(shape, Shape::Dependent) {
            var
        } else {
            prop
        };
        let expected = if i == 0 && matches!(shape, Shape::DomainMismatch) {
            ty
        } else {
            dom
        };
        body = c.make(Node::Lam(dom, body))?;
        goal = c.make(Node::Pi(expected, goal))?;
        if matches!(shape, Shape::Dependent) {
            body = c.make(Node::Lam(prop, body))?;
            goal = c.make(Node::Pi(prop, goal))?;
        }
    }
    let lambda = c.eval(body, &Scope::empty())?;
    let a = c.heap.make(Cell::PiOf(lambda))?;
    let b = c.eval(goal, &Scope::empty())?;
    if matches!(shape, Shape::Dependent) {
        let dom = c.domain(a)?;
        let local = c.open_with(&[a, b], dom)?;
        c.codomain(a, local)?;
        c.codomain(b, local)?;
    }
    Ok((a, b))
}

fn reference(c: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    if a == b {
        return Ok(true);
    }
    let pair = key(a, b);
    if let Some(result) = c.caches.conv.get(pair) {
        return Ok(result != 0);
    }
    let equal = c.nested(|c, _| {
        c.tick()?;
        let a = c.whnf(a, Mode::Cheap)?;
        let b = c.whnf(b, Mode::Cheap)?;
        if a == b {
            return Ok(true);
        }
        if let (Cell::Sort(l), Cell::Sort(r)) = (c.heap.cell(a), c.heap.cell(b)) {
            return c.levels_equal(l, r);
        }
        assert!(c.heap.is_pi(a) && c.heap.is_pi(b));
        c.tick()?;
        if let (Cell::Pi { term: l, .. }, Cell::Pi { term: r, .. }) =
            (c.heap.cell(a), c.heap.cell(b))
        {
            return match binder_cache::run(c, a, b, l, r)? {
                Outcome::Decided(result) => Ok(result),
                Outcome::Tail(first, second) => reference(c, first, second),
            };
        }
        let (dom, exp) = (c.domain(a)?, c.domain(b)?);
        if !c.conv(dom, exp)? {
            return Ok(false);
        }
        let local = c.open_with(&[a, b], dom)?;
        let (first, second) = (c.codomain(a, local)?, c.codomain(b, local)?);
        reference(c, first, second)
    })?;
    c.caches.conv.set(pair, u64::from(equal));
    Ok(equal)
}

fn run<T>(
    switches: Switches,
    limits: Limits,
    n: u32,
    shape: Shape,
    model: bool,
    inspect: impl FnOnce(&Core<'_>) -> T,
) -> Res<(bool, T)> {
    fresh(switches, limits, |c| {
        let (a, b) = build(c, n, shape)?;
        c.steps = 0;
        c.limits = limits;
        c.ceiling = limits.max_steps;
        let before = (c.heap.vars_len(), c.args.len(), c.trail.len());
        let result = if model {
            reference(c, a, b)
        } else {
            c.conv(a, b)
        };
        assert_eq!(before, (c.heap.vars_len(), c.args.len(), c.trail.len()));
        assert_eq!((c.depth, c.elided_depth), (0, 0));
        if result.is_err() {
            assert_eq!(c.caches.conv.get(key(a, b)), None);
        }
        Ok((result?, inspect(c)))
    })
}

fn snapshot(c: &Core<'_>) -> (u64, usize, Vec<(u64, u64)>) {
    let mut entries = Vec::new();
    let end = u32::try_from(c.heap.size()).unwrap_or_default();
    for i in 1..=end {
        for j in i..=end {
            let k = key(Val(i), Val(j));
            if let Some(result) = c.caches.conv.get(k) {
                entries.push((k, result));
            }
        }
    }
    assert_eq!(entries.len(), c.caches.conv.held());
    (c.steps, c.heap.size(), entries)
}

fn minimum(mut hi: u32, mut accepts: impl FnMut(u32) -> bool) -> u32 {
    assert!(accepts(hi));
    let mut lo = 0_u32;
    while lo < hi {
        let mid = lo.midpoint(hi);
        if accepts(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    hi
}

fn cliffs(switches: Switches, n: u32, shape: Shape, model: bool, expected: bool) -> Res<Limits> {
    let test = |limits| run(switches, limits, n, shape, model, |_| ()).map(|r| r.0);
    let cap = Limits::DEFAULT;
    let max_steps = run(switches, cap, n, shape, model, |c| c.steps)?.1;
    let max_nodes = minimum(1024, |max_nodes| {
        test(Limits { max_nodes, ..cap }) == Ok(expected)
    });
    let max_depth = minimum(128, |max_depth| {
        test(Limits { max_depth, ..cap }) == Ok(expected)
    });
    let exact = Limits {
        max_steps,
        max_depth,
        max_nodes,
    };
    assert_eq!(test(exact), Ok(expected));
    assert_eq!(
        test(Limits {
            max_steps: max_steps.saturating_sub(1),
            ..exact
        }),
        Err(Code::STEPS)
    );
    assert_eq!(
        test(Limits {
            max_nodes: max_nodes.saturating_sub(1),
            ..exact
        }),
        Err(Fail::Nodes.into())
    );
    assert_eq!(
        test(Limits {
            max_depth: max_depth.saturating_sub(1),
            ..exact
        }),
        Err(Code::DEPTH)
    );
    Ok(exact)
}

#[test]
fn recursive_model_preserves_answers_memos_and_budget_cliffs() -> Res<()> {
    for shape in SHAPES {
        let expected = !matches!(shape, Shape::DomainMismatch | Shape::CodomainMismatch);
        for n in [1, 2, 7, 16] {
            let [all, none] = [Switches::ALL, Switches::NONE].map(|switches| {
                let actual = run(switches, Limits::DEFAULT, n, shape, false, snapshot)?;
                let model = run(switches, Limits::DEFAULT, n, shape, true, snapshot)?;
                assert_eq!(actual, model, "{shape:?} {n} {switches:?}");
                assert_eq!(actual.0, expected);
                let actual = cliffs(switches, n, shape, false, expected)?;
                let model = cliffs(switches, n, shape, true, expected)?;
                assert_eq!(actual.max_steps, model.max_steps);
                assert_eq!(actual.max_nodes, model.max_nodes);
                assert!(actual.max_depth <= model.max_depth);
                Ok::<_, Code>(actual)
            });
            let (all, none) = (all?, none?);
            assert!(all.max_steps <= none.max_steps);
            assert!(all.max_nodes <= none.max_nodes);
            assert!(all.max_depth <= none.max_depth);
        }
    }
    Ok(())
}

#[test]
fn telescope_length_does_not_increase_kernel_depth() {
    for shape in [Shape::Lambda, Shape::Alternating, Shape::Reduced] {
        for switches in [Switches::ALL, Switches::NONE] {
            for n in [512, 2048, 4096, 32_765] {
                let limits = Limits {
                    max_depth: 2,
                    ..Limits::DEFAULT
                };
                let result = run(switches, limits, n, shape, false, |c| c.caches.conv.held());
                assert_eq!(
                    result,
                    Ok((
                        true,
                        if switches == Switches::ALL {
                            usize::try_from(n.min(4097)).unwrap_or_default()
                        } else {
                            0
                        }
                    )),
                    "{shape:?} {n} {switches:?}"
                );
            }
        }
    }
}

fn prefix(c: &mut Core<'_>, (a, b): Pair, level: u32) -> Res<Pair> {
    let prop = c.make(Node::Sort(c.levels.zero()))?;
    c.eval(prop, &Scope::empty())?;
    let outer = c.make(Node::BVar(1))?;
    let term = c.make(Node::Lam(prop, outer))?;
    let mut wrap = |tail| {
        let witness = c.heap.local(level, tail)?;
        let lambda = capture(c, term, witness)?;
        c.heap.make(Cell::PiOf(lambda))
    };
    Ok((wrap(a)?, wrap(b)?))
}

#[test]
fn shared_suffix_hits_survive_pending_rollback_but_not_reset() -> Res<()> {
    for (shape, expected) in [(Shape::Lambda, true), (Shape::CodomainMismatch, false)] {
        for n in [1, 9, 48] {
            fresh(Switches::ALL, Limits::DEFAULT, |c| {
                let suffix = build(c, n, shape)?;
                let (a, b) = prefix(c, suffix, 0)?;
                let (first, second) = prefix(c, suffix, 1)?;
                let (left, right) = prefix(c, suffix, 2)?;
                assert_eq!(c.conv(a, b), Ok(expected));
                let pair = key(suffix.0, suffix.1);
                assert_eq!(c.caches.conv.get(pair), Some(u64::from(expected)));
                let committed = snapshot(c).2;
                c.caches.begin_pending();
                assert_eq!(c.caches.conv.get(pair), None);
                assert_eq!(c.conv(first, second), Ok(expected));
                assert_eq!(c.caches.conv.get(pair), Some(u64::from(expected)));
                c.caches.end_pending();
                assert_eq!(snapshot(c).2, committed);
                assert_eq!(c.caches.conv.get(key(first, second)), None);
                c.ceiling = c.steps.saturating_add(1);
                assert_eq!(c.resolve(Step::Binders(second, first)), Ok(expected));
                assert_eq!(c.steps, c.ceiling);
                c.ceiling = c.steps.saturating_add(2);
                assert_eq!(c.conv(left, right), Ok(expected));
                assert_eq!(c.steps, c.ceiling);
                assert_eq!(c.conv(right, left), Ok(expected));
                c.reset();
                assert_eq!(c.caches.conv.held(), 0);
                c.ceiling = c.limits.max_steps;
                let (fresh_a, fresh_b) = build(c, n, shape)?;
                assert_eq!(c.conv(fresh_a, fresh_b), Ok(expected));
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn cyclic_codomain_charges_both_ticks_on_every_visit() -> Res<()> {
    for budget in [2_u64, 3, 16, 31, 8194] {
        let switches = Switches(Switches::ALL.0 & !(1_u32 << 8));
        fresh(switches, Limits::DEFAULT, |c| {
            let suffix = build(c, 2, Shape::Lambda)?;
            let (a, b) = prefix(c, suffix, 0)?;
            for at in [a, b] {
                let Cell::PiOf(lambda) = c.heap.cell(at) else {
                    return Err(Fail::Invalid.into());
                };
                c.caches.set(Side::Body, lambda, at);
            }
            let before = c.heap.size();
            c.steps = 0;
            c.ceiling = budget;
            c.limits.max_steps = budget;
            c.limits.max_depth = 1;
            assert_eq!(c.conv(a, b), Err(Code::STEPS));
            assert_eq!(c.steps, budget.saturating_add(1));
            assert_eq!(
                c.heap.size().saturating_sub(before),
                usize::try_from(budget >> 1).unwrap_or_default()
            );
            assert_eq!(c.caches.conv.held(), 0);
            assert_eq!(c.depth, 0);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn failed_prefixes_do_not_publish_suffixes_and_success_is_bounded() -> Res<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        for n in [33, 4097, 8192] {
            fresh(switches, Limits::DEFAULT, |c| {
                let (a, b) = build(c, n, Shape::Lambda)?;
                c.steps = 0;
                c.limits.max_steps = u64::from(n);
                c.ceiling = c.limits.max_steps;
                assert_eq!(c.conv(a, b), Err(Code::STEPS));
                assert_eq!(c.caches.conv.held(), 0);
                c.limits = Limits::DEFAULT;
                c.ceiling = c.limits.max_steps;
                assert_eq!(c.conv(a, b), Ok(true));
                let kept = if switches == Switches::ALL {
                    n.min(4097)
                } else {
                    0
                };
                assert_eq!(
                    c.caches.conv.held(),
                    usize::try_from(kept).unwrap_or_default()
                );
                Ok(())
            })?;
        }
    }
    Ok(())
}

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
            (1, 4, (14, 6), (22, 7)),
            (4, 8, (25, 12), (41, 14)),
            (100, 108, (237, 120), (453, 126)),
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
                        (enabled && budget >= threshold).then_some(HEAVY)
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
                assert_eq!(c.caches.conv.get(failed_key(left, right)), Some(HEAVY));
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
