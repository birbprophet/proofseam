use alloc::format;
use alloc::vec::Vec;

use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::Switches;
use super::{Cell, Code, Core, Fail, Res, Step, Traits, Val, key};
use crate::env::{Declaration, InductiveFlags};
use crate::limits::Limits;

const TYPES: &str = r"
(axiom A () Type)
(axiom x () A)
(axiom y () A)
(def Alias () Type A)
(axiom P () Prop)
(axiom p () P)
(data Wrap () 1 0 0 - (-> Type Type) ((Wrap.mk 1 (! (X Type) (-> X (Wrap X)))))
 ((Wrap.rec (u) n 1 1 ((X Type) (m (-> (Wrap X) (S u))) (i (! (v X) (m (Wrap.mk X v)))))
  (! (t (Wrap X)) (m t)) ((Wrap.mk 1 (\ (v X) (i v)))))))
(data Pair () 2 0 0 - (-> Type Type Type) ((Pair.mk 2 (! (X Type) (Y Type) (-> X Y (Pair X Y)))))
 ((Pair.rec (u) n 1 1 ((X Type) (Y Type) (m (-> (Pair X Y) (S u))) (i (! (a X) (b Y) (m (Pair.mk X Y a b)))))
  (! (t (Pair X Y)) (m t)) ((Pair.mk 2 (\ (a X) (b Y) (i a b)))))))
(data Triple () 0 0 0 - Type ((Triple.mk 3 (! (a A) (b A) (c A) Triple)))
 ((Triple.rec (u) n 1 1 ((m (-> Triple (S u))) (i (! (a A) (b A) (c A) (m (Triple.mk a b c)))))
  (! (t Triple) (m t)) ((Triple.mk 3 (\ (a A) (b A) (c A) (i a b c)))))))
(data Empty () 0 0 0 - Type ((Empty.mk 0 Empty))
 ((Empty.rec (u) n 1 1 ((m (-> Empty (S u))) (i (m Empty.mk)))
  (! (t Empty) (m t)) ((Empty.mk 0 i)))))
(data Witness () 0 0 0 - Type ((Witness.mk 1 (-> P Witness)))
 ((Witness.rec (u) n 1 1 ((m (-> Witness (S u))) (i (! (v P) (m (Witness.mk v)))))
  (! (t Witness) (m t)) ((Witness.mk 1 (\ (v P) (i v)))))))
";

fn fresh<T>(
    switches: Switches,
    max_nodes: u32,
    run: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    let mut script = Script::parse(TYPES)?;
    for decl in script.items.iter_mut().flatten() {
        if let Declaration::Inductive { flags, .. } = decl {
            *flags = InductiveFlags::V320 {
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            };
        }
    }
    let setup = Setup {
        switches,
        limits: Limits {
            max_nodes,
            ..Limits::DEFAULT
        },
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let mut out = Err(Code::from(Fail::Invalid));
    session
        .checker
        .inside(&mut session.own.store, |c| {
            c.reset();
            out = run(c);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}

fn constant(c: &mut Core<'_>, name: &str) -> Res<Val> {
    let name = c.names.lookup(name).ok_or(Fail::Invalid)?;
    c.heap.make(Cell::Const { name, levels: 0 })
}

type Pair = (Val, Val);

fn tower(c: &mut Core<'_>, count: usize, bad: bool, alias: bool) -> Res<Vec<Pair>> {
    let wrap = constant(c, "Wrap")?;
    let mk = constant(c, "Wrap.mk")?;
    let name = c.names.lookup("Wrap").ok_or(Fail::Invalid)?;
    let mut ty = constant(c, "A")?;
    let mut levels = Vec::new();
    for _ in 0..count {
        levels.push(ty);
        ty = c.heap.apply(wrap, &[ty])?;
    }
    if alias {
        *levels.first_mut().ok_or(Fail::Invalid)? = constant(c, "Alias")?;
    }
    let mut fields = Vec::new();
    let mut at = c.heap.local(0, ty)?;
    for _ in 0..count {
        fields.push(at);
        at = c.projection(name, 0, at)?;
    }
    let mut arg = if bad { constant(c, "x")? } else { at };
    let mut pairs = Vec::new();
    for (level, field) in levels.into_iter().zip(fields.into_iter().rev()) {
        arg = c.heap.apply(mk, &[arg, level])?;
        pairs.push((arg, field));
    }
    Ok(pairs)
}

#[test]
fn deep_towers_rebuild_and_memoize_past_the_binder_window() -> Made<()> {
    for (count, depth) in [(520, 512), (33_000, 32_768)] {
        fresh(Switches::ALL, Limits::DEFAULT.max_nodes, |c| {
            let pairs = tower(c, count, false, false)?;
            let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
            c.limits.max_depth = depth;
            let (res, stats) = super::seen_probe::with(None, None, || c.conv(a, b));
            assert_eq!(res, Ok(true));
            assert!(!stats.budget_mismatch);
            assert!(stats.events >= count, "{} < {count}", stats.events);
            assert_eq!((c.depth, c.elided_depth), (0, 0));
            for (left, right) in pairs {
                assert_eq!(c.caches.conv.get(key(left, right)), Some(1));
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn reference_eta(c: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    let Some(ctor) = c.as_ctor(a) else {
        return Ok(false);
    };
    if !c
        .inductive(ctor.induct)
        .is_some_and(|i| i.traits.has(Traits::ETA))
    {
        return Ok(false);
    }
    let base = c.args.len();
    c.spread(a)?;
    let args: Vec<_> = c.args.drain(base..).collect();
    if args.len() != ctor.params.saturating_add(ctor.fields) {
        return Ok(false);
    }
    let ty = c.infer(a)?;
    let other = c.infer(b)?;
    if !c.conv(ty, other)? {
        return Ok(false);
    }
    for (idx, &arg) in (0_u32..).zip(args.iter().rev().skip(ctor.params)) {
        let field = c.projection(ctor.induct, idx, b)?;
        if !reference(c, arg, field)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn reference(c: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    if let Some(known) = c.known_pair(a, b) {
        return Ok(known);
    }
    let start = c.steps;
    let result = c.nested(|c, _| {
        let step = c.step(a, b)?;
        let Step::Stuck(left, right) = step else {
            return c.resolve(step);
        };
        if c.congruent(left, right)? {
            return Ok(true);
        }
        let next = c.whnf(left, super::Mode::Core)?;
        let other = c.whnf(right, super::Mode::Core)?;
        assert_eq!((left, right), (next, other));
        Ok(c.eta(left, right)?
            || c.eta(right, left)?
            || reference_eta(c, left, right)?
            || reference_eta(c, right, left)?
            || c.partial_eta(left, right)?
            || c.partial_eta(right, left)?
            || c.unit_eta(left, right)?)
    });
    c.finish_pair(a, b, start, result);
    result
}

#[derive(Clone, Copy)]
enum Shape {
    Tower(usize, bool),
    Triple(Option<u32>),
    Empty,
    Witness,
}

fn build(c: &mut Core<'_>, shape: Shape) -> Res<Pair> {
    let (name, ctor) = match shape {
        Shape::Tower(n, bad) => {
            return tower(c, n, bad, true)?
                .pop()
                .ok_or_else(|| Fail::Invalid.into());
        }
        Shape::Triple(_) => ("Triple", "Triple.mk"),
        Shape::Empty => ("Empty", "Empty.mk"),
        Shape::Witness => ("Witness", "Witness.mk"),
    };
    let ty = constant(c, name)?;
    let local = c.heap.local(0, ty)?;
    let mut a = constant(c, ctor)?;
    if let Shape::Triple(bad) = shape {
        let name = c.names.lookup(name).ok_or(Fail::Invalid)?;
        for i in 0..3 {
            let arg = if Some(i) == bad {
                constant(c, "x")?
            } else {
                c.projection(name, i, local)?
            };
            a = c.heap.apply(a, &[arg])?;
        }
    } else if matches!(shape, Shape::Witness) {
        let proof = constant(c, "p")?;
        a = c.heap.apply(a, &[proof])?;
    }
    Ok((a, local))
}

#[derive(Debug, PartialEq, Eq)]
struct Trace {
    answer: Res<Option<bool>>,
    steps: u64,
    nodes: usize,
    memo: Option<u64>,
}

#[derive(Clone, Copy)]
enum Context {
    Ordinary,
    Attempt(u64),
    Pending,
}

fn run(
    switches: Switches,
    shape: Shape,
    reversed: bool,
    context: Context,
    limits: Limits,
    model: bool,
) -> Made<Trace> {
    fresh(switches, limits.max_nodes, |c| {
        let (a, b) = build(c, shape)?;
        let (a, b) = if reversed { (b, a) } else { (a, b) };
        let check = |c: &mut Core<'_>| {
            if model {
                reference(c, a, b)
            } else {
                c.conv(a, b)
            }
        };
        c.limits = limits;
        c.ceiling = limits.max_steps;
        c.steps = 0;
        let before = (
            c.args.len(),
            c.trail.len(),
            c.heap.vars_len(),
            c.spine.len(),
        );
        let answer = match context {
            Context::Ordinary => check(c).map(Some),
            Context::Attempt(budget) => c
                .attempt(budget, |c| c.attempt(u64::MAX, check))
                .map(Option::flatten),
            Context::Pending => {
                c.caches.begin_pending();
                check(c).map(Some)
            }
        };
        let memo = c.caches.conv.get(key(a, b));
        assert_eq!(
            memo,
            answer
                .ok()
                .flatten()
                .filter(|_| switches == Switches::ALL)
                .map(u64::from)
        );
        if matches!(context, Context::Pending) {
            c.caches.end_pending();
            assert_eq!(c.caches.conv.held(), 0);
        }
        assert_eq!(
            before,
            (
                c.args.len(),
                c.trail.len(),
                c.heap.vars_len(),
                c.spine.len()
            )
        );
        assert_eq!((c.depth, c.elided_depth, c.speculating), (0, 0, false));
        Ok(Trace {
            answer,
            steps: c.steps,
            nodes: c.heap.size(),
            memo,
        })
    })
}

#[test]
fn structure_fields_match_recursive_conversion_in_both_orders() -> Made<()> {
    for (shape, expected) in [
        (Shape::Empty, true),
        (Shape::Witness, true),
        (Shape::Triple(None), true),
        (Shape::Triple(Some(0)), false),
        (Shape::Triple(Some(1)), false),
        (Shape::Triple(Some(2)), false),
        (Shape::Tower(8, true), false),
        (Shape::Tower(8, false), true),
    ] {
        for reversed in [true, false] {
            for switches in [Switches::ALL, Switches::NONE] {
                let check = |model| {
                    run(
                        switches,
                        shape,
                        reversed,
                        Context::Ordinary,
                        Limits::DEFAULT,
                        model,
                    )
                };
                let trace = check(false)?;
                assert_eq!(trace.answer, Ok(Some(expected)));
                assert_eq!(trace, check(true)?);
            }
        }
    }
    Ok(())
}

fn parity(switches: Switches, context: Context, limits: Limits) -> Made<Trace> {
    let compare = |model| {
        run(
            switches,
            Shape::Tower(16, false),
            false,
            context,
            limits,
            model,
        )
    };
    let trace = compare(false)?;
    assert_eq!(trace, compare(true)?, "{switches:?} {limits:?}");
    Ok(trace)
}

#[test]
fn attempts_and_pending_match_recursive_resource_limits_and_rollback() -> Made<()> {
    for context in [Context::Attempt(u64::MAX), Context::Pending] {
        let mut uncached = None;
        for switches in [Switches::NONE, Switches::ALL] {
            let mut first = None;
            for max_depth in 1..=64 {
                let trace = parity(
                    switches,
                    context,
                    Limits {
                        max_depth,
                        ..Limits::DEFAULT
                    },
                )?;
                if trace.answer == Ok(Some(true)) {
                    first = Some((max_depth, trace.steps, trace.nodes));
                    break;
                }
                assert_eq!(
                    trace.answer,
                    if matches!(context, Context::Pending) {
                        Err(Code::DEPTH)
                    } else {
                        Ok(None)
                    }
                );
            }
            let (depth, steps, nodes) = first.ok_or("no successful depth")?;
            if let Some((d, s, n)) = uncached {
                assert!(depth <= d && steps <= s && nodes <= n);
            } else {
                uncached = first;
            }
            for budget in [0, 1, 64, steps.saturating_sub(1), steps] {
                let trace = parity(switches, Context::Attempt(budget), Limits::DEFAULT)?;
                assert_eq!(trace.answer, Ok((budget >= steps).then_some(true)));
            }
            let limits = Limits {
                max_steps: steps.saturating_sub(1),
                ..Limits::DEFAULT
            };
            assert_eq!(parity(switches, context, limits)?.answer, Err(Code::STEPS));
        }
    }
    Ok(())
}

#[test]
fn exhausted_heap_never_commits_the_structure_pair() -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        let check = |model| {
            fresh(switches, 1024, |c| {
                let (a, b) = build(c, Shape::Witness)?;
                let ty = constant(c, "A")?;
                for level in 1..=c.limits.max_nodes {
                    if let Err(error) = c.heap.local(level, ty) {
                        assert_eq!(error, Code::from(Fail::Nodes));
                        break;
                    }
                }
                let result = if model {
                    reference(c, a, b)
                } else {
                    c.conv(a, b)
                };
                assert_eq!(result, Err(Code::from(Fail::Nodes)));
                assert_eq!(c.caches.conv.get(key(a, b)), None);
                assert_eq!((c.depth, c.elided_depth), (0, 0));
                Ok((c.steps, c.heap.size()))
            })
        };
        assert_eq!(check(false)?, check(true)?);
    }
    Ok(())
}

#[test]
fn inner_type_alignment_charges_elided_structure_depth() -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        let mut successful = false;
        for max_depth in 16..=48 {
            let limits = Limits {
                max_depth,
                ..Limits::DEFAULT
            };
            let measure = |model| {
                run(
                    switches,
                    Shape::Tower(16, false),
                    false,
                    Context::Ordinary,
                    limits,
                    model,
                )
            };
            let baseline = measure(true)?;
            let actual = measure(false)?;
            if baseline.answer == Ok(Some(true)) {
                assert_eq!(actual, baseline);
                successful = true;
            } else {
                assert_eq!(baseline.answer, Err(Code::DEPTH));
                assert!(matches!(actual.answer, Ok(Some(true)) | Err(Code::DEPTH)));
            }
        }
        assert!(successful);
    }
    Ok(())
}

#[test]
fn pending_towers_isolate_positive_and_negative_memos() -> Made<()> {
    fresh(Switches::ALL, Limits::DEFAULT.max_nodes, |c| {
        let good = tower(c, 32, false, false)?;
        let bad = tower(c, 32, true, false)?;
        let &(a, b) = good.last().ok_or(Fail::Invalid)?;
        let &(x, y) = bad.last().ok_or(Fail::Invalid)?;
        assert!(c.conv(a, b)?);
        let held = c.caches.conv.held();
        c.caches.begin_pending();
        assert_eq!(c.caches.conv.get(key(a, b)), None);
        assert!(!c.conv(x, y)?);
        for &(left, right) in &bad {
            assert_eq!(c.caches.conv.get(key(left, right)), Some(0));
        }
        c.caches.end_pending();
        assert_eq!(c.caches.conv.held(), held);
        for (left, right) in good {
            assert_eq!(c.caches.conv.get(key(left, right)), Some(1));
        }
        for (left, right) in bad {
            assert_eq!(c.caches.conv.get(key(left, right)), None);
        }
        Ok(())
    })
}

fn frame_threshold(switches: Switches, warm: bool) -> Made<usize> {
    if warm {
        return fresh(switches, Limits::DEFAULT.max_nodes, |c| {
            let pairs = tower(c, 32, false, false)?;
            let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
            assert_eq!(c.conv(a, b), Ok(true));
            c.limits.max_nodes = 1_024;
            let mut first_ok = None;
            for remaining in 0_usize..=80 {
                c.caches.conv.clear();
                let held = 1_024_usize.saturating_sub(remaining);
                c.outer_eval_frames = held;
                let res = c.conv(a, b);
                assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
                if first_ok.is_none() {
                    if res == Ok(true) {
                        first_ok = Some(remaining);
                    } else {
                        assert_eq!(res, Err(Code::from(Fail::Nodes)));
                        assert_eq!(c.caches.conv.get(key(a, b)), None);
                    }
                } else {
                    assert_eq!(res, Ok(true));
                }
            }
            c.outer_eval_frames = 0;
            first_ok.ok_or_else(|| Fail::Invalid.into())
        });
    }
    let mut first_ok = None;
    for remaining in 0_usize..=80 {
        let ok = fresh(switches, Limits::DEFAULT.max_nodes, |c| {
            let pairs = tower(c, 32, false, false)?;
            let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
            c.limits.max_nodes = 1_024;
            let held = 1_024_usize.saturating_sub(remaining);
            c.outer_eval_frames = held;
            let res = c.conv(a, b);
            assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
            if res != Ok(true) {
                assert_eq!(res, Err(Code::from(Fail::Nodes)));
                assert_eq!(c.caches.conv.get(key(a, b)), None);
            }
            c.outer_eval_frames = 0;
            Ok(res == Ok(true))
        })?;
        if first_ok.is_none() {
            if ok {
                first_ok = Some(remaining);
            }
        } else {
            assert!(ok);
        }
    }
    first_ok.ok_or_else(|| "no cold threshold".into())
}

#[test]
fn eta_frames_and_seen_respect_outer_eval_frame_budget() -> Made<()> {
    for switches in [Switches::NONE, Switches::ALL] {
        for bad in [false, true] {
            for context in [
                Context::Ordinary,
                Context::Attempt(u64::MAX),
                Context::Pending,
            ] {
                fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                    let pairs = tower(c, 32, bad, false)?;
                    let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                    assert_eq!(c.conv(a, b), Ok(!bad));
                    c.limits.max_nodes = 1_024;
                    for remaining in [0_usize, 1, 2, 4, 8, 16] {
                        c.caches.conv.clear();
                        let held = 1_024_usize.saturating_sub(remaining);
                        c.outer_eval_frames = held;
                        if matches!(context, Context::Pending) {
                            c.caches.begin_pending();
                        }
                        let answer = match context {
                            Context::Attempt(budget) => c.attempt(budget, |c| c.conv(a, b)),
                            Context::Ordinary | Context::Pending => c.conv(a, b).map(Some),
                        };
                        if matches!(context, Context::Pending) {
                            c.caches.end_pending();
                        }
                        assert_eq!(
                            answer,
                            Err(Code::from(Fail::Nodes)),
                            "{switches:?} bad={bad} rem={remaining}"
                        );
                        assert_eq!(c.caches.conv.get(key(a, b)), None);
                        assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
                    }
                    c.outer_eval_frames = 0;
                    Ok(())
                })?;
            }
        }
    }
    for warm in [true, false] {
        let need_none = frame_threshold(Switches::NONE, warm)?;
        let need_all = frame_threshold(Switches::ALL, warm)?;
        assert!(
            need_none >= 32 && need_all <= need_none,
            "warm={warm} {need_none} {need_all}"
        );
    }
    Ok(())
}

#[test]
fn tight_max_nodes_bounds_nested_seen_storage_and_restores_counters() -> Made<()> {
    for (switches, remaining, bad, succeeds) in [
        (Switches::ALL, 40_usize, false, true),
        (Switches::NONE, 40_usize, false, false),
        (Switches::ALL, 40_usize, true, true),
        (Switches::NONE, 62_usize, false, true),
        (Switches::ALL, 62_usize, false, true),
    ] {
        fresh(switches, Limits::DEFAULT.max_nodes, |c| {
            let pairs = tower(c, 32, bad, false)?;
            let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
            assert_eq!(c.conv(a, b), Ok(!bad));
            c.caches.conv.clear();
            let baseline = c.heap.size();
            c.limits.max_nodes =
                u32::try_from(baseline.max(remaining)).map_err(|_| Fail::Invalid)?;
            let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
            let held = max_nodes.saturating_sub(remaining);
            c.outer_eval_frames = held;
            let (res, stats) =
                super::seen_probe::with(Some(max_nodes), Some(held.saturating_add(25)), || {
                    c.conv(a, b)
                });
            let expected = if succeeds {
                Ok(!bad)
            } else {
                Err(Code::from(Fail::Nodes))
            };
            assert_eq!(res, expected, "{switches:?} rem={remaining} bad={bad}");
            assert!(!stats.budget_mismatch);
            assert!(stats.events > 0);
            if succeeds {
                assert!(
                    stats.saw_target,
                    "{switches:?} rem={remaining} bad={bad} held={held}"
                );
            }
            assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
            let inner = pairs
                .iter()
                .take(pairs.len().saturating_sub(1))
                .filter(|&&(left, right)| c.caches.conv.get(key(left, right)).is_some())
                .count();
            if switches == Switches::ALL && succeeds {
                assert_eq!(c.caches.conv.get(key(a, b)), Some(u64::from(!bad)));
                assert!(stats.peak_cap > 0);
                if remaining == 40 {
                    assert!(inner > 0 && inner <= 20, "{inner}");
                } else {
                    assert!(inner > 0 && inner <= 31, "{inner}");
                }
            } else {
                assert_eq!(c.caches.conv.get(key(a, b)), None);
                assert_eq!(stats.peak_cap, 0);
                assert_eq!(inner, 0);
            }
            c.outer_eval_frames = 0;
            Ok(())
        })?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
enum Nest {
    Left,
    Right,
    Mixed,
}

fn pair_tower(c: &mut Core<'_>, count: usize, nest: Nest, bad: bool) -> Res<Vec<Pair>> {
    let pair = constant(c, "Pair")?;
    let mk = constant(c, "Pair.mk")?;
    let name = c.names.lookup("Pair").ok_or(Fail::Invalid)?;
    let base = constant(c, "A")?;
    let mut ty = base;
    let mut levels = Vec::with_capacity(count);
    for i in 0..count {
        let left = match nest {
            Nest::Left => true,
            Nest::Right => false,
            Nest::Mixed => i % 2 == 0,
        };
        levels.push((ty, left));
        ty = if left {
            c.heap.apply(pair, &[base, ty])?
        } else {
            c.heap.apply(pair, &[ty, base])?
        };
    }
    let mut fields = Vec::with_capacity(count);
    let mut sibs = Vec::with_capacity(count);
    let mut at = c.heap.local(0, ty)?;
    for &(_, left) in levels.iter().rev() {
        fields.push(at);
        if left {
            sibs.push(c.projection(name, 1, at)?);
            at = c.projection(name, 0, at)?;
        } else {
            sibs.push(c.projection(name, 0, at)?);
            at = c.projection(name, 1, at)?;
        }
    }
    let mut arg = if bad { constant(c, "y")? } else { at };
    let mut pairs = Vec::with_capacity(count);
    for (((level, left), field), sib) in levels
        .into_iter()
        .zip(fields.into_iter().rev())
        .zip(sibs.into_iter().rev())
    {
        arg = if left {
            c.heap.apply(mk, &[sib, arg, base, level])?
        } else {
            c.heap.apply(mk, &[arg, sib, level, base])?
        };
        pairs.push((arg, field));
    }
    Ok(pairs)
}

#[test]
fn deep_left_right_and_mixed_pair_eta_stay_in_constant_depth() -> Made<()> {
    for (nest, count) in [
        (Nest::Left, 33_000),
        (Nest::Right, 33_000),
        (Nest::Mixed, 33_000),
    ] {
        for bad in [false, true] {
            fresh(Switches::ALL, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, count, nest, bad)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                c.limits.max_depth = 16;
                let (res, stats) = super::seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
                assert_eq!(res, Ok(!bad));
                assert!(!stats.budget_mismatch);
                assert!(stats.events >= count, "{} < {count}", stats.events);
                assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (0, 0, 0));
                assert_eq!(c.caches.conv.get(key(a, b)), Some(u64::from(!bad)));
                for (left, right) in pairs {
                    assert_eq!(c.caches.conv.get(key(left, right)), Some(u64::from(!bad)));
                }
                Ok(())
            })?;
        }
    }
    for (nest, count) in [
        (Nest::Left, 512_usize),
        (Nest::Right, 512),
        (Nest::Mixed, 512),
    ] {
        for bad in [false, true] {
            let max_depth = if matches!(nest, Nest::Left) && bad {
                count.saturating_add(16)
            } else {
                16
            };
            fresh(Switches::NONE, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, count, nest, bad)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                c.limits.max_depth = u32::try_from(max_depth).map_err(|_| Fail::Invalid)?;
                let (res, stats) = super::seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
                assert_eq!(
                    res,
                    Ok(!bad),
                    "{nest:?} bad={bad} depth={} elided={}",
                    c.depth,
                    c.elided_depth
                );
                assert!(!stats.budget_mismatch);
                assert_eq!(stats.peak_cap, 0);
                assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (0, 0, 0));
                assert_eq!(c.caches.conv.get(key(a, b)), None);
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn multi_field_mismatch_and_errors_never_commit_parent_or_visit_later_fields() -> Made<()> {
    for bad_field in [0_u32, 1, 2] {
        for switches in [Switches::ALL, Switches::NONE] {
            for context in [
                Context::Ordinary,
                Context::Attempt(u64::MAX),
                Context::Pending,
            ] {
                fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                    let (a, b) = build(c, Shape::Triple(Some(bad_field)))?;
                    let name = c.names.lookup("Triple").ok_or(Fail::Invalid)?;
                    let mut fields = Vec::new();
                    for i in 0_u32..3 {
                        let past = usize::try_from(2 - i).map_err(|_| Fail::Invalid)?;
                        let arg = c.heap.app_field(a, 3, past).ok_or(Fail::Invalid)?;
                        let proj = c.projection(name, i, b)?;
                        fields.push((arg, proj));
                    }
                    if matches!(context, Context::Pending) {
                        c.caches.begin_pending();
                    }
                    let answer = match context {
                        Context::Ordinary | Context::Pending => c.conv(a, b).map(Some),
                        Context::Attempt(budget) => c.attempt(budget, |c| c.conv(a, b)),
                    };
                    assert_eq!(answer, Ok(Some(false)));
                    if switches == Switches::ALL {
                        assert_eq!(c.caches.conv.get(key(a, b)), Some(0));
                        for (i, &(arg, proj)) in fields.iter().enumerate() {
                            let idx = u32::try_from(i).map_err(|_| Fail::Invalid)?;
                            let expected = if arg == proj {
                                None
                            } else if idx < bad_field {
                                Some(1)
                            } else if idx == bad_field {
                                Some(0)
                            } else {
                                None
                            };
                            assert_eq!(c.caches.conv.get(key(arg, proj)), expected);
                        }
                    } else {
                        assert_eq!(c.caches.conv.get(key(a, b)), None);
                    }
                    if matches!(context, Context::Pending) {
                        c.caches.end_pending();
                        assert_eq!(c.caches.conv.get(key(a, b)), None);
                    }
                    assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (0, 0, 0));
                    Ok(())
                })?;
            }
        }
    }
    for switches in [Switches::ALL, Switches::NONE] {
        fresh(switches, Limits::DEFAULT.max_nodes, |c| {
            let (a, b) = build(c, Shape::Triple(None))?;
            let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
            c.outer_eval_frames = max_nodes.saturating_sub(1);
            assert_eq!(c.conv(a, b), Ok(true));
            assert_eq!(
                (c.outer_eval_frames, c.depth, c.elided_depth),
                (max_nodes.saturating_sub(1), 0, 0)
            );
            c.outer_eval_frames = 0;
            Ok(())
        })?;
    }
    for bad in [false, true] {
        for switches in [Switches::ALL, Switches::NONE] {
            fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                let (a, b) = build(c, Shape::Triple(bad.then_some(1)))?;
                let base_steps = {
                    c.steps = 0;
                    assert_eq!(c.conv(a, b), Ok(!bad));
                    c.caches.conv.clear();
                    c.steps = 0;
                    assert_eq!(c.conv(a, b), Ok(!bad));
                    c.steps
                };
                for limit in 0..base_steps {
                    c.caches.conv.clear();
                    c.steps = 0;
                    c.limits.max_steps = limit;
                    c.ceiling = limit;
                    let res = c.conv(a, b);
                    assert_eq!(res, Err(Code::STEPS));
                    assert_eq!(c.caches.conv.get(key(a, b)), None);
                    assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (0, 0, 0));
                }
                c.limits.max_steps = Limits::DEFAULT.max_steps;
                c.ceiling = c.limits.max_steps;
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn pair_eta_cliffs_are_monotone_across_switches_and_nested_errors() -> Made<()> {
    for nest in [Nest::Left, Nest::Right, Nest::Mixed] {
        let mut uncached_steps = None;
        let mut uncached_frames = None;
        for switches in [Switches::NONE, Switches::ALL] {
            let (steps, frames) = fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, 24, nest, false)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                c.steps = 0;
                assert_eq!(c.conv(a, b), Ok(true));
                let full_steps = c.steps;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                let mut first_ok = None;
                for rem in 0_usize..=48 {
                    c.caches.conv.clear();
                    let held = max_nodes.saturating_sub(rem);
                    c.outer_eval_frames = held;
                    c.steps = 0;
                    let res = c.conv(a, b);
                    assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
                    if first_ok.is_none() {
                        if res == Ok(true) {
                            first_ok = Some(rem);
                        } else {
                            assert_eq!(res, Err(Code::from(Fail::Nodes)));
                            assert_eq!(c.caches.conv.get(key(a, b)), None);
                        }
                    } else {
                        assert_eq!(res, Ok(true));
                    }
                }
                c.outer_eval_frames = 0;
                let frames = first_ok.ok_or(Fail::Invalid)?;
                for max_depth in 1_u32..=32 {
                    c.caches.conv.clear();
                    c.caches.begin_pending();
                    c.limits.max_depth = max_depth;
                    let res = c.conv(a, b);
                    c.caches.end_pending();
                    assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (0, 0, 0));
                    if max_depth < 24 {
                        assert_eq!(res, Err(Code::DEPTH));
                    }
                }
                c.limits.max_depth = Limits::DEFAULT.max_depth;
                Ok((full_steps, frames))
            })?;
            let max_frames = match (nest, switches) {
                (Nest::Left, Switches::ALL) => 1,
                (Nest::Left, Switches::NONE) => 23,
                (Nest::Mixed, Switches::ALL) => 13,
                (Nest::Mixed, Switches::NONE) => 35,
                (Nest::Right, Switches::ALL) => 24,
                (Nest::Right, Switches::NONE) => 46,
                _ => return Err("unexpected switches".into()),
            };
            assert!(
                frames <= max_frames,
                "{nest:?} {switches:?}: {frames} > {max_frames}"
            );
            if let Some(prev_s) = uncached_steps {
                assert!(steps <= prev_s);
            } else {
                uncached_steps = Some(steps);
            }
            if let Some(prev_f) = uncached_frames {
                assert!(frames <= prev_f);
            } else {
                uncached_frames = Some(frames);
            }
        }
    }
    assert_eq!(core::mem::size_of::<super::EtaRetry>(), 12);
    assert_eq!(core::mem::size_of::<super::EtaFrame>(), 24);
    Ok(())
}

#[test]
fn pair_eta_tight_max_nodes_bounds_seen_capacity() -> Made<()> {
    for nest in [Nest::Left, Nest::Right, Nest::Mixed] {
        for (switches, bad) in [
            (Switches::ALL, false),
            (Switches::ALL, true),
            (Switches::NONE, false),
            (Switches::NONE, true),
        ] {
            let succeeds = switches == Switches::ALL || !matches!(nest, Nest::Right);
            fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, 32, nest, bad)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                assert_eq!(c.conv(a, b), Ok(!bad));
                c.caches.conv.clear();
                let baseline = c.heap.size();
                let remaining = 48_usize;
                c.limits.max_nodes =
                    u32::try_from(baseline.max(remaining)).map_err(|_| Fail::Invalid)?;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                let held = max_nodes.saturating_sub(remaining);
                c.outer_eval_frames = held;
                let (res, stats) = super::seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
                let expected = if succeeds {
                    Ok(!bad)
                } else {
                    Err(Code::from(Fail::Nodes))
                };
                assert_eq!(res, expected, "{nest:?} {switches:?} bad={bad}");
                assert!(!stats.budget_mismatch);
                assert!(stats.events > 0);
                assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
                if switches == Switches::NONE {
                    assert_eq!(stats.peak_cap, 0);
                }
                c.outer_eval_frames = 0;
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn pair_eta_hybrid_depth_to_node_spill_and_exhaustion() -> Made<()> {
    for nest in [Nest::Left, Nest::Right, Nest::Mixed] {
        for switches in [Switches::NONE, Switches::ALL] {
            for bad in [false, true] {
                let unit_depth_limited =
                    matches!(nest, Nest::Left) && switches == Switches::NONE && bad;
                fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                    let count = 48_usize;
                    let pairs = pair_tower(c, count, nest, bad)?;
                    let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                    c.limits.max_depth = 16;
                    let baseline = c.heap.size();
                    let max_nodes = u32::try_from(baseline.max(112)).map_err(|_| Fail::Invalid)?;
                    c.limits.max_nodes = max_nodes;
                    let max_nodes_usize = usize::try_from(max_nodes).map_err(|_| Fail::Invalid)?;
                    let mut first_done = None;
                    for rem in 0_usize..=112 {
                        c.caches.conv.clear();
                        let held = max_nodes_usize.saturating_sub(rem);
                        c.outer_eval_frames = held;
                        let (res, stats) =
                            super::seen_probe::with(Some(max_nodes_usize), None, || c.conv(a, b));
                        assert!(!stats.budget_mismatch);
                        assert_eq!((c.outer_eval_frames, c.depth, c.elided_depth), (held, 0, 0));
                        if switches == Switches::NONE {
                            assert_eq!(stats.peak_cap, 0);
                        }
                        let target = if unit_depth_limited {
                            Err(Code::DEPTH)
                        } else {
                            Ok(!bad)
                        };
                        if first_done.is_none() {
                            if res == target {
                                first_done = Some(rem);
                            } else {
                                assert_eq!(res, Err(Code::from(Fail::Nodes)));
                                assert_eq!(c.caches.conv.get(key(a, b)), None);
                            }
                        } else {
                            assert_eq!(res, target);
                        }
                    }
                    let threshold = first_done.ok_or(Fail::Invalid)?;
                    if matches!(nest, Nest::Left) && switches == Switches::ALL && !bad {
                        assert!(threshold > 0 && threshold < count, "{threshold}");
                    }
                    c.outer_eval_frames = 0;
                    c.limits.max_depth = Limits::DEFAULT.max_depth;
                    Ok(())
                })?;
            }
        }
    }
    Ok(())
}

#[test]
fn metered_non_final_eta_frames_never_spill_into_node_budget() -> Made<()> {
    let cases = [
        (
            Switches::ALL,
            2_usize,
            Context::Attempt(u64::MAX),
            31_u32,
            64_u32,
            Ok(Some(true)),
        ),
        (Switches::ALL, 2, Context::Pending, 63, 64, Ok(Some(true))),
        (
            Switches::NONE,
            23,
            Context::Attempt(u64::MAX),
            31,
            64,
            Ok(None),
        ),
        (
            Switches::NONE,
            23,
            Context::Attempt(u64::MAX),
            31,
            80,
            Ok(Some(true)),
        ),
        (Switches::NONE, 23, Context::Pending, 63, 64, Ok(Some(true))),
    ];
    for (switches, remaining, context, elided, max_depth, expected) in cases {
        let run_case = |model: bool| {
            fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, 24, Nest::Left, false)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                let held = max_nodes.saturating_sub(remaining);
                c.limits.max_depth = max_depth;
                c.outer_eval_frames = held;
                c.elided_depth = elided;
                let check = |c: &mut Core<'_>| {
                    if model {
                        reference(c, a, b)
                    } else {
                        c.conv(a, b)
                    }
                };
                let answer = match context {
                    Context::Attempt(budget) => c.attempt(budget, check),
                    Context::Pending => {
                        c.caches.begin_pending();
                        let res = check(c).map(Some);
                        c.caches.end_pending();
                        res
                    }
                    Context::Ordinary => Err(Code::from(Fail::Invalid)),
                };
                assert_eq!(
                    (c.outer_eval_frames, c.depth, c.elided_depth, c.speculating),
                    (held, 0, elided, false)
                );
                let expected_memo = if matches!(context, Context::Attempt(_))
                    && switches == Switches::ALL
                    && expected == Ok(Some(true))
                {
                    Some(1)
                } else {
                    None
                };
                assert_eq!(c.caches.conv.get(key(a, b)), expected_memo);
                c.outer_eval_frames = 0;
                c.elided_depth = 0;
                Ok(answer)
            })
        };
        let actual = run_case(false)?;
        let baseline = run_case(true)?;
        assert_eq!(
            actual, expected,
            "{switches:?} rem={remaining} elided={elided} max_depth={max_depth}"
        );
        assert_eq!(
            actual, baseline,
            "{switches:?} rem={remaining} elided={elided} max_depth={max_depth}"
        );
    }
    Ok(())
}

#[test]
fn metered_non_final_eta_frames_report_depth_before_nodes() -> Made<()> {
    for (switches, remaining) in [(Switches::ALL, 2_usize), (Switches::NONE, 23)] {
        for context in [Context::Attempt(u64::MAX), Context::Pending] {
            fresh(switches, Limits::DEFAULT.max_nodes, |c| {
                let pairs = pair_tower(c, 24, Nest::Left, false)?;
                let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
                let max_nodes = usize::try_from(c.limits.max_nodes).map_err(|_| Fail::Invalid)?;
                let held = max_nodes.saturating_sub(remaining);
                c.limits.max_depth = 16;
                c.outer_eval_frames = held;
                let (answer, inner) = match context {
                    Context::Attempt(budget) => {
                        let mut inner = Ok(false);
                        let outer = c.attempt(budget, |c| {
                            let res = c.conv(a, b);
                            inner = res;
                            res
                        });
                        (outer, inner)
                    }
                    Context::Pending => {
                        c.caches.begin_pending();
                        let res = c.conv(a, b);
                        c.caches.end_pending();
                        (res.map(Some), res)
                    }
                    Context::Ordinary => (Err(Code::from(Fail::Invalid)), Ok(false)),
                };
                assert_eq!(inner, Err(Code::DEPTH), "{switches:?}");
                assert_eq!(
                    answer,
                    if matches!(context, Context::Pending) {
                        Err(Code::DEPTH)
                    } else {
                        Ok(None)
                    }
                );
                assert_eq!(
                    (c.outer_eval_frames, c.depth, c.elided_depth, c.speculating),
                    (held, 0, 0, false)
                );
                assert_eq!(c.caches.conv.get(key(a, b)), None);
                c.outer_eval_frames = 0;
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn trim_seen_replaces_storage_fallibly_and_clamps_frame_bases() {
    let make_seen = || {
        (0_u64..16)
            .map(|i| {
                let v = u32::try_from(i).unwrap_or(0);
                (Val(v), Val(v.saturating_add(100)), i)
            })
            .collect::<Vec<_>>()
    };
    let make_frames = || {
        [0_u32, 3, 6, 10, 14]
            .into_iter()
            .map(|base| super::EtaFrame {
                retry: super::EtaRetry::new(Val(0), Val(1), 1, false),
                depth: (0, 0),
                base,
            })
            .collect::<Vec<_>>()
    };
    let expected = make_seen();

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::trim_seen(&mut seen, &mut frames, 6);
    assert_eq!(seen.len(), 6);
    assert!(seen.capacity() <= 6);
    assert_eq!(seen.as_slice(), expected.get(..6).unwrap_or(&[]));
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 3, 6, 6, 6]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::trim_seen(&mut seen, &mut frames, 0);
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::trim_seen_with(&mut seen, &mut frames, 8, |_, _| false);
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::trim_seen_with(&mut seen, &mut frames, 6, |buf, _| {
        buf.try_reserve_exact(14).is_ok()
    });
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );
}
