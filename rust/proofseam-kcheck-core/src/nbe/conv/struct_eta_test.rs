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
(def Alias () Type A)
(axiom P () Prop)
(axiom p () P)
(data Wrap () 1 0 0 - (-> Type Type) ((Wrap.mk 1 (! (X Type) (-> X (Wrap X)))))
 ((Wrap.rec (u) n 1 1 ((X Type) (m (-> (Wrap X) (S u))) (i (! (v X) (m (Wrap.mk X v)))))
  (! (t (Wrap X)) (m t)) ((Wrap.mk 1 (\ (v X) (i v)))))))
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
            let mut events = 0_usize;
            let res = c.conv_observed(a, b, &mut |_, len, cap, budget| {
                events = events.saturating_add(1);
                assert!(len <= cap && cap <= budget, "{len} {cap} {budget}");
            });
            assert_eq!(res, Ok(true));
            assert!(events >= count, "{events} < {count}");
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
            let mut events = 0_usize;
            let mut saw_110 = false;
            let mut peak_cap = 0_usize;
            let res = c.conv_observed(a, b, &mut |outer, len, cap, budget| {
                events = events.saturating_add(1);
                assert!(
                    len <= cap && cap <= budget && budget == max_nodes.saturating_sub(outer),
                    "outer={outer} len={len} cap={cap} budget={budget} max_nodes={max_nodes}"
                );
                if outer == held.saturating_add(25) {
                    saw_110 = true;
                }
                peak_cap = peak_cap.max(cap);
            });
            let expected = if succeeds {
                Ok(!bad)
            } else {
                Err(Code::from(Fail::Nodes))
            };
            assert_eq!(res, expected, "{switches:?} rem={remaining} bad={bad}");
            assert!(events > 0);
            if succeeds {
                assert!(
                    saw_110,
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
                assert!(peak_cap > 0);
                if remaining == 40 {
                    assert!(inner > 0 && inner <= 20, "{inner}");
                } else {
                    assert!(inner > 0 && inner <= 31, "{inner}");
                }
            } else {
                assert_eq!(c.caches.conv.get(key(a, b)), None);
                assert_eq!(peak_cap, 0);
                assert_eq!(inner, 0);
            }
            c.outer_eval_frames = 0;
            Ok(())
        })?;
    }
    Ok(())
}
