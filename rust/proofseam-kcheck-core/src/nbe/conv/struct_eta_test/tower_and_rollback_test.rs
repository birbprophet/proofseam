use super::super::super::model::script::Made;
use super::super::super::state::Switches;
use super::super::{Code, Fail, key};
use super::{Context, Shape, Trace, build, constant, fresh, reference, run, tower};
use crate::limits::Limits;

#[test]
fn deep_towers_rebuild_and_memoize_past_the_binder_window() -> Made<()> {
    for (count, depth) in [(520, 512), (33_000, 32_768)] {
        fresh(Switches::ALL, Limits::DEFAULT.max_nodes, |c| {
            let pairs = tower(c, count, false, false)?;
            let &(a, b) = pairs.last().ok_or(Fail::Invalid)?;
            c.limits.max_depth = depth;
            let (res, stats) = super::super::seen_probe::with(None, None, || c.conv(a, b));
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
            let (res, stats) = super::super::seen_probe::with(
                Some(max_nodes),
                Some(held.saturating_add(25)),
                || c.conv(a, b),
            );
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
