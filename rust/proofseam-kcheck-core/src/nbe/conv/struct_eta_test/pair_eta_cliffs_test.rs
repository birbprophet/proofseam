use alloc::vec::Vec;

use super::super::super::model::script::Made;
use super::super::super::state::Switches;
use super::super::{Code, Fail, key, seen_probe};
use super::{Context, Nest, Shape, build, fresh, pair_tower};
use crate::limits::Limits;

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
                let (res, stats) = seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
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
                let (res, stats) = seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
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
    assert_eq!(core::mem::size_of::<super::super::EtaRetry>(), 12);
    assert_eq!(core::mem::size_of::<super::super::EtaFrame>(), 24);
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
                let (res, stats) = seen_probe::with(Some(max_nodes), None, || c.conv(a, b));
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
