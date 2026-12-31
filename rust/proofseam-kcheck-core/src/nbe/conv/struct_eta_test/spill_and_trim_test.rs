use alloc::vec::Vec;

use super::super::super::model::script::Made;
use super::super::super::state::Switches;
use super::super::{Code, Core, Fail, Val, key, seen_probe};
use super::{Context, Nest, fresh, pair_tower, reference};
use crate::limits::Limits;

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
                            seen_probe::with(Some(max_nodes_usize), None, || c.conv(a, b));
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
            .map(|base| super::super::EtaFrame {
                retry: super::super::EtaRetry::new(Val(0), Val(1), 1, false),
                depth: (0, 0),
                base,
            })
            .collect::<Vec<_>>()
    };
    let expected = make_seen();

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::super::trim_seen(&mut seen, &mut frames, 6);
    assert_eq!(seen.len(), 6);
    assert!(seen.capacity() <= 6);
    assert_eq!(seen.as_slice(), expected.get(..6).unwrap_or(&[]));
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 3, 6, 6, 6]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::super::trim_seen(&mut seen, &mut frames, 0);
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::super::trim_seen_with(&mut seen, &mut frames, 8, |_, _| false);
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );

    let mut seen = make_seen();
    let mut frames = make_frames();
    super::super::trim_seen_with(&mut seen, &mut frames, 6, |buf, _| {
        buf.try_reserve_exact(14).is_ok()
    });
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.capacity(), 0);
    assert_eq!(
        frames.iter().map(|frame| frame.base).collect::<Vec<_>>(),
        [0, 0, 0, 0, 0]
    );
}
