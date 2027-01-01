use alloc::vec::Vec;

use super::super::super::super::fail::{Fail, Res};
use super::super::super::super::library::Library;
use super::super::super::super::recall::WarmBinders;
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::Node;
use super::super::super::super::value::{Scope, Val};
use super::super::{FvWork, SPARSE_CAP, TAG_SPARSE, WARM_WORDS};
use super::{BIG, PairSpec, build_dense_capture_pair, measure_conv, wrap_pair};
use crate::limits::Limits;

#[test]
fn over_sparse_cap_far_run_skips_safely_without_rollover_or_corruption() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let sparse_plus = u32::try_from(SPARSE_CAP.saturating_add(16)).map_err(|_| Fail::Nodes)?;
    let dense_plus = u32::try_from(SPARSE_CAP.saturating_add(1)).map_err(|_| Fail::Nodes)?;
    for (count, base_offset) in [(sparse_plus, 200_u32), (dense_plus, 16_u32)] {
        let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let build = |c: &mut Core<'_>| -> Res<(Val, Val)> {
            let zero = c.levels.zero();
            let prop = c.make(Node::Sort(zero))?;
            let mut leaf = prop;
            for idx in 0..count {
                let v = c.make(Node::BVar(idx.saturating_add(base_offset)))?;
                leaf = c.make(Node::App(leaf, v))?;
            }
            let mut tail = leaf;
            for _ in 0..16_u32 {
                tail = c.make(Node::Pi(prop, tail))?;
            }
            let mut scope = Scope::empty();
            let env_len = count.saturating_add(base_offset).saturating_add(64);
            for _ in 0..env_len {
                let dom = c.sort(zero)?;
                c.heap.extend(&mut scope, dom)?;
            }
            let left = c.make(Node::Pi(prop, tail))?;
            let b0 = c.make(Node::BVar(0))?;
            let right = c.make(Node::Pi(b0, tail))?;
            Ok((c.eval(left, &scope)?, c.eval(right, &scope)?))
        };
        let (a_w, b_w) = build(&mut core)?;
        let (a_n, b_n) = build(&mut none)?;
        core.heap.warm_binders.evictions = core.caches.recall.evictions;
        core.heap
            .warm_binders
            .words
            .resize(WARM_WORDS.saturating_sub(1), 0);
        assert_eq!(core.conv(a_w, b_w)?, none.conv(a_n, b_n)?);
        assert_eq!(
            core.heap.warm_binders.words.len(),
            WARM_WORDS.saturating_sub(1)
        );
    }
    Ok(())
}

#[test]
fn wide_capture_boundaries_match_uncached_and_keep_shared_suffixes() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for count in [128_u32, 129, 144, 256, 512, 1024, 2047, 2048] {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG, switches, true, None);
            let (prop, tail, changed) = build_dense_capture_pair(&mut core, count, 301, 0)?;
            let zero = core.levels.zero();
            let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
            let dom = core.sort(zero)?;
            let other = core.sort(one)?;
            let spec = |tag, tail, right_cap| PairSpec {
                root: 0,
                tail,
                prop,
                tag,
                step0: dom,
                filler: dom,
                left_cap: dom,
                right_cap,
                depth: count.saturating_add(298),
                lam: false,
            };
            let (a, b) = wrap_pair(&mut core, spec(0, tail, dom))?;
            assert!(core.conv(a, b)?);
            let admitted = switches == Switches::ALL && count <= 2047;
            let warm = &core.heap.warm_binders;
            let protected = warm.last_outer;
            let words = &warm.words;
            assert!(words.len() <= super::super::WARM_RUN.saturating_mul(2));
            if admitted {
                let start = if count > 128 {
                    let &[term, _, _, at, len] = warm.split_wide().1.ok_or(Fail::Invalid)?;
                    assert_eq!(term, tail.0);
                    assert_eq!(len, count.saturating_mul(2).saturating_add(2));
                    assert_ne!(protected, Some(at));
                    usize::try_from(at).map_err(|_| Fail::Nodes)?
                } else {
                    0
                };
                let words = words.get(start..).ok_or(Fail::Invalid)?;
                assert_eq!(words.get(..2), Some([TAG_SPARSE, count].as_slice()));
                let end = usize::try_from(count.saturating_mul(2).saturating_add(2))
                    .map_err(|_| Fail::Nodes)?;
                let pairs = words.get(2..end).ok_or(Fail::Invalid)?;
                assert!(
                    pairs
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .zip(301_u32..)
                        .all(|(&pair, idx)| pair == [idx, dom.0])
                );
            }
            let (a, b) = wrap_pair(&mut core, spec(1, tail, dom))?;
            let (eq, steps, nodes) = measure_conv(&mut core, a, b)?;
            assert!(eq);
            assert_eq!((steps, nodes) == (4, 0), admitted);
            if admitted {
                assert_eq!(core.heap.warm_binders.last_outer, protected);
            }
            let (a, b) = wrap_pair(&mut core, spec(2, changed, dom))?;
            let (eq, steps, _) = measure_conv(&mut core, a, b)?;
            assert!(eq);
            if count == 129 && switches == Switches::ALL {
                assert!(steps <= 8);
            }
            let saved = core.heap.warm_binders.clone();
            core.caches.begin_pending();
            let (a, b) = wrap_pair(&mut core, spec(3, tail, other))?;
            assert!(!core.conv(a, b)?);
            core.caches.end_pending();
            assert_eq!(core.heap.warm_binders, saved);
            let (a, b) = wrap_pair(&mut core, spec(4, tail, Val::NONE))?;
            assert_eq!(core.conv(a, b), Err(Fail::Loose.into()));
            core.reset();
            assert_eq!(core.heap.warm_binders, WarmBinders::default());
        }
    }
    Ok(())
}

fn cleared_suffix_run(
    core: &mut Core<'_>,
    count: u32,
    switches: Switches,
    fill: (usize, usize),
) -> Res<()> {
    let (prop, original, changed) = build_dense_capture_pair(core, count, 301, 0)?;
    let dom = core.sort(core.levels.zero())?;
    if fill != (0, 0) {
        let warm = &mut core.heap.warm_binders;
        warm.evictions = core.caches.recall.evictions;
        warm.words.resize(fill.0, 0);
        warm.slots.resize(fill.1, [0; 5]);
    }
    for (tag, tail) in [(0, original), (1, changed)] {
        let (a, b) = wrap_pair(
            core,
            PairSpec {
                root: 0,
                tail,
                prop,
                tag,
                step0: dom,
                filler: dom,
                left_cap: dom,
                right_cap: dom,
                depth: count.saturating_add(298),
                lam: false,
            },
        )?;
        assert!(core.conv(a, b)?);
        if tag == 0 {
            let warm = &core.heap.warm_binders;
            if switches == Switches::ALL {
                let start = usize::try_from(warm.last_outer.ok_or(Fail::Invalid)?)
                    .map_err(|_| Fail::Nodes)?;
                assert_eq!(
                    warm.words.get(start..start.saturating_add(2)),
                    Some([TAG_SPARSE, 128].as_slice())
                );
                assert_eq!(warm.split_wide().1.is_some(), fill == (0, 0));
                assert_eq!(warm.evictions, core.caches.recall.evictions);
            } else {
                assert_eq!(warm, &WarmBinders::default());
            }
            core.caches.recall.clear();
        }
    }
    Ok(())
}

#[test]
fn cleared_wide_prefix_preserves_shared_suffix_at_exact_limits() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for (count, all, none, nodes) in [(129_u32, 142_u64, 279_u64, 430_u32), (144, 172, 309, 445)] {
        for (switches, steps) in [(Switches::ALL, all), (Switches::NONE, none)] {
            let run = |limits: Limits, fill| {
                let mut core = Core::new(&tables, &library, limits, switches, true, None);
                cleared_suffix_run(&mut core, count, switches, fill)
            };
            let exact = Limits {
                max_steps: steps,
                max_nodes: nodes,
                max_depth: 2,
            };
            let empty = (0, 0);
            run(exact, empty)?;
            if switches == Switches::ALL {
                run(
                    exact,
                    (WARM_WORDS.saturating_sub(super::super::WARM_RUN), 0),
                )?;
                run(exact, (0, super::super::WARM_SLOTS))?;
            }
            let mut low = exact;
            low.max_steps = steps.saturating_sub(1);
            assert_eq!(run(low, empty), Err(Fail::Steps.into()));
            low = exact;
            low.max_nodes = nodes.saturating_sub(1);
            assert_eq!(run(low, empty), Err(Fail::Nodes.into()));
            low = exact;
            low.max_depth = 1;
            assert_eq!(run(low, empty), Err(Fail::Depth.into()));
        }
    }
    Ok(())
}

#[test]
fn shifted_wide_domains_match_shadowing_model_and_visit_limit() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let prop = core.make(Node::Sort(core.levels.zero()))?;
    for count in [128_u32, 129, 2047, 2048] {
        let mut body = core.make(Node::BVar(0))?;
        for idx in (1..=count).rev() {
            let var = core.make(Node::BVar(idx))?;
            body = core.make(Node::App(body, var))?;
        }
        let root = core.make(Node::Lam(prop, body))?;
        let mut work = FvWork::new();
        assert_eq!(work.collect(&core.heap.terms, root, 31), count <= 2047);
        if count > 2047 {
            assert!(work.dom_spans.is_empty());
            continue;
        }
        let visits = work.visits;
        assert!(work.collect(&core.heap.terms, root, 31));
        assert_eq!(work.visits, visits);
        assert!(
            work.active
                .iter()
                .copied()
                .eq(31..31_u32.saturating_add(count))
        );
        work.active.remove_bound(31);
        assert!(
            work.active
                .iter()
                .copied()
                .eq(32..31_u32.saturating_add(count))
        );
        let mut limited = FvWork::new();
        limited.visits = super::super::FV_VISIT_CAP
            .saturating_sub(visits)
            .saturating_add(1);
        assert!(!limited.collect(&core.heap.terms, root, 31));
        assert_eq!(limited.visits, super::super::FV_VISIT_CAP);
        assert!(limited.dom_spans.is_empty());
        assert_eq!(limited.active.len(), 0);
    }
    Ok(())
}
