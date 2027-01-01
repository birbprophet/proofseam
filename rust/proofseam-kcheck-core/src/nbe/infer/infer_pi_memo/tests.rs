use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{
    Fail, FarEntry, FarKey, Hints, InferPiCache, LevelId, Missed, NEAR_VARS, Node, Probe, Res, Val,
    cache_far, index, probe_far, try_filled_box_with,
};
use crate::nbe::library::Library;
use crate::nbe::model::script::LIMITS;
use crate::nbe::state::Core;
use crate::nbe::value::Shape;
use crate::nbe::{Switches, Tables};

fn baseline_staging(words: &[u32]) -> usize {
    let mut staged = Vec::new();
    for chunk in words.chunks(14) {
        staged.extend_from_slice(chunk);
    }
    staged.capacity()
}

#[test]
fn far_storage_fits_the_original_chunk_envelope() -> Res<()> {
    assert!(size_of::<Option<FarEntry>>() <= size_of::<(Box<[u32]>, [u32; 3], bool)>());
    assert_eq!(size_of::<Hints>(), size_of::<[u16; 2]>());
    let tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    for range in 32_usize..=4096 {
        let len = range.saturating_sub(27);
        let words = try_filled_box_with(len, 1, |v, n| v.try_reserve_exact(n).is_ok())
            .ok_or(Fail::Nodes)?;
        let key = FarKey {
            target: Val(1),
            chain: u32::from(range > 128),
            words,
        };
        let baseline = 1536_usize
            .saturating_add(baseline_staging(&key.words))
            .saturating_add(len);
        core.caches.infer_pi = InferPiCache::new();
        cache_far(&mut core, &key, 0, LevelId(1));
        let cache = &core.caches.infer_pi;
        assert_eq!(cache.held(), 1);
        assert!(cache.size() <= baseline, "range {range}");
        if range == 135 {
            assert!(cache.size() <= 1756);
        }
        if range == 4096 {
            assert!(cache.size() <= 12773);
        }
    }
    Ok(())
}

#[test]
fn colliding_hints_keep_exact_keys_and_fixed_storage() -> Res<()> {
    let tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    for len in [108, 4069] {
        core.caches.infer_pi = InferPiCache::new();
        let words = try_filled_box_with(len, 1, |v, n| v.try_reserve_exact(n).is_ok())
            .ok_or(Fail::Nodes)?;
        let mut key = FarKey {
            target: Val::NONE,
            chain: 1,
            words,
        };
        let base = 512_usize.saturating_add(baseline_staging(&key.words));
        cache_far(&mut core, &key, 0, LevelId(0));
        assert_eq!(core.caches.infer_pi.size(), base.saturating_add(len));
        core.caches.infer_pi.clear();
        let fixed = base.saturating_add(1024);
        core.caches.begin_pending();
        key.target = Val(1);
        cache_far(&mut core, &key, 0, LevelId(1));
        assert_eq!(core.caches.infer_pi.size(), fixed.saturating_add(len));
        assert_eq!(
            core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
            Some(LevelId(1))
        );
        core.caches.end_pending();
        assert_eq!(core.caches.infer_pi.size(), fixed);
        assert_eq!(
            core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
            None
        );
        for pass in 0..=2_u32 {
            if pass == 1 {
                core.caches.begin_pending();
            }
            for hash in 0..512_u32 {
                let id = pass.wrapping_mul(512).wrapping_add(hash).wrapping_add(2);
                key.target = Val(id);
                *key.words.get_mut(2).ok_or(Fail::Invalid)? = id;
                cache_far(&mut core, &key, hash, LevelId(id));
                let cache = &core.caches.infer_pi;
                let expected = if pass == 0 {
                    index(hash).saturating_add(1)
                } else {
                    512
                };
                assert_eq!(cache.held(), expected);
                assert_eq!(
                    cache.size(),
                    fixed.saturating_add(expected.saturating_mul(len))
                );
            }
            if pass == 1 {
                core.caches.end_pending();
            }
            let cache = &core.caches.infer_pi;
            let mut hits = 0_usize;
            for hash in 0..512_u32 {
                let id = if pass == 2 { 1026 } else { 2_u32 }.wrapping_add(hash);
                *key.words.get_mut(2).ok_or(Fail::Invalid)? = id;
                let prefix = key.words.get(..4).ok_or(Fail::Invalid)?;
                let hint = cache.far.find_chain(1, prefix, len);
                hits = hits.saturating_add(usize::from(hint.is_some()));
                assert_eq!(
                    hint.or_else(|| cache.far.find_slice(hash, &key.words)),
                    Some(LevelId(id))
                );
            }
            assert!((1..=8).contains(&hits));
            if pass == 2 {
                core.caches.infer_pi.far.stage_parent(&key, LevelId(1));
                assert!(core.caches.infer_pi.far.parent().is_none());
            }
        }
        core.reset();
        assert_eq!(core.caches.infer_pi.held(), 0);
        assert_eq!(core.caches.infer_pi.size(), fixed);
        assert_eq!(
            core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
            None
        );
    }
    Ok(())
}

#[test]
fn chain_probes_match_exact_capture_sequences() -> Res<()> {
    let tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for range in [129_u32, 4096] {
        let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let zero = core.levels.zero();
        let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        let low = core.sort(zero)?;
        let high = core.sort(one)?;
        let domain = core.make(Node::BVar(0))?;
        let body = core.make(Node::BVar(range))?;
        let term = core.make(Node::Pi(domain, body))?;
        let _ = core.make(Node::Pi(term, term))?;
        let info = *core.heap.terms.get(term);
        let mut model = BTreeMap::new();
        for extra in [false, true] {
            for changed in [range, 1, 29, 30, 0, 31, 64, range.saturating_sub(1), 1] {
                let mut scope = core.heap.scope(0)?;
                if extra {
                    scope = core.heap.deepen(&scope, high)?;
                }
                for idx in (0..range).rev() {
                    scope = core
                        .heap
                        .deepen(&scope, if idx == changed { high } else { low })?;
                }
                let target = core.heap.close(Shape::Pi, term, &scope)?;
                let frame = core.heap.opened(target)?;
                let values: Vec<_> = [0, 30]
                    .into_iter()
                    .chain(NEAR_VARS..range)
                    .map(|idx| core.heap.peek(&frame, idx))
                    .collect();
                let mut missed = Missed::new();
                let result = probe_far(
                    (&core.heap, &core.caches.infer_pi),
                    target,
                    term,
                    &info,
                    &frame,
                    core.heap.level(target).word(),
                    &mut missed,
                );
                match model.get(&values) {
                    Some(&level) => assert!(
                        matches!(result, Probe::Hit(got) if got == level),
                        "{range} {extra} {changed} {info:?}"
                    ),
                    None => assert!(matches!(result, Probe::Miss(_))),
                }
                if !extra && matches!(changed, 1 | 29) {
                    assert_eq!(missed.buf.capacity(), 0);
                }
                let sort = core.infer_pi(target)?;
                let level = core.heap.cell_sort(sort).ok_or(Fail::Invalid)?;
                assert_eq!(*model.entry(values).or_insert(level), level);
                assert_eq!(core.caches.infer_pi.held(), model.len());
                if changed == range {
                    let mut shadow = frame;
                    for count in 0..=32 {
                        let chain = core.heap.far_chain(&shadow, range);
                        assert_eq!(chain.is_some(), count <= NEAR_VARS);
                        if let Some(chain) = chain {
                            let expected =
                                (NEAR_VARS..range).map(|idx| core.heap.peek(&shadow, idx));
                            assert!(
                                core.heap
                                    .chain_values(chain)
                                    .take(expected.len())
                                    .eq(expected)
                            );
                        }
                        core.heap.extend(&mut shadow, high)?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn higher_order_publication_preserves_residents_and_observes_nested_inline_work() -> Res<()> {
    let tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for warm in [false, true] {
        for mixed in [false, true] {
            let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
            let zero = core.levels.zero();
            let prop = core.sort(zero)?;
            let s = core.make(Node::Sort(zero))?;
            let far = core.make(Node::BVar(134))?;
            let body = core.make(Node::BVar(135))?;
            let leaf = core.make(Node::Pi(far, body))?;
            let inline = core.make(Node::Pi(s, s))?;
            let nested = core.make(Node::Pi(inline, body))?;
            let domain = if mixed { nested } else { leaf };
            let parent = core.make(Node::Pi(domain, s))?;
            for term in [leaf, inline, nested, parent] {
                let _ = core.make(Node::Pi(term, term))?;
            }
            let mut scope = core.heap.scope(0)?;
            for _ in 0..135 {
                scope = core.heap.deepen(&scope, prop)?;
            }
            let seed = core.heap.close(Shape::Pi, leaf, &scope)?;
            let sort = core.infer_pi(seed)?;
            let size = core.caches.infer_pi.size();
            let pi = core.heap.close(Shape::Pi, parent, &scope)?;
            if warm {
                let inner = core.heap.close(Shape::Pi, domain, &scope)?;
                assert_eq!(core.infer(inner)?, sort);
            }
            core.caches.begin_pending();
            assert_eq!(core.infer_pi(pi)?, sort);
            assert!(core.caches.infer_pi.far.parent().is_none());
            core.caches.end_pending();
            assert_eq!(core.infer_pi(pi)?, sort);
            let cache = &core.caches.infer_pi;
            assert_eq!(cache.far.parent().is_some(), !mixed);
            assert_eq!(cache.far.slots.iter().flatten().count(), 1);
            if !mixed {
                assert_eq!(cache.size(), size);
                let before = core.steps;
                assert_eq!(core.infer_pi(pi)?, sort);
                assert_eq!(core.steps, before);
            }
            let before = core.steps;
            assert_eq!(core.infer_pi(seed)?, sort);
            assert_eq!(core.steps, before);
            core.reset();
            assert_eq!(core.caches.infer_pi.held(), 0);
        }
    }
    Ok(())
}

#[test]
fn fallible_box_helpers_skip_on_oom_and_wrong_capacity() {
    let src = [3_u32, 1, 4, 1, 5];
    assert!(super::try_boxed_slice_with(&src, |_, _| false).is_none());
    assert!(
        super::try_boxed_slice_with(&src, |out, len| {
            out.try_reserve_exact(len.saturating_add(8)).is_ok()
        })
        .is_none()
    );
    let ok = super::try_boxed_slice_with(&src, |out, len| out.try_reserve_exact(len).is_ok());
    assert_eq!(ok.as_deref(), Some(src.as_slice()));

    assert!(super::try_filled_box_with(7, 1, |_, _| false).is_none());
    assert!(
        super::try_filled_box_with(7, 1, |out, len| {
            out.try_reserve_exact(len.saturating_add(5)).is_ok()
        })
        .is_none()
    );
    let filled = super::try_filled_box_with(7, 1, |out, len| out.try_reserve_exact(len).is_ok());
    assert_eq!(filled.as_deref(), Some([1_u32; 7].as_slice()));
}

#[test]
fn infer_pi_grow_oom_preserves_pending_entries_and_noted() {
    use super::{CACHE_START, Key};

    let make_key = |id: u32| {
        let mut key = Key::EMPTY;
        key.used = 1;
        key.hash = id;
        key.words[0] = id;
        key
    };

    let mut empty = InferPiCache::new();
    let first = make_key(0);
    assert!(!empty.store_with(
        &first,
        LevelId(0),
        true,
        |buf, n| buf.try_reserve_exact(n).is_ok(),
        |_, _| false,
    ));
    assert_eq!(
        (empty.entries.len(), empty.stored, empty.noted.len()),
        (0, 0, 0)
    );

    let mut cache = InferPiCache::new();
    let cap = u32::try_from(CACHE_START).unwrap_or(0);
    for id in 0..cap {
        cache.store(&make_key(id), LevelId(id), true);
    }
    assert_eq!(cache.entries.len(), CACHE_START);
    assert_eq!(cache.stored, CACHE_START);
    assert_eq!(cache.noted.len(), CACHE_START);

    let extra = make_key(cap);
    assert!(!cache.store_with(
        &extra,
        LevelId(cap),
        true,
        |_, _| false,
        |buf, n| buf.try_reserve(n).is_ok(),
    ));
    assert_eq!(cache.entries.len(), CACHE_START);
    assert_eq!(cache.stored, CACHE_START);
    assert_eq!(cache.noted.len(), CACHE_START);
    assert_eq!(cache.find(&extra), None);
    for id in 0..cap {
        assert_eq!(cache.find(&make_key(id)), Some(LevelId(id)));
    }

    cache.store(&extra, LevelId(cap), true);
    assert_eq!(cache.entries.len(), CACHE_START.saturating_mul(2));
    assert_eq!(cache.stored, 1);
    assert_eq!(cache.noted.len(), 1);
    assert_eq!(cache.find(&extra), Some(LevelId(cap)));
}
