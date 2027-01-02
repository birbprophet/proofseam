use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::recall::Key;
use super::super::super::source::Source;
use super::super::super::table::{index, split};
use super::super::super::term::Node;
use super::super::{
    Cell, DEEP, FLAT_APP_LIMIT, Heap, NEAR, Reach, SHORT_APP, Scope, Shape, UNOPENED, Val,
    hash_app_n,
};
use super::{NODES, applied, captured, check_reads, filled, joined_level, sizes, step};
use crate::level::{LevelArena, LevelId, NameId};

#[test]
fn paired_deepening_bounds_reach_and_preserves_frame_isolation() -> Result<(), Code> {
    let levels = LevelArena::new();
    for outer_count in [0_u32, 1, 7, 35, 135] {
        for outer_way in [0_u32, 1] {
            for closed_env in [true, false] {
                let source = Source::new(NODES);
                let mut heap = Heap::new(&source, NODES, true, true);
                let (mut scope, mut scope_view) = filled(&mut heap, outer_count, outer_way)?;
                let outer_last = outer_count.saturating_sub(1);
                let seed_uses: &[u32] = if closed_env || outer_count == 0 {
                    &[]
                } else {
                    &[outer_last]
                };
                let seed_term = applied(&mut heap, &levels, seed_uses)?;
                let closure = heap.close(Shape::Pi, seed_term, &scope)?;
                let mut frame = heap.opened(closure)?;
                let mut frame_view: Vec<Val> = if closed_env || outer_count == 0 {
                    Vec::new()
                } else {
                    (0..outer_count)
                        .map(|idx| {
                            if captured(&[outer_last], idx) {
                                scope_view
                                    .get(usize::try_from(idx).unwrap_or(0))
                                    .copied()
                                    .unwrap_or(Val::NONE)
                            } else {
                                Val::NONE
                            }
                        })
                        .collect()
                };
                for step in 0..145_u32 {
                    let value = if step & 7 == 3 {
                        Val::NONE
                    } else {
                        let lvl = if step & 1 == 0 {
                            step.saturating_mul(3)
                        } else {
                            500_u32.saturating_sub(step)
                        };
                        heap.local(lvl, Val::NONE)?
                    };
                    scope = heap.deepen_pair(&scope, &mut frame, value)?;
                    scope_view.insert(0, value);
                    frame_view.insert(0, value);
                    if matches!(step, 0 | 30 | 31 | 32 | 127 | 128 | 129 | 144) {
                        let uses = [0_u32, step];
                        let term = applied(&mut heap, &levels, &uses)?;
                        for (own, view) in [(&frame, &frame_view), (&scope, &scope_view)] {
                            let least = joined_level(&heap, view, &uses);
                            assert!(least.within(heap.reach(term, own)?));
                        }
                        if step >= DEEP && closed_env {
                            let all_frame = frame_view
                                .iter()
                                .filter(|&&v| v != Val::NONE)
                                .map(|&v| heap.level(v))
                                .fold(Reach::EMPTY, Reach::max);
                            assert_eq!(heap.reach(term, &frame)?, all_frame);
                        }
                        let closed_frame = heap.close(Shape::Thunk, term, &frame)?;
                        check_reads(&mut heap, &uses, closed_frame, &frame_view)?;
                        if closed_env && outer_count > 0 {
                            let opened_again = heap.opened(closed_frame)?;
                            assert_eq!(
                                heap.lookup(&opened_again, step.saturating_add(1)),
                                Err(Fail::Loose.into())
                            );
                        }
                    }
                }
                let stale = Scope {
                    epoch: UNOPENED,
                    count: 1,
                    ..frame
                };
                let before = sizes(&heap);
                assert_eq!(
                    heap.deepen_pair(&scope, &mut stale.clone(), Val::NONE)
                        .err(),
                    Some(Fail::Invalid.into())
                );
                assert_eq!(sizes(&heap), before);
            }
        }
    }
    Ok(())
}

#[test]
fn intern_app_arity_and_apply_more_match_reference_model() -> Result<(), Code> {
    use alloc::collections::BTreeMap;

    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let mut model: BTreeMap<(u32, Vec<u32>), Val> = BTreeMap::new();
    let mut heads = Vec::new();
    for i in 0..8_u32 {
        heads.push(heap.make(Cell::Sort(LevelId(i)))?);
    }
    let first_head = heads.first().copied().ok_or(Fail::Invalid)?;
    let mut atoms = Vec::new();
    for i in 0..24_u32 {
        atoms.push(heap.local(i, first_head)?);
    }
    let mut rng = 0x1234_5678_9abc_def0_u64;
    let mut next = |bound: usize| -> usize {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        usize::try_from(rng % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    };
    for step in 0..2_000_u32 {
        let func = heads.get(next(heads.len())).copied().ok_or(Fail::Invalid)?;
        let arity = match next(12) {
            0 => 0,
            1..=3 => 1,
            4..=6 => 2,
            7 => 3,
            8 => 5,
            9 => 17,
            10 => 64,
            _ => 73,
        };
        let mut args = Vec::with_capacity(arity);
        for _ in 0..arity {
            args.push(atoms.get(next(atoms.len())).copied().ok_or(Fail::Invalid)?);
        }
        let direct = heap.apply(func, &args)?;
        if arity == 0 {
            assert_eq!(direct, func);
            continue;
        }
        let key = (func.0, args.iter().map(|v| v.0).collect::<Vec<_>>());
        match model.get(&key).copied() {
            Some(prev) => assert_eq!(direct, prev, "step {step} arity {arity}"),
            None => {
                model.insert(key, direct);
            }
        }
        assert_eq!(heap.head(direct), func);
        let mut collected = Vec::new();
        heap.extend_args(direct, &mut collected)?;
        assert_eq!(collected.as_slice(), args.as_slice());
        assert_eq!(heap.app_arity(direct), args.len());
        if arity <= FLAT_APP_LIMIT {
            assert_eq!(heap.args(direct), args.as_slice());
        } else {
            assert!(matches!(heap.cell(direct), Cell::AppStep { .. }));
        }
        let expected_level = args
            .iter()
            .fold(heap.level(func), |acc, &v| acc.max(heap.level(v)));
        assert_eq!(heap.level(direct), expected_level);

        if let &[single] = args.as_slice() {
            assert_eq!(heap.app(func, single)?, direct);
        } else {
            let split = 1 + next(arity - 1);
            let (front, back) = args.split_at(split);
            let partial = heap.apply(func, back)?;
            let chained = if let &[single] = front {
                heap.app(partial, single)?
            } else {
                heap.apply(partial, front)?
            };
            assert_eq!(chained, direct, "apply_more mismatch at step {step}");
            assert_eq!(heap.prefix(direct, back.len())?, partial);
        }
    }

    let mut tight = Heap::new(&source, 8, true, true);
    let h = tight.make(Cell::Sort(LevelId(0)))?;
    let a = tight.local(1, h)?;
    let b = tight.local(2, h)?;
    let c = tight.local(3, h)?;
    let _ = tight.apply(h, &[a, b, c, a, b, c, a, b])?;
    let before = (tight.slots.len(), tight.args.len(), tight.tables_size());
    assert_eq!(tight.app(h, a), Err(Fail::Nodes.into()));
    assert_eq!(tight.apply(h, &[a, b]), Err(Fail::Nodes.into()));
    assert_eq!(tight.apply(h, &[a, b, c, b]), Err(Fail::Nodes.into()));
    assert_eq!(
        (tight.slots.len(), tight.args.len(), tight.tables_size()),
        before
    );
    Ok(())
}

fn colliding<const N: usize>(head: Val, values: &[Val]) -> Vec<[[Val; N]; 2]> {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut seen: BTreeMap<u32, [Val; N]> = BTreeMap::new();
    let mut found = Vec::new();
    for _ in 0..1 << 18 {
        let args = core::array::from_fn(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let at = index(split(state).0) & values.len().wrapping_sub(1);
            values.get(at).copied().unwrap_or(head)
        });
        if let Some(other) = seen.insert(hash_app_n(head, &args), args)
            && other != args
        {
            found.push([other, args]);
        }
    }
    found
}

fn keep_apart<const N: usize>(heap: &mut Heap<'_>, values: &[Val]) -> Result<(), Code> {
    let &function = values.first().ok_or(Fail::Invalid)?;
    let collisions = colliding::<N>(function, values);
    assert!(!collisions.is_empty(), "no collision at arity {N}");
    for both in collisions {
        let mut made = Vec::new();
        for args in both {
            let mut padded = [function; SHORT_APP];
            for (slot, arg) in padded.iter_mut().zip(args) {
                *slot = arg;
            }
            let value = heap.apply_short(function, &padded, N)?;
            assert_eq!(heap.args(value), args);
            assert_eq!(heap.apply(function, &args)?, value);
            made.push(value);
        }
        assert_ne!(made.first(), made.last(), "{both:?}");
    }
    Ok(())
}

#[test]
fn spines_with_equal_hashes_stay_apart_at_every_short_arity() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let values = (0..1 << 10)
        .map(|level| heap.make(Cell::Sort(LevelId(level))))
        .collect::<Result<Vec<_>, _>>()?;
    keep_apart::<3>(&mut heap, &values)?;
    keep_apart::<4>(&mut heap, &values)?;
    keep_apart::<5>(&mut heap, &values)?;
    keep_apart::<6>(&mut heap, &values)?;
    keep_apart::<7>(&mut heap, &values)
}

#[test]
fn full_heap_slots_refuse_app_arities_atomically() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut slot_tight = Heap::new(&source, 6, true, true);
    let sh = slot_tight.make(Cell::Sort(LevelId(0)))?;
    let sa = slot_tight.local(1, sh)?;
    let sb = slot_tight.local(2, sh)?;
    let sc = slot_tight.local(3, sh)?;
    let _ = slot_tight.app(sh, sa)?;
    let sbefore = (
        slot_tight.slots.len(),
        slot_tight.args.len(),
        slot_tight.tables_size(),
    );
    assert_eq!(slot_tight.app(sh, sb), Err(Fail::Nodes.into()));
    assert_eq!(slot_tight.apply(sh, &[sb, sc]), Err(Fail::Nodes.into()));
    assert_eq!(slot_tight.apply(sh, &[sb, sc, sa]), Err(Fail::Nodes.into()));
    assert_eq!(
        (
            slot_tight.slots.len(),
            slot_tight.args.len(),
            slot_tight.tables_size()
        ),
        sbefore
    );
    Ok(())
}

#[test]
fn key_and_close_agree_across_empty_near_sparse_far_and_deep_scopes() -> Result<(), Code> {
    let levels = LevelArena::new();
    for way in 0..5_u32 {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let (mut scope, _) = filled(&mut heap, 160, way)?;
        let mut sparse = Scope::empty();
        for idx in 0..40_u32 {
            let val = if idx & 3 == 1 {
                Val::NONE
            } else {
                heap.local(idx.saturating_add(500), Val::NONE)?
            };
            sparse = step(&mut heap, &sparse, val, way, idx)?;
        }
        let closed_empty = applied(&mut heap, &levels, &[])?;
        let closed_empty_val = heap.close(Shape::Thunk, closed_empty, &scope)?;
        assert_eq!(
            heap.close(Shape::Thunk, closed_empty, &sparse)?,
            closed_empty_val
        );
        let mut k1 = Key::EMPTY;
        heap.key(closed_empty, &scope, &mut k1)?;
        assert_eq!(k1.used, 2);
        assert_eq!(k1.cell, Val::NONE);

        for vars_list in [
            &[0_u32][..],
            &[0, 5, 19],
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
            &[0, 31],
            &[0, 15, 32],
            &[0, 127],
            &[0, 128, 155],
        ] {
            let term = applied(&mut heap, &levels, vars_list)?;
            let mut k_a = Key::EMPTY;
            let mut k_b = Key::EMPTY;
            heap.key(term, &scope, &mut k_a)?;
            heap.key(term, &scope, &mut k_b)?;
            assert_eq!(k_a.used, k_b.used);
            assert_eq!(k_a.hash, k_b.hash);
            assert_eq!(k_a.cell, k_b.cell);
            assert_eq!(k_a.words, k_b.words);
            let expects_fallback = vars_list.len() > 14 || vars_list.iter().any(|&v| v >= NEAR);
            if expects_fallback {
                assert_eq!(k_a.used, 0);
                let closed = heap.close(Shape::Thunk, term, &scope)?;
                assert_eq!(k_a.cell, closed);
            } else {
                assert_eq!(k_a.used, vars_list.len().saturating_add(2));
                assert_eq!(k_a.cell, Val::NONE);
            }
        }

        let outer_term = applied(&mut heap, &levels, &[0, 3, 7, 15, 22])?;
        let outer_lam = heap.close(Shape::Lam, outer_term, &sparse)?;
        let mut inner = heap.opened(outer_lam)?;
        let extra = heap.local(999, Val::NONE)?;
        inner = heap.bind(&inner, extra)?;
        let mut k_outer = Key::EMPTY;
        heap.key(outer_term, &inner, &mut k_outer)?;
        let mut k_check = Key::EMPTY;
        heap.key(outer_term, &inner, &mut k_check)?;
        assert_eq!(k_outer.used, k_check.used);
        assert_eq!(k_outer.hash, k_check.hash);
        assert_eq!(k_outer.words, k_check.words);

        let prev_val = heap.local(1_000, Val::NONE)?;
        scope = heap.deepen(&scope, prev_val)?;
        let deep_term = applied(&mut heap, &levels, &[0, 140])?;
        let d1 = heap.close(Shape::Pi, deep_term, &scope)?;
        let d2 = heap.close(Shape::Pi, deep_term, &scope)?;
        assert_eq!(d1, d2);
    }
    Ok(())
}

#[test]
fn proj_cells_dedup_and_respect_epoch_clears() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let base = heap.make(Cell::Sort(LevelId(0)))?;
    let p1 = heap.make(Cell::Proj {
        name: NameId(7),
        idx: 2,
        value: base,
    })?;
    let p2 = heap.make(Cell::Proj {
        name: NameId(7),
        idx: 2,
        value: base,
    })?;
    let p3 = heap.make(Cell::Proj {
        name: NameId(7),
        idx: 3,
        value: base,
    })?;
    assert_eq!(p1, p2);
    assert_ne!(p1, p3);
    let mut tight = Heap::new(&source, 2, true, true);
    let s = tight.make(Cell::Sort(LevelId(0)))?;
    assert_eq!(
        tight.make(Cell::Proj {
            name: NameId(1),
            idx: 0,
            value: s,
        }),
        Err(Fail::Nodes.into())
    );
    heap.clear();
    let fresh = heap.make(Cell::Sort(LevelId(0)))?;
    assert_eq!(
        heap.make(Cell::Proj {
            name: NameId(7),
            idx: 2,
            value: fresh,
        })?,
        Val(2)
    );
    Ok(())
}

fn heap_state(heap: &Heap<'_>) -> [usize; 9] {
    [
        heap.slots.len(),
        heap.pool.len(),
        heap.args.len(),
        heap.vars.len(),
        heap.roots.len(),
        heap.contexts.len(),
        heap.skips.len(),
        heap.buffer.len(),
        usize::try_from(heap.anchor_contexts).unwrap_or(usize::MAX),
    ]
}

fn fill_to_capacity<T>(vec: &mut Vec<T>, make: impl FnMut() -> T) {
    let gap = vec.capacity().saturating_sub(vec.len());
    vec.extend(core::iter::repeat_with(make).take(gap));
}

fn expect_oom<T: core::fmt::Debug>(
    heap: &mut Heap<'_>,
    target: super::super::heap_reserve_probe::Target,
    run: impl FnOnce(&mut Heap<'_>) -> Result<T, Code>,
) {
    let before = heap_state(heap);
    super::super::heap_reserve_probe::set_fail_next(Some(target));
    let got = run(heap);
    assert!(
        !super::super::heap_reserve_probe::take(target),
        "probe {target:?} was not triggered"
    );
    assert_eq!(got.err(), Some(Code::from(Fail::Nodes)), "{target:?}");
    assert_eq!(heap_state(heap), before, "{target:?}");
}

#[test]
fn heap_pool_slots_args_and_skips_oom_fail_atomically() -> Result<(), Code> {
    use super::super::heap_reserve_probe::Target;

    let mut source = Source::new(NODES);
    source.intern_levels(&[LevelId(0)]).ok_or(Fail::Nodes)?;
    let levels = LevelArena::new();
    let mut heap = Heap::new(&source, NODES, true, true);
    let sort0 = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, sort0)?;
    let b = heap.local(2, sort0)?;
    let c = heap.local(3, sort0)?;
    let root = heap.root(0, 0)?;
    let scoped = heap.scope(root)?;
    let lam_closed = heap.terms.make(&levels, Node::BVar(0))?;
    let lam_closed = heap
        .terms
        .make(&levels, Node::Lam(lam_closed, lam_closed))?;
    let mut l2 = LevelArena::new();
    let pl = l2.param(NameId(0)).ok_or(Fail::Invalid)?;
    let rooted_term = heap.terms.make(&l2, Node::Sort(pl))?;
    let rooted_scope = heap.scope(root)?;
    let near_term = applied(&mut heap, &levels, &[0])?;
    let near_scope = heap.bind(&scoped, a)?;

    let slot_gap = heap.slots.capacity().saturating_sub(heap.slots.len());
    for i in 0..slot_gap {
        let lvl = LevelId(u32::try_from(i.saturating_add(10)).unwrap_or(u32::MAX));
        heap.make(Cell::Sort(lvl))?;
    }
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.make(Cell::Sort(LevelId(999)))
    });
    expect_oom(&mut heap, Target::Slots, |hp| hp.app(a, b));
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Lam, lam_closed, &scoped)
    });
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Lam, rooted_term, &rooted_scope)
    });
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Thunk, near_term, &near_scope)
    });
    let added = heap.make(Cell::Sort(LevelId(999)))?;
    assert_eq!(
        added,
        Val(u32::try_from(heap.slots.len().wrapping_sub(1)).map_err(|_| Fail::Nodes)?)
    );

    fill_to_capacity(&mut heap.pool, || 0);
    assert_eq!(heap.pool.len(), heap.pool.capacity());
    expect_oom(&mut heap, Target::Pool, |hp| {
        hp.close(Shape::Lam, rooted_term, &rooted_scope)
    });
    expect_oom(&mut heap, Target::Pool, |hp| {
        hp.close(Shape::Thunk, near_term, &near_scope)
    });
    let closed_ok = heap.close(Shape::Thunk, near_term, &near_scope)?;
    assert_eq!(heap.opened(closed_ok)?.root, 0);
    let closed_rooted = heap.close(Shape::Lam, rooted_term, &rooted_scope)?;
    assert_eq!(heap.opened(closed_rooted)?.root, root);

    fill_to_capacity(&mut heap.args, || Val::NONE);
    expect_oom(&mut heap, Target::Args, |hp| hp.app(sort0, a));
    expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b]));
    expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b, c]));
    expect_oom(&mut heap, Target::Args, |hp| {
        hp.apply(sort0, &[a, b, c, a, b, c, a, b])
    });
    let app8 = heap.apply(sort0, &[a, b, c, a, b, c, a, b])?;
    assert_eq!(heap.app_arity(app8), 8);

    let full64 = heap.apply(sort0, &[a; FLAT_APP_LIMIT])?;
    fill_to_capacity(&mut heap.skips, || (0, 0));
    expect_oom(&mut heap, Target::Skips, |hp| hp.app(full64, b));
    let step65 = heap.app(full64, b)?;
    assert_eq!(heap.app_arity(step65), FLAT_APP_LIMIT.saturating_add(1));

    Ok(())
}

#[test]
fn empty_pool_sentinel_fails_closed() -> Result<(), Code> {
    let mut source = Source::new(NODES);
    source.intern_levels(&[LevelId(0)]).ok_or(Fail::Nodes)?;
    let levels = LevelArena::new();
    let mut heap = Heap::new(&source, NODES, true, true);
    let sort0 = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, sort0)?;
    let root = heap.root(0, 0)?;
    let scoped = heap.scope(root)?;
    let sort0_term = heap.terms.make(&levels, Node::Sort(LevelId(0)))?;
    let bvar0 = heap.terms.make(&levels, Node::BVar(0))?;
    let lam_closed = heap.terms.make(&levels, Node::Lam(sort0_term, bvar0))?;
    let empty = heap.close(Shape::Lam, lam_closed, &scoped)?;
    assert_eq!(heap.closure(empty).map(|(_, env)| env), Some(0));
    assert_eq!(heap.opened(empty)?.root, 0);

    let mut l2 = LevelArena::new();
    let pl = l2.param(NameId(0)).ok_or(Fail::Invalid)?;
    let rooted_term = heap.terms.make(&l2, Node::Sort(pl))?;
    let rooted_scope = heap.scope(root)?;
    let near_term = applied(&mut heap, &levels, &[0])?;
    let near_scope = heap.bind(&scoped, a)?;

    heap.pool = Vec::new();
    assert_eq!(
        heap.close(Shape::Lam, rooted_term, &rooted_scope),
        Err(Fail::Nodes.into())
    );
    assert_eq!(
        heap.close(Shape::Thunk, near_term, &near_scope),
        Err(Fail::Nodes.into())
    );
    assert_eq!(
        heap.close(Shape::Lam, lam_closed, &scoped),
        Err(Fail::Nodes.into())
    );
    assert_eq!(heap.pool, [0_u32; 0]);
    assert_eq!(heap.opened(empty).err(), Some(Code::from(Fail::Nodes)));

    heap.pool.push(0);
    assert_eq!(heap.opened(empty)?.root, 0);
    let closed_rooted = heap.close(Shape::Lam, rooted_term, &rooted_scope)?;
    assert_eq!(heap.opened(empty)?.root, 0);
    assert_eq!(heap.opened(closed_rooted)?.root, root);
    Ok(())
}

fn check_deepen_pair_context_oom(
    heap: &mut Heap<'_>,
    base_scope: &Scope,
    a: Val,
    c: Val,
) -> Result<(), Code> {
    use super::super::heap_reserve_probe::Target;

    let outer = heap.deepen(base_scope, a)?;
    assert_ne!(outer.context, 0);
    let promoted = heap.extend_chain(outer.context, &[c])?.ok_or(Fail::Nodes)?;
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    let mut inner_frame = Scope::empty();
    assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
    fill_to_capacity(&mut heap.contexts, || super::super::Context {
        parent: 0,
        jump: 0,
        depth: 0,
        value: Val::NONE,
        level: 0,
    });
    let mandatory_before = heap.mandatory_contexts();
    let vars_before = heap.vars.len();
    expect_oom(heap, Target::Contexts, |hp| {
        hp.deepen_pair(&outer, &mut inner_frame, c)
    });
    assert_eq!(heap.mandatory_contexts(), mandatory_before);
    assert_eq!(heap.vars.len(), vars_before);
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    assert_eq!(inner_frame.context, 0);
    assert_eq!(inner_frame.count, 0);
    assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
    let deepened = heap.deepen_pair(&outer, &mut inner_frame, c)?;
    assert_eq!(deepened.context, promoted);
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| !ctx.is_anchor())
    );
    assert!(heap.known_contexts.seek(0, c.0).is_ok());
    assert_eq!(inner_frame.count, 1);
    Ok(())
}

fn check_eta_spine_slots_oom(heap: &mut Heap<'_>, h: Val, a: Val, b: Val) {
    use super::super::heap_reserve_probe::Target;

    let mut spine = super::super::EtaSpine::new(heap, h, a, h);
    assert_eq!(spine.level, heap.level(a));
    fill_to_capacity(&mut heap.slots, || super::super::Slot {
        cell: Cell::Sort(LevelId(0)),
        level: Reach::EMPTY,
        head: Val::NONE,
    });
    let slots_before = heap.slots.len();
    super::super::heap_reserve_probe::set_fail_next(Some(Target::Slots));
    assert_eq!(spine.push(heap, b, h), Err(Fail::Nodes.into()));
    assert!(!super::super::heap_reserve_probe::take(Target::Slots));
    assert_eq!(heap.slots.len(), slots_before);
    assert_eq!(spine.level, heap.level(a));
    assert_eq!(spine.locals.len(), 0);
    assert!(spine.push(heap, b, h).is_ok());
    let made = spine.locals.last().map_or(Reach::VOID, |&v| heap.mark(v));
    let used = heap.level(a).max(heap.level(b));
    assert!(used.misses(made));
    assert_eq!(spine.level, used.max(made));
    assert_eq!(spine.locals.len(), 1);
}

#[test]
fn heap_buffer_joined_vars_roots_contexts_and_eta_oom_fail_atomically() -> Result<(), Code> {
    use super::super::heap_reserve_probe::Target;

    let levels = LevelArena::new();
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let h = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, h)?;
    let b = heap.local(2, h)?;
    let (far_scope, far_vals) = filled(&mut heap, 40, 0)?;
    let far_term = applied(&mut heap, &levels, &[0, 35])?;
    expect_oom(&mut heap, Target::Buffer, |hp| {
        hp.close(Shape::Lam, far_term, &far_scope)
    });
    assert_eq!(heap.buffer.capacity(), 0);
    let far_ok = heap.close(Shape::Lam, far_term, &far_scope)?;
    check_reads(&mut heap, &[0, 35], far_ok, &far_vals)?;

    let app2 = heap.apply(h, &[a, b])?;
    heap.joined.clear();
    expect_oom(&mut heap, Target::Joined, |hp| hp.apply(app2, &[a, b]));
    assert_eq!(heap.joined.capacity(), 0);
    expect_oom(&mut heap, Target::Joined, |hp| hp.prefix(app2, 1));
    assert_eq!(heap.joined.capacity(), 0);
    assert_eq!(heap.prefix(app2, 1)?, heap.app(h, b)?);

    fill_to_capacity(&mut heap.vars, || Val::NONE);
    let base_scope = Scope::empty();
    expect_oom(&mut heap, Target::Vars, |hp| hp.bind(&base_scope, a));
    let mut frame = heap.root_frame(0)?;
    expect_oom(&mut heap, Target::Vars, |hp| hp.grow(&mut frame, a));
    expect_oom(&mut heap, Target::Vars, |hp| hp.deepen(&base_scope, a));
    let bound = heap.bind(&base_scope, a)?;
    assert_eq!(heap.lookup(&bound, 0), Ok(a));

    fill_to_capacity(&mut heap.roots, || (0, 0));
    expect_oom(&mut heap, Target::Roots, |hp| hp.root(10, 0));
    assert!(heap.known_roots.seek(10, 0).is_err());
    assert!(heap.root(10, 0)? > 0);

    let anchor = heap.extend_chain(0, &[a])?.ok_or(Fail::Nodes)?;
    fill_to_capacity(&mut heap.contexts, || super::super::Context {
        parent: 0,
        jump: 0,
        depth: 0,
        value: Val::NONE,
        level: 0,
    });
    let linked_before = heap.contexts.len();
    let before_anchors = heap.anchor_contexts;
    expect_oom(&mut heap, Target::Contexts, |hp| hp.deepen(&base_scope, b));
    assert!(heap.known_contexts.seek(0, b.0).is_err());
    expect_oom(&mut heap, Target::Contexts, |hp| hp.link(anchor, b));
    assert_eq!(heap.contexts.len(), linked_before);
    assert_eq!(heap.anchor_contexts, before_anchors);
    assert!(heap.known_contexts.seek(anchor, b.0).is_err());
    assert!(usize::try_from(heap.link(anchor, b)?).unwrap_or(0) >= linked_before);

    let c = heap.local(3, h)?;
    check_deepen_pair_context_oom(&mut heap, &base_scope, a, c)?;

    let mut spine = super::super::EtaSpine::new(&heap, h, a, h);
    let before_eta = (heap.slots.len(), spine.level, spine.locals.len());
    super::super::heap_reserve_probe::set_fail_next(Some(Target::EtaLocals));
    assert_eq!(spine.push(&mut heap, h, h), Err(Fail::Nodes.into()));
    assert_eq!(
        (heap.slots.len(), spine.level, spine.locals.len()),
        before_eta
    );
    assert!(spine.push(&mut heap, h, h).is_ok());
    assert_eq!(spine.locals.len(), 1);

    check_eta_spine_slots_oom(&mut heap, h, a, b);
    Ok(())
}

#[test]
fn pair_map_and_out_args_oom_fail_atomically() -> Result<(), Code> {
    use super::super::heap_reserve_probe::Target;
    const STEP_ARGS: usize = super::super::FLAT_APP_LIMIT.saturating_add(4);

    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let h = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, h)?;
    let b = heap.local(2, h)?;
    let base_scope = Scope::empty();

    expect_oom(&mut heap, Target::KnownRoots, |hp| hp.root(11, 0));
    assert!(heap.known_roots.seek(11, 0).is_err());
    assert!(heap.root(11, 0)? > 0);

    expect_oom(&mut heap, Target::KnownContexts, |hp| hp.link(0, a));
    assert!(heap.known_contexts.seek(0, a.0).is_err());
    let linked = heap.link(0, a)?;
    assert!(linked > 0);

    let anchor = heap.extend_chain(0, &[b])?.ok_or(Fail::Nodes)?;
    let mut frame = base_scope;
    let outer = heap.deepen(&base_scope, a)?;
    assert!(
        heap.contexts
            .get(index(anchor))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    let mandatory_before = heap.mandatory_contexts();
    expect_oom(&mut heap, Target::KnownContexts, |hp| {
        hp.deepen_pair(&outer, &mut frame, b)
    });
    assert_eq!(heap.mandatory_contexts(), mandatory_before);
    assert!(
        heap.contexts
            .get(index(anchor))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    assert!(heap.known_contexts.seek(outer.context, b.0).is_err());

    let args = [a; STEP_ARGS];
    let app = heap.apply(h, &args)?;
    let mut out = Vec::new();
    super::super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
    assert_eq!(heap.extend_args(app, &mut out), Err(Fail::Nodes.into()));
    assert!(!super::super::heap_reserve_probe::take(Target::OutArgs));
    assert_eq!(out.as_slice(), &[]);
    heap.extend_args(app, &mut out)?;
    assert_eq!(out.len(), args.len());

    let mut peeled = Vec::new();
    assert!(peeled.try_reserve_exact(1).is_ok());
    peeled.push(h);
    super::super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
    assert_eq!(
        heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE),
        Err(Fail::Nodes.into())
    );
    assert!(!super::super::heap_reserve_probe::take(Target::OutArgs));
    assert_eq!(peeled.as_slice(), &[h]);
    let (_, _, walked) = heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE)?;
    assert!(walked > 0);
    assert_eq!(peeled.len(), 1_usize.saturating_add(walked));
    Ok(())
}

#[test]
fn the_last_difference_matches_a_walk_and_refuses_uneven_arguments() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let sort = heap.make(Cell::Sort(LevelId(0)))?;
    let atoms = [heap.local(0, sort)?, heap.local(1, sort)?];
    let mut rng = 0x2545_f491_4f6c_dd1d_u64;
    let mut pick = |bound: usize| {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        usize::try_from(rng % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    };
    let mut apart = 0_usize;
    for _ in 0..600 {
        let width = 1 + pick(FLAT_APP_LIMIT);
        let own: Vec<Val> = (0..width)
            .filter_map(|_| atoms.get(pick(2)).copied())
            .collect();
        let mut other = own.clone();
        for _ in 0..pick(4) {
            if let (Some(slot), Some(&atom)) = (other.get_mut(pick(width)), atoms.get(pick(2))) {
                *slot = atom;
            }
        }
        let (left, right) = (heap.apply(sort, &own)?, heap.apply(sort, &other)?);
        assert!(heap.both_flat(left, right, width) && !heap.both_flat(left, right, width + 1));
        for until in 0..=width {
            let wanted = (0..until).rev().find_map(|at| {
                let (&x, &y) = own.get(at).zip(other.get(at))?;
                (x != y).then_some((at, x, y))
            });
            assert_eq!(heap.last_apart(left, right, until)?, wanted);
            apart = apart.saturating_add(usize::from(wanted.is_some()));
        }
        let wide = heap.last_apart(left, right, width + 1);
        assert_eq!(wide, Err(Fail::Invalid.into()));
        assert_eq!(heap.last_apart(left, sort, 1), Err(Fail::Invalid.into()));
    }
    assert!(apart > 1_000, "{apart}");
    Ok(())
}
