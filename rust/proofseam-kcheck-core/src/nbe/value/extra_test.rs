#[path = "extra_test/app_spines_test.rs"]
mod app_spines_test;
#[path = "extra_test/oom_atomicity_test.rs"]
mod oom_atomicity_test;

use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::recall::Key;
use super::super::super::source::Source;
use super::super::super::term::Node;
use super::super::{Cell, DEEP, Heap, NEAR, Reach, Scope, Shape, UNOPENED, Val};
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
    let lam_closed = heap.terms.make(&levels, Node::lam(sort0_term, bvar0))?;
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
