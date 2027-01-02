use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::recall::{Found, Key};
use super::super::super::state::{Core, Switches};
use super::super::super::table::{hash1, pair};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Shape, Val};
use super::{BIG_LIMITS, captured_scope, format_sort, fresh_cliffs, without};
use crate::level::Level as Known;

fn captured_tail(core: &mut Core<'_>, depth: u32, n: u32) -> Res<TermId> {
    let mut tail = core.make(Node::BVar(n.saturating_add(depth.saturating_sub(1))))?;
    for i in (0..n).rev() {
        let dom = core.make(Node::BVar(i.saturating_add(i.min(depth.saturating_sub(1)))))?;
        tail = core.make(Node::pi(dom, tail))?;
    }
    Ok(tail)
}

fn captured_run(core: &mut Core<'_>, depth: u32, n: u32) -> Res<(Val, u64)> {
    let scope = captured_scope(core, depth, 0, None)?;
    let term = captured_tail(core, depth, n)?;
    let pi = core.heap.close(Shape::Pi, term, &scope)?;
    let vars = core.heap.vars_len();
    let sort = core.infer_pi(pi)?;
    let cold = core.steps;
    for _ in 1..n {
        assert_eq!(core.infer_pi(pi)?, sort);
        assert_eq!(core.heap.vars_len(), vars);
    }
    Ok((sort, cold))
}

#[test]
fn captured_cliff_model() {
    for (depth, nodes) in [
        (16, 129),
        (36, 129),
        (63, 129),
        (64, 129),
        (128, 130),
        (512, 513),
        (2048, 2049),
    ] {
        let main = [4033, nodes, 1];
        let run = |core: &mut Core<'_>| captured_run(core, depth, 64).map(|_| ());
        let all = fresh_cliffs(Switches::ALL, run);
        let none = fresh_cliffs(Switches::NONE, run);
        for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
            assert!(
                got <= limit && got <= uncached,
                "depth={depth} all={all:?} main={main:?} none={none:?}"
            );
        }
    }
}

#[test]
fn shared_captured_tails_match_uncached_sorts_and_scale_linearly() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for depth in [16, 36, 63, 64, 128, 512, 2048] {
        for n in [64, 128] {
            let mut expected = None;
            for switches in [Switches::NONE, without(0), Switches::ALL] {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
                let (sort, cold) = captured_run(&mut core, depth, n)?;
                let result = format_sort(&core, sort);
                assert_eq!(expected.get_or_insert_with(|| result.clone()), &result);
                assert_eq!(core.caches.recall.held(), 0);
                let len = u64::from(n);
                assert!(cold >= len.saturating_sub(1));
                if switches == Switches::ALL {
                    assert!(core.caches.infer_pi.held() > 0);
                    assert_eq!(core.steps, cold, "depth={depth} n={n}");
                    assert!(cold <= len.saturating_mul(4));
                } else {
                    assert_eq!(core.caches.infer_pi.size(), 0);
                    assert_eq!(core.steps, cold.saturating_mul(len));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn captured_cache_respects_pending_clear_and_both_near_tables() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let sort = core.sort(one)?;
    let scope = captured_scope(&mut core, 2048, 0, None)?;
    let near = captured_tail(&mut core, 3, 3)?;
    let mut key = Key::EMPTY;
    core.heap.key(near, &scope, &mut key)?;
    assert_eq!(key.used, 5);
    core.caches.infer_pi.store(&key, one, false);
    core.caches.recall.store(
        &key,
        Found {
            value: Val::NONE,
            ty: sort,
        },
        false,
    );
    let committed = captured_tail(&mut core, 64, 1)?;
    let pi = core.heap.close(Shape::Pi, committed, &scope)?;
    let before = core.heap.size();
    assert_eq!(core.infer_pi(pi)?, sort);
    assert_eq!(core.heap.size(), before);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.begin_pending();
    let pending = captured_tail(&mut core, 65, 1)?;
    let mut last = core.heap.close(Shape::Pi, pending, &scope)?;
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 3);
    core.caches.end_pending();
    assert_eq!(core.caches.infer_pi.held(), 2);
    assert_eq!(core.infer_pi(pi)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.infer_pi.clear();
    core.caches.infer_pi.store(&key, one, false);
    core.caches.begin_pending();
    for depth in 65..=2048 {
        let term = captured_tail(&mut core, depth, 1)?;
        last = core.heap.close(Shape::Pi, term, &scope)?;
        let size = core.heap.size();
        assert_eq!(core.infer_pi(last)?, sort);
        assert_eq!(core.heap.size(), size);
        assert_eq!(core.caches.infer_pi.find(&key), Some(one));
        assert_eq!(core.caches.recall.find(&key).ty, sort);
    }
    let occupied = core.caches.infer_pi.held();
    assert!((3..=513).contains(&occupied));
    core.caches.end_pending();
    assert_eq!(core.caches.infer_pi.held(), 1);
    assert_eq!(core.caches.infer_pi.find(&key), Some(one));
    assert_eq!(core.caches.recall.held(), 1);
    assert_eq!(core.caches.recall.find(&key).ty, sort);
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 2);
    core.caches.infer_pi.clear();
    assert_eq!(core.caches.infer_pi.held(), 0);
    assert_eq!(core.infer_pi(last)?, sort);
    assert_eq!(core.caches.infer_pi.held(), 1);
    Ok(())
}

#[test]
fn captured_domain_and_body_mismatches_fail_warm_and_fresh() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for idx in [15_u32, 30, 31, 35, 62, 63, 64, 127, 511, 2047] {
        for body in [false, true] {
            for warm in [false, true] {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
                let depth = idx.saturating_add(1);
                let mut term = if body {
                    core.make(Node::BVar(idx.saturating_add(15)))?
                } else {
                    core.make(Node::Sort(core.levels.zero()))?
                };
                if !body {
                    let bad = core.make(Node::BVar(idx.saturating_add(15)))?;
                    term = core.make(Node::pi(bad, term))?;
                }
                for i in (0_u32..15).rev() {
                    let dom = core.make(Node::BVar(i.saturating_mul(2)))?;
                    term = core.make(Node::pi(dom, term))?;
                }
                if warm {
                    let scope = captured_scope(&mut core, depth, 0, None)?;
                    let pi = core.heap.close(Shape::Pi, term, &scope)?;
                    core.infer_pi(pi)?;
                    assert!(core.caches.infer_pi.held() > 0);
                }
                let scope = captured_scope(&mut core, depth, 0, Some(idx))?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let held = core.caches.infer_pi.held();
                assert!(
                    core.infer_pi(pi).is_err(),
                    "idx={idx} body={body} warm={warm}"
                );
                assert_eq!(core.caches.infer_pi.held(), held);
                assert!(core.check(term, &scope, false).is_err());
            }
        }
    }
    Ok(())
}

#[test]
fn captured_roots_distinguish_sorts_and_reject_the_wrong_goal() -> Made<()> {
    let mut tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let mut library = Library::new(Vec::new());
    let u = tables.intern_name("u").ok_or("name")?;
    let param = tables.push_level(Known::Param(u)).ok_or("param")?;
    let zero = tables.push_level(Known::Zero).ok_or("zero")?;
    let one = tables.push_level(Known::Succ(zero)).ok_or("one")?;
    let first = tables.intern_levels(&[zero]).ok_or("first")?;
    let second = tables.intern_levels(&[one]).ok_or("second")?;
    let params = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
    for warm in [false, true] {
        let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
        let run = (|| -> Res<()> {
            let r1 = core.root(params, first.0)?;
            let r2 = core.root(params, second.0)?;
            assert_ne!(r1, r2);
            let dom = core.make(Node::BVar(64))?;
            let body = core.make(Node::Sort(param))?;
            let term = core.make(Node::pi(dom, body))?;
            let goal = core.sort(one)?;
            if warm {
                let scope = captured_scope(&mut core, 65, r1, None)?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                assert_eq!(core.infer_pi(pi)?, goal);
            }
            let scope = captured_scope(&mut core, 65, r2, None)?;
            let pi = core.heap.close(Shape::Pi, term, &scope)?;
            let got = core.infer_pi(pi)?;
            assert!(!core.conv(got, goal)?);
            assert!(core.check_goal(term, &scope, goal, false).is_err());
            if warm {
                let captured = core.heap.peek(&scope, 64);
                core.reset();
                assert_eq!(core.caches.infer_pi.held(), 0);
                let root = core.root(params, second.0)?;
                assert_eq!(root, r1);
                let dom = core.make(Node::BVar(64))?;
                let body = core.make(Node::Sort(param))?;
                assert_eq!(core.make(Node::pi(dom, body))?, term);
                assert_eq!(core.sort(one)?, goal);
                let reused = captured_scope(&mut core, 65, root, None)?;
                assert_eq!(core.heap.peek(&reused, 64), captured);
                let pi = core.heap.close(Shape::Pi, term, &reused)?;
                let result = core.infer_pi(pi)?;
                assert!(!core.conv(result, goal)?);
                assert_eq!(core.caches.infer_pi.held(), 1);
            }
            Ok(())
        })();
        run.map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn mixed_run(core: &mut Core<'_>) -> Res<()> {
    let zero = core.levels.zero();
    let s = core.make(Node::Sort(zero))?;
    let mut t = s;
    let mut tails = Vec::new();
    for _ in 1..=4 {
        t = core.make(Node::pi(s, t))?;
        tails.push(t);
    }
    let far = core.make(Node::BVar(31))?;
    let a = core.make(Node::pi(far, t))?;
    assert_eq!(a.scratch_index(), Some(6));
    let scope = captured_scope(core, 32, 0, None)?;
    let mut next = 7;
    let mut level = zero;
    let mut colliders = [s; 4];
    for (slot, idx) in [(2, 60_u32), (3, 66), (0, 275), (1, 302)] {
        for i in next..idx.saturating_sub(1) {
            core.make(Node::BVar(i.saturating_add(100)))?;
        }
        level = core.levels.succ(level).ok_or(Fail::Nodes)?;
        let body = core.make(Node::Sort(level))?;
        let c = core.make(Node::pi(s, body))?;
        assert_eq!(c.scratch_index(), usize::try_from(idx).ok());
        let mut key = Key::EMPTY;
        core.heap.key(c, &scope, &mut key)?;
        let home = key.hash & 255;
        core.heap
            .key(*tails.get(slot).ok_or(Fail::Invalid)?, &scope, &mut key)?;
        assert_eq!(key.hash & 255, home);
        *colliders.get_mut(slot).ok_or(Fail::Invalid)? = c;
        next = idx.saturating_add(1);
    }
    let [c1, c2, c3, c4] = colliders;
    for term in [a, c4, a, c3, c2, c1, t] {
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let sort = core.infer_pi(pi)?;
        if term == a || term == t {
            assert_eq!(format_sort(core, sort), "(Sort (s 0))");
        }
    }
    Ok(())
}

#[test]
fn mixed_inline_far_cliff_model() {
    let all = fresh_cliffs(Switches::ALL, mixed_run);
    let none = fresh_cliffs(Switches::NONE, mixed_run);
    let main = [16, 303, 1];
    for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
        assert!(
            got <= limit && got <= uncached,
            "all={all:?} main={main:?} none={none:?}"
        );
    }
}

#[test]
fn nested_inline_probes_exclude_far_parents() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for warm in [false, true] {
        for domain in [false, true] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
            let scope = captured_scope(&mut core, 32, 0, None)?;
            let s = core.make(Node::Sort(core.levels.zero()))?;
            let inline = core.make(Node::pi(s, s))?;
            let pi = core.heap.close(Shape::Pi, inline, &scope)?;
            if warm {
                core.infer_pi(pi)?;
            }
            let node = if domain {
                Node::pi(inline, core.make(Node::BVar(32))?)
            } else {
                Node::pi(core.make(Node::BVar(31))?, inline)
            };
            let parent = core.make(node)?;
            let at = core.heap.close(Shape::Pi, parent, &scope)?;
            let sort = core.infer_pi(at)?;
            assert_eq!(format_sort(&core, sort), "(Sort (s 0))");
            assert_eq!(core.caches.infer_pi.held(), 1);
            let mut key = Key::EMPTY;
            core.heap.key(inline, &scope, &mut key)?;
            assert_eq!(core.caches.infer_pi.find(&key), core.heap.cell_sort(sort));
        }
    }
    Ok(())
}

#[test]
fn colliding_far_window_preserves_committed_sorts_across_rollback() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, without(7), true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let low = core.sort(one)?;
    let high = core.sort(two)?;
    let dom = core.make(Node::BVar(31))?;
    let body = core.make(Node::Sort(zero))?;
    let term = core.make(Node::pi(dom, body))?;
    for id in 3..=76_543 {
        let (level, ty) = if id == 76_543 {
            (11_816, high)
        } else {
            (id, low)
        };
        assert_eq!(core.heap.local(level, ty)?, Val(id));
    }
    let mut cases = Vec::new();
    for id in [11_816, 76_543, 213, 821, 1221, 1409, 1515, 2512, 2814, 3057] {
        let hash = hash1(super::super::infer_pi_memo::mix(pair(term.0, 0), id));
        assert_eq!(hash & 511, 324);
        if matches!(id, 11_816 | 76_543) {
            assert_eq!(hash, 3_204_678_980);
        }
        let mut scope = core.heap.scope(0)?;
        scope = core.heap.deepen(&scope, Val(id))?;
        for _ in 0..31 {
            scope = core.heap.deepen(&scope, Val::NONE)?;
        }
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        cases.push((pi, if id == 76_543 { high } else { low }));
    }
    for count in [7, 8] {
        core.caches.infer_pi.clear();
        let (committed, pending) = cases.split_at(count);
        for &(pi, sort) in committed {
            assert_eq!(core.infer_pi(pi)?, sort);
        }
        assert_eq!(core.caches.infer_pi.held(), count);
        core.caches.begin_pending();
        for &(pi, sort) in pending {
            let before = core.steps;
            assert_eq!(core.infer_pi(pi)?, sort);
            assert!(core.steps > before);
            let cold = core.steps;
            assert_eq!(core.infer_pi(pi)?, sort);
            assert_eq!(core.steps == cold, count == 7);
        }
        core.caches.end_pending();
        assert_eq!(core.caches.infer_pi.held(), count);
        let before = core.steps;
        for &(pi, sort) in committed {
            assert_eq!(core.infer_pi(pi)?, sort);
            assert_eq!(core.steps, before);
        }
    }
    Ok(())
}
