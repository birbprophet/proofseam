use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::table::hash1;
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, Shape, Val};
use super::{BIG_LIMITS, format_sort, fresh_cliffs, sparse_scope};
use crate::level::{Level as Known, NameId};

fn one_binder_far_pi(core: &mut Core<'_>, range: u32) -> Res<TermId> {
    let dom = core.make(Node::BVar(range.saturating_sub(1)))?;
    let body = core.make(Node::BVar(range))?;
    let pi = core.make(Node::Pi(dom, body))?;
    let _ = core.make(Node::Pi(pi, pi))?;
    Ok(pi)
}

fn one_binder_far_run(core: &mut Core<'_>, range: u32, repeats: u32, vary_dead: bool) -> Res<Val> {
    let pi_term = one_binder_far_pi(core, range)?;
    let last = range.saturating_sub(1);
    let prop = core.sort(core.levels.zero())?;
    let base = sparse_scope(core, range, &[last])?;
    let mut first_sort = None;
    let mut tail = core.heap.scope(0)?;
    for i in (1..range).rev() {
        let value = if i == last { prop } else { Val::NONE };
        tail = core.heap.deepen(&tail, value)?;
    }
    for i in 0..repeats {
        let pi = if vary_dead {
            let tag = core.heap.make(Cell::Const {
                name: NameId(i.saturating_add(1)),
                levels: 0,
            })?;
            let dead = core.heap.local(0, tag)?;
            let scope = core.heap.deepen(&tail, dead)?;
            core.heap.close(Shape::Pi, pi_term, &scope)?
        } else {
            core.heap.close(Shape::Pi, pi_term, &base)?
        };
        let vars = core.heap.vars_len();
        let got = core.infer_pi(pi)?;
        assert_eq!(core.heap.vars_len(), vars);
        match first_sort {
            None => first_sort = Some(got),
            Some(expected) => assert_eq!(got, expected),
        }
    }
    first_sort.ok_or_else(|| Fail::Invalid.into())
}

#[test]
fn shared_one_binder_far_4096_matches_uncached_and_cliffs_monotone() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for range in [4096_u32, 4097] {
        for vary_dead in [false, true] {
            let mut expected = None;
            let mut steps = [0_u64; 2];
            for (idx, switches) in [Switches::ALL, Switches::NONE].into_iter().enumerate() {
                let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
                let sort = one_binder_far_run(&mut core, range, 800, vary_dead)?;
                let rendered = format_sort(&core, sort);
                assert_eq!(expected.get_or_insert_with(|| rendered.clone()), &rendered);
                assert_eq!(rendered, "(Sort (s 0))");
                assert_eq!(core.caches.recall.held(), 0);
                let held = usize::from(switches == Switches::ALL && range == 4096);
                assert_eq!(core.caches.infer_pi.held(), held);
                if let Some(slot) = steps.get_mut(idx) {
                    *slot = core.steps;
                }
            }
            let [all_steps, none_steps] = steps;
            if range == 4096 {
                assert!(
                    all_steps < none_steps,
                    "range={range} vary_dead={vary_dead}"
                );
            } else {
                assert!(
                    all_steps <= none_steps,
                    "range={range} vary_dead={vary_dead}"
                );
            }
            if !vary_dead {
                let all = fresh_cliffs(Switches::ALL, |core| {
                    one_binder_far_run(core, range, 16, false).map(|_| ())
                });
                let none = fresh_cliffs(Switches::NONE, |core| {
                    one_binder_far_run(core, range, 16, false).map(|_| ())
                });
                for (got, uncached) in all.into_iter().zip(none) {
                    assert!(got <= uncached, "range={range} all={all:?} none={none:?}");
                }
            }
        }
    }
    for warm in [false, true] {
        let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
        let pi_term = one_binder_far_pi(&mut core, 4096)?;
        if warm {
            let valid = sparse_scope(&mut core, 4096, &[4095])?;
            let pi = core.heap.close(Shape::Pi, pi_term, &valid)?;
            let sort = core.infer_pi(pi)?;
            assert_eq!(format_sort(&core, sort), "(Sort (s 0))");
            assert_eq!(core.caches.infer_pi.held(), 1);
        }
        let held = core.caches.infer_pi.held();
        let bad = sparse_scope(&mut core, 4096, &[])?;
        let bad_pi = core.heap.close(Shape::Pi, pi_term, &bad)?;
        assert_eq!(core.infer_pi(bad_pi), Err(Fail::Loose.into()));
        assert_eq!(core.caches.infer_pi.held(), held);
        assert_eq!(
            core.check(pi_term, &bad, false).err(),
            Some(Fail::Loose.into())
        );
    }
    Ok(())
}

#[test]
fn far_val_hint_isolates_pending_rollback_and_reset() -> Made<()> {
    let mut tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let mut library = Library::new(Vec::new());
    let u = tables.intern_name("u").ok_or("name")?;
    let param = tables.push_level(Known::Param(u)).ok_or("param")?;
    let zero = tables.push_level(Known::Zero).ok_or("zero")?;
    let one = tables.push_level(Known::Succ(zero)).ok_or("one")?;
    let first = tables.intern_levels(&[zero]).ok_or("first")?;
    let second = tables.intern_levels(&[one]).ok_or("second")?;
    let params = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let run = (|| -> Res<()> {
        let r1 = core.root(params, first.0)?;
        let r2 = core.root(params, second.0)?;
        let dom = core.make(Node::BVar(4095))?;
        let body = core.make(Node::Sort(param))?;
        let term = core.make(Node::Pi(dom, body))?;
        let _ = core.make(Node::Pi(term, term))?;
        let prop = core.sort(zero)?;
        let goal = core.sort(one)?;
        let mut tail = core.heap.scope(r1)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            tail = core.heap.deepen(&tail, value)?;
        }
        let d0 = core.heap.local(0, prop)?;
        let committed_scope = core.heap.deepen(&tail, d0)?;
        let committed = core.heap.close(Shape::Pi, term, &committed_scope)?;
        let cold_sort = core.infer_pi(committed)?;
        assert_eq!(cold_sort, goal);
        assert_eq!(core.caches.infer_pi.held(), 1);
        let before = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before);
        let committed_bucket = hash1(u64::from(committed.0)) & 1023;
        core.caches.begin_pending();
        let mut r2_tail = core.heap.scope(r2)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            r2_tail = core.heap.deepen(&r2_tail, value)?;
        }
        let mut colliding = None;
        let mut lvl = 1_u32;
        while colliding.is_none() && lvl < 20_000 {
            let dead = core.heap.local(lvl, prop)?;
            let scope = core.heap.deepen(&r2_tail, dead)?;
            let candidate = core.heap.close(Shape::Pi, term, &scope)?;
            if candidate != committed && (hash1(u64::from(candidate.0)) & 1023) == committed_bucket
            {
                colliding = Some(candidate);
            }
            lvl = lvl.saturating_add(1);
        }
        let pending_pi = colliding.ok_or(Fail::Invalid)?;
        let pending_before = core.steps;
        let pending_sort = core.infer_pi(pending_pi)?;
        assert!(!core.conv(pending_sort, goal)?);
        assert!(core.steps > pending_before);
        assert_eq!(core.caches.infer_pi.held(), 2);
        let before_c = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before_c);
        core.caches.end_pending();
        assert_eq!(core.caches.infer_pi.held(), 1);
        let before_after_rb = core.steps;
        assert_eq!(core.infer_pi(committed)?, goal);
        assert_eq!(core.steps, before_after_rb);
        let before_retry = core.steps;
        assert_eq!(core.infer_pi(pending_pi)?, pending_sort);
        assert!(core.steps > before_retry);
        assert_eq!(core.caches.infer_pi.held(), 2);
        core.reset();
        assert_eq!(core.caches.infer_pi.held(), 0);
        let reused_root = core.root(params, second.0)?;
        assert_eq!(reused_root, r1);
        let dom = core.make(Node::BVar(4095))?;
        let body = core.make(Node::Sort(param))?;
        assert_eq!(core.make(Node::Pi(dom, body))?, term);
        let _ = core.make(Node::Pi(term, term))?;
        let prop = core.sort(zero)?;
        assert_eq!(core.sort(one)?, goal);
        let mut reused_tail = core.heap.scope(reused_root)?;
        for i in (1..4096_u32).rev() {
            let value = if i == 4095 { prop } else { Val::NONE };
            reused_tail = core.heap.deepen(&reused_tail, value)?;
        }
        let d0 = core.heap.local(0, prop)?;
        let reused_scope = core.heap.deepen(&reused_tail, d0)?;
        let reused_pi = core.heap.close(Shape::Pi, term, &reused_scope)?;
        assert_eq!(reused_pi, committed);
        let reused_sort = core.infer_pi(reused_pi)?;
        assert!(!core.conv(reused_sort, goal)?);
        assert!(core.check_goal(term, &reused_scope, goal, false).is_err());
        Ok(())
    })();
    run.map_err(|e| format!("{e:?}"))
}

fn higher_order_run(core: &mut Core<'_>, range: u32, mixed: bool) -> Res<()> {
    let zero = core.levels.zero();
    let prop = core.sort(zero)?;
    let s = core.make(Node::Sort(zero))?;
    let far = core.make(Node::BVar(range.saturating_sub(1)))?;
    let body = core.make(Node::BVar(range))?;
    let domain = if mixed {
        let inner = core.make(Node::Pi(s, s))?;
        let _ = core.make(Node::Pi(inner, inner))?;
        inner
    } else {
        far
    };
    let mut term = core.make(Node::Pi(domain, body))?;
    for _ in 0..6 {
        term = core.make(Node::Pi(term, term))?;
    }
    let _ = core.make(Node::Pi(term, term))?;
    let mut tail = core.heap.scope(0)?;
    for _ in 1..range {
        tail = core.heap.deepen(&tail, prop)?;
    }
    for i in 1..=12 {
        let tag = core.heap.make(Cell::Const {
            name: NameId(i),
            levels: 0,
        })?;
        let dead = core.heap.local(0, tag)?;
        let scope = core.heap.deepen(&tail, dead)?;
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let vars = core.heap.vars_len();
        let before = core.steps;
        let sort = core.infer_pi(pi)?;
        assert_eq!(format_sort(core, sort), "(Sort (s 0))");
        assert_eq!(core.heap.vars_len(), vars);
        assert_eq!(core.caches.recall.held(), 0);
        let enabled = core.caches.enabled(0);
        let size = match (enabled, mixed, range) {
            (false, _, _) => 0,
            (true, true, _) => 256,
            (true, false, 135) => 2404,
            _ => 37187,
        };
        assert!(core.caches.infer_pi.size() <= size);
        if enabled && !mixed && range == 4096 && i > 1 {
            assert_eq!(before, core.steps);
        }
    }
    Ok(())
}

#[test]
fn higher_order_far_cliffs_match_uncached_sorts_and_fit_main() {
    for (range, mixed, main) in [
        (135, false, [1237, 529, 7]),
        (135, true, [1240, 529, 8]),
        (4096, false, [1237, 4168, 7]),
        (4096, true, [1240, 4168, 8]),
    ] {
        let run = |core: &mut Core<'_>| higher_order_run(core, range, mixed);
        let all = fresh_cliffs(Switches::ALL, run);
        let none = fresh_cliffs(Switches::NONE, run);
        for ((got, limit), uncached) in all.into_iter().zip(main).zip(none) {
            assert!(
                got <= limit && got <= uncached,
                "{range} {mixed} {all:?} {none:?}"
            );
        }
    }
}
