use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::term::TermId;
use super::super::super::value::{Scope, Val};
use super::super::inner_memo::{self, Far, MAX_KEY};
use super::{
    BIG_LIMITS, TOP, Tails, assert_clean, base_tables, inner_steps, push_node, snap, term_of,
};
use crate::expr::ExportNode;
use crate::level::Level;

fn reject_twice(core: &mut Core<'_>, term: TermId, scope: &Scope, goal: Option<Val>, reason: Fail) {
    let before = snap(core);
    let held = |c: &Core<'_>| c.caches.far[0].each_ref().map(Far::held);
    let initial = held(core);
    let mut previous = None;
    for _ in 0..2 {
        let result = match goal {
            Some(expected) => core.check_goal(term, scope, expected, false),
            None => core.check(term, scope, false).map(|typed| typed.value),
        };
        let failure = result.err().map(|code| code.fail(core.fault));
        assert_eq!(
            failure.as_ref().map(core::mem::discriminant),
            Some(core::mem::discriminant(&reason)),
            "expected {reason:?}, got {failure:?}"
        );
        if previous.is_some() {
            assert_eq!(previous, failure);
        }
        previous = failure;
        assert_eq!(held(core), initial);
        assert_clean(core, before, "wide rejection");
    }
}

#[test]
fn wide_tail_each_capture_is_required_on_warm_and_fresh_checkers() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (far, last) in [(false, 64), (true, 64), (true, 1025), (true, 2049)] {
        let dag = Tails::build(72, far, false, last)?;
        let &(lam, pi) = dag.wrappers.first().ok_or("wrapper")?;
        for idx in [0, 1, 2, 3, last] {
            if !far && idx == last {
                continue;
            }
            for body in [false, true] {
                for (switches, warm) in [
                    (Switches::NONE, false),
                    (Switches::ALL, false),
                    (Switches::ALL, true),
                ] {
                    let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, switches, true, None);
                    if warm {
                        dag.run(&mut core, body).map_err(|e| format!("{e:?}"))?;
                    }
                    let good = dag.scope(&mut core, None).map_err(|e| format!("{e:?}"))?;
                    let bad = dag
                        .scope(&mut core, Some(idx))
                        .map_err(|e| format!("{e:?}"))?;
                    if body {
                        reject_twice(&mut core, lam, &bad, None, Fail::NotSort(0));
                    } else {
                        let expected = core.eval(pi, &good).map_err(|e| format!("{e:?}"))?;
                        reject_twice(&mut core, lam, &bad, Some(expected), Fail::NotSort(0));
                        let wrong = core.eval(pi, &bad).map_err(|e| format!("{e:?}"))?;
                        reject_twice(&mut core, lam, &good, Some(wrong), Fail::Mismatch(0));
                    }
                }
            }
        }
    }
    Ok(())
}

fn key_boundaries(lib: &Library) -> Made<()> {
    let limit = u32::try_from(MAX_KEY).map_err(|e| format!("{e:?}"))?;
    let max = 65_536_u32;
    for body in [false, true] {
        for words in [limit, limit.saturating_add(1), max, max.saturating_add(1)] {
            let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
            let headers = if body { 2 } else { 4 };
            let index = words.saturating_sub(headers).saturating_add(30);
            let capture = push_node(&mut tables, ExportNode::BVar(index))?;
            let tail = push_node(&mut tables, ExportNode::Lam(capture, prop))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
            let lam = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
            let goal = push_node(&mut tables, ExportNode::Forall(prop, ty))?;
            let pi = push_node(&mut tables, ExportNode::Forall(prop, goal))?;
            let (lam, pi) = (term_of(&tables, lam)?, term_of(&tables, pi)?);
            let (prop, tail) = (term_of(&tables, prop)?, term_of(&tables, tail)?);
            for switches in [Switches::ALL, Switches::NONE] {
                let mut core = Core::new(&tables, lib, BIG_LIMITS, switches, true, None);
                let exercise = |core: &mut Core<'_>| -> Res<()> {
                    let value = core.eval(prop, &TOP)?;
                    let mut scope = TOP;
                    for _ in 0..index {
                        core.heap.extend(&mut scope, value)?;
                    }
                    let goal = if body {
                        None
                    } else {
                        Some(core.eval(pi, &scope)?)
                    };
                    let run = |core: &mut Core<'_>| inner_steps(core, lam, &scope, goal);
                    let cached = switches == Switches::ALL && words <= max;
                    assert!(run(core)? >= 2);
                    assert_eq!(run(core)? == 1, cached, "{body} {words} {switches:?}");
                    let held = core.caches.far[0].each_ref().map(Far::held);
                    assert_eq!(
                        held,
                        [usize::from(cached && !body), usize::from(cached && body)]
                    );
                    if body && words > limit {
                        let frame = core.heap.deepen(&scope, Val::NONE)?;
                        core.check(tail, &frame, false)?;
                        assert_eq!(run(core)? == 1, switches == Switches::ALL);
                    }
                    Ok(())
                };
                exercise(&mut core).map_err(|e| format!("{e:?}"))?;
            }
        }
    }
    Ok(())
}

fn binder_boundaries(lib: &Library) -> Made<()> {
    for (n, outer, used) in [(2047_u32, 1, false), (2048, 1, false), (2048, 0, true)] {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(n.saturating_add(outer)))?;
        for _ in 0..n {
            tail = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        }
        let _ = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
        let wrapper = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        let (tail, wrapper) = (term_of(&tables, tail)?, term_of(&tables, wrapper)?);
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, lib, BIG_LIMITS, switches, true, None);
            assert_eq!(
                inner_memo::bound(&mut core, tail, true, false),
                used || switches == Switches::NONE
            );
            let value = core
                .eval(term_of(&tables, prop)?, &TOP)
                .map_err(|e| format!("{e:?}"))?;
            let scope = core.heap.bind(&TOP, value).map_err(|e| format!("{e:?}"))?;
            core.check(wrapper, &scope, false)
                .map_err(|e| format!("{e:?}"))?;
        }
    }
    Ok(())
}

#[test]
fn wide_probe_and_saturation_preserve_heap_and_near_entries() -> Made<()> {
    let lib = Library::new(Vec::new());
    key_boundaries(&lib)?;
    binder_boundaries(&lib)?;
    for far in [false, true] {
        let dag = Tails::new(8, far)?;
        let &(lam, pi) = dag.wrappers.first().ok_or("wrapper")?;
        let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        let exercise = |core: &mut Core<'_>| -> Res<()> {
            let prop = core.check(dag.prop, &TOP, true)?.value;
            let outer = dag.scope(core, None)?;
            let start = core.heap.vars_len();
            let sentinel = 0x5a5a_0001;
            core.caches.fits.set(sentinel, 7);
            core.caches.bodies.set(sentinel, 9);
            for i in 0..5000 {
                let value = core.heap.local(i, prop)?;
                let scope = core.heap.bind(&outer, value)?;
                let expected = core.eval(pi, &scope)?;
                let size = core.heap.size();
                for _ in 0..2 {
                    inner_memo::check_against(core, (lam, Val::NONE), &scope, expected)?;
                    let base = core.heap.vars_len();
                    inner_memo::check_body(core, lam, &scope)?;
                    core.heap.truncate_vars(base);
                    assert_eq!(core.heap.size(), size);
                }
                core.heap.truncate_vars(start);
            }
            assert_eq!(core.caches.fits.get(sentinel), Some(7));
            assert_eq!(core.caches.bodies.get(sentinel), Some(9));
            for memo in &core.caches.far[0] {
                assert!((2000..=4096).contains(&memo.held()), "{}", memo.held());
            }
            Ok(())
        };
        exercise(&mut core).map_err(|e| format!("saturation {far} {e:?}"))?;
    }
    Ok(())
}

#[test]
fn wide_roots_domains_bodies_and_codomains_are_independent() -> Made<()> {
    let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
    let name = tables.intern_name("u").ok_or("u")?;
    let mut lib = Library::new(Vec::new());
    let params = lib.note_params(&[name]).map_err(|e| format!("{e:?}"))?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let param = tables.push_level(Level::Param(name)).ok_or("param")?;
    let succ = tables.push_level(Level::Succ(param)).ok_or("succ")?;
    let source = push_node(&mut tables, ExportNode::Sort(param))?;
    let target = push_node(&mut tables, ExportNode::Sort(succ))?;
    let capture = push_node(&mut tables, ExportNode::BVar(65))?;
    let leaf = push_node(&mut tables, ExportNode::Let(ty, source, prop))?;
    let invalid = push_node(&mut tables, ExportNode::App(prop, prop))?;
    let mut wrap = |domain, body, goal| -> Made<TermId> {
        let bind = |a, b| {
            if goal {
                ExportNode::Forall(a, b)
            } else {
                ExportNode::Lam(a, b)
            }
        };
        let tail = push_node(&mut tables, bind(domain, body))?;
        let _ = push_node(&mut tables, bind(ty, tail))?;
        let wrapper = push_node(&mut tables, bind(prop, tail))?;
        term_of(&tables, wrapper)
    };
    let lam = wrap(capture, leaf, false)?;
    let pi = wrap(capture, target, true)?;
    let bad_body = wrap(capture, invalid, false)?;
    let bad_domain = wrap(invalid, leaf, false)?;
    let bad_result = wrap(capture, prop, true)?;
    let wrong_domain = wrap(ty, target, true)?;
    let prop_id = term_of(&tables, prop)?;
    for (switches, warm) in [
        (Switches::NONE, false),
        (Switches::ALL, false),
        (Switches::ALL, true),
    ] {
        let mut core = Core::new(&tables, &lib, BIG_LIMITS, switches, true, None);
        let mut rooted = |level| -> Res<Scope> {
            let ls = core.heap.terms.level_list(&[level])?;
            let root = core.heap.root(params, ls)?;
            let mut scope = core.heap.scope(root)?;
            let value = core.eval(prop_id, &TOP)?;
            for _ in 0..65 {
                core.heap.extend(&mut scope, value)?;
            }
            Ok(scope)
        };
        let good = rooted(zero).map_err(|e| format!("{e:?}"))?;
        let wrong = rooted(one).map_err(|e| format!("{e:?}"))?;
        let expected = core.eval(pi, &good).map_err(|e| format!("{e:?}"))?;
        if warm {
            core.check_goal(lam, &good, expected, false)
                .map_err(|e| format!("{e:?}"))?;
            core.check(lam, &good, false)
                .map_err(|e| format!("{e:?}"))?;
            assert!(core.caches.far[0].iter().all(|m| m.held() == 1));
        }
        for (term, scope, reason) in [
            (lam, wrong, Fail::Mismatch(0)),
            (bad_domain, good, Fail::NotFunction(0)),
            (bad_body, good, Fail::NotFunction(0)),
        ] {
            reject_twice(&mut core, term, &scope, Some(expected), reason);
            reject_twice(&mut core, term, &scope, None, reason);
        }
        for (goal, scope) in [(pi, wrong), (bad_result, good), (wrong_domain, good)] {
            let value = core.eval(goal, &scope).map_err(|e| format!("{e:?}"))?;
            reject_twice(&mut core, lam, &good, Some(value), Fail::Mismatch(0));
        }
    }
    Ok(())
}
