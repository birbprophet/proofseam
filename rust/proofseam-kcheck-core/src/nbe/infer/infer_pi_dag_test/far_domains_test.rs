use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::Node;
use super::super::super::value::{Reach, Shape, Val};
use super::{BIG_LIMITS, format_sort, sparse_scope};
use crate::level::NameId;
use crate::limits::Limits;

#[test]
fn sparse_far_range_model() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for range in [4096_u32, 4097] {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            let dom = core.make(Node::BVar(31))?;
            let body = core.make(Node::BVar(range))?;
            let term = core.make(Node::Pi(dom, body))?;
            let last = range.saturating_sub(1);
            for (a, b) in [
                (31, last),
                (32, last),
                (31, last.saturating_sub(1)),
                (31, last),
            ] {
                let scope = sparse_scope(&mut core, range, &[a, b])?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let result = core.infer_pi(pi);
                if a == 31 && b == last {
                    assert_eq!(format_sort(&core, result?), "(Sort (s 0))");
                } else {
                    assert_eq!(result, Err(Fail::Loose.into()));
                }
                let cached = switches == Switches::ALL && range == 4096;
                assert_eq!(core.caches.infer_pi.held(), usize::from(cached));
            }
        }
    }
    Ok(())
}

#[test]
fn far_scratch_boundary_model() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for extra in 8_u32..=10 {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            let s = core.make(Node::Sort(core.levels.zero()))?;
            let mut term = core.make(Node::BVar(4069))?;
            let outer = 4004_u32.saturating_add(extra);
            let first = core.make(Node::BVar(outer))?;
            let mut words = 0_u32;
            for i in (0..65).rev() {
                term = core.make(Node::Pi(if i == 0 { first } else { s }, term))?;
                let info = core.heap.terms.get(term);
                let range = core.heap.terms.range(term, info);
                assert!((32..=4096).contains(&range));
                words = words
                    .saturating_add(range.saturating_sub(31))
                    .saturating_add((info.mask & 0x7fff_ffff).count_ones())
                    .saturating_add(3);
            }
            assert_eq!(words, 262_135_u32.saturating_add(extra));
            let mut held = 0;
            for last in [4003, 4004, 4003] {
                let scope = sparse_scope(&mut core, 4020, &[outer, last])?;
                let pi = core.heap.close(Shape::Pi, term, &scope)?;
                let vars = core.heap.vars_len();
                let result = core.infer_pi(pi);
                assert_eq!(core.heap.vars_len(), vars);
                if last == 4004 {
                    assert_eq!(format_sort(&core, result?), "(Sort (s 0))");
                    if switches == Switches::ALL {
                        held = if words > 262_144 { 64 } else { 65 };
                    }
                } else {
                    assert_eq!(result, Err(Fail::Loose.into()));
                }
                assert_eq!(core.caches.infer_pi.held(), held);
            }
        }
    }
    Ok(())
}

#[test]
fn far_publication_requires_last_fold_and_result_sort() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for (fuel, full) in [(1, false), (2, true), (2, false)] {
        let limits = Limits {
            max_nodes: 64,
            ..BIG_LIMITS
        };
        let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
        let zero = core.levels.zero();
        let u = core.levels.param(NameId(1)).ok_or(Fail::Nodes)?;
        let v = core.levels.param(NameId(2)).ok_or(Fail::Nodes)?;
        let result = core.levels.mk_imax(u, v).ok_or(Fail::Nodes)?;
        assert_eq!(core.levels.mk_imax(zero, result), Some(result));
        let mut scope = core.heap.scope(0)?;
        for level in [v, u, zero] {
            let sort = core.sort(level)?;
            let local = core.heap.local(0, sort)?;
            scope = core.heap.deepen(&scope, local)?;
        }
        for _ in 0..31 {
            scope = core.heap.deepen(&scope, Val::NONE)?;
        }
        let first = core.make(Node::BVar(31))?;
        let second = core.make(Node::BVar(33))?;
        let tail = core.make(Node::BVar(35))?;
        let inner = core.make(Node::Pi(second, tail))?;
        let term = core.make(Node::Pi(first, inner))?;
        let pi = core.heap.close(Shape::Pi, term, &scope)?;
        let mut level = 1_u32;
        while core.heap.local(level, Val::NONE)?.0 < if full { 63 } else { 62 } {
            level = level.saturating_add(1);
        }
        let vars = core.heap.vars_len();
        core.levels.refuel(fuel);
        let inferred = core.infer_pi(pi);
        assert_eq!(core.heap.vars_len(), vars);
        assert_eq!(core.levels.exhausted(), fuel == 1);
        if fuel == 1 || full {
            assert_eq!(inferred, Err(Fail::Nodes.into()));
            assert_eq!(core.caches.infer_pi.size(), 0);
            assert_eq!(core.caches.infer_pi.held(), 0);
            assert_eq!(core.sort(result).is_err(), full);
        } else {
            assert_eq!(core.heap.cell_sort(inferred?), Some(result));
            assert_eq!(core.caches.infer_pi.held(), 2);
        }
    }
    Ok(())
}

fn warmed_domain(max_depth: u32, application: bool) -> Res<Val> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let limits = Limits {
        max_depth,
        ..BIG_LIMITS
    };
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let sort_term = core.make(Node::Sort(core.levels.zero()))?;
    let bound = core.make(Node::BVar(0))?;
    let empty = core.heap.scope(0)?;
    let prop = core.eval(sort_term, &empty)?;
    let sort = core.infer(prop)?;
    let (x, base) = if application {
        let ty = core.make(Node::Pi(sort_term, sort_term))?;
        let arrow = core.eval(ty, &empty)?;
        let function_local = core.heap.local(0, arrow)?;
        let function = core.local_term(function_local)?;
        (
            core.make(Node::App(function, bound))?,
            core.heap.level(function_local),
        )
    } else {
        (core.make(Node::Pi(bound, sort_term))?, Reach::EMPTY)
    };
    let far = core.make(Node::BVar(130))?;
    let inner = core.make(Node::Pi(x, far))?;
    let outer = core.make(Node::Pi(sort_term, inner))?;
    let nested = core.make(Node::Pi(if application { bound } else { x }, sort_term))?;
    let final_term = core.make(Node::Pi(nested, sort_term))?;
    let l0 = core.heap.fresh(base, prop)?;
    let used = base.max(core.heap.level(l0));
    let l1 = core.heap.fresh(used, prop)?;
    let first = core.heap.deepen(&empty, l0)?;
    let x0 = core.eval(x, &first)?;
    let x_type = core.infer(x0)?;
    assert_eq!(x_type, if application { prop } else { sort });
    let mut prefix = empty;
    for _ in 0..128 {
        prefix = core.heap.deepen(&prefix, prop)?;
    }
    for (last, level) in [(prop, base), (l0, used)] {
        let scope = core.heap.deepen(&prefix, last)?;
        let pi = core.eval(outer, &scope)?;
        assert_eq!(core.heap.level(pi), level);
        assert_eq!(core.infer(pi)?, sort);
        if !application && last == prop {
            assert_eq!(core.caches.infer_pi.held(), 1);
        }
    }
    let second = core.heap.deepen(&empty, l1)?;
    let x1 = core.eval(x, &second)?;
    let warmed = core.caches.get(Side::Inferred, x1);
    assert_eq!(core.caches.get(Side::Type, x1), Val::NONE);
    let final_scope = if application {
        core.heap.deepen(&empty, x1)?
    } else {
        second
    };
    let goal = core.eval(final_term, &final_scope)?;
    let result = core.infer(goal)?;
    assert_eq!(warmed, x_type);
    Ok(result)
}

#[test]
fn warmed_pi_domain_preserves_depth_cliff_across_closure_levels() {
    assert_eq!(warmed_domain(2, false), Ok(Val(2)));
    assert_eq!(warmed_domain(1, false), Err(Code::DEPTH));
}

#[test]
fn warmed_app_domain_preserves_depth_cliff_across_closure_levels() {
    assert_eq!(warmed_domain(2, true), Ok(Val(2)));
    assert_eq!(warmed_domain(1, true), Err(Code::DEPTH));
}
