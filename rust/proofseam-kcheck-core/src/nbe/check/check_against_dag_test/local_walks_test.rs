use alloc::collections::BTreeSet;
use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{Made, Random};
use super::super::super::state::{Core, Switches};
use super::super::super::table::{hash1, pair};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::inner_memo::{self, Far};
use super::{BIG_LIMITS, TOP, assert_clean, base_tables, exact_cliffs, push_node, snap, term_of};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;

fn exact_local(
    core: &Core<'_>,
    term: TermId,
    depth: u32,
    visit: &mut impl FnMut(TermId, u32) -> bool,
) -> bool {
    if !visit(term, depth) {
        return false;
    }
    let mut check = |child, d| exact_local(core, child, d, visit);
    let inner = depth.saturating_add(1);
    match core.node(term) {
        Node::BVar(idx) => idx == depth,
        Node::Lam(t, b, _) | Node::Pi(t, b, _) => check(t, depth) || check(b, inner),
        Node::Let(t, v, b) => check(t, depth) || check(v, depth) || check(b, inner),
        Node::App(f, x, _) => check(f, depth) || check(x, depth),
        Node::Proj { value, .. } => check(value, depth),
        _ => false,
    }
}

#[test]
fn local_dependencies_match_exhaustive_dag_walks() -> Made<()> {
    let lib = Library::new(Vec::new());
    for seed in 0..64 {
        let mut rng = Random::new(seed);
        let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
        let depth = rng.pick(&[0_u32, 1, 30, 31, 32, 63, 127])?;
        let mut terms = vec![prop];
        for idx in [0, 1, 30, 31, 32, 64, 129, depth, depth.saturating_add(1)] {
            terms.push(push_node(&mut tables, ExportNode::BVar(idx))?);
        }
        let shared = *terms.last().ok_or("shared")?;
        let nested = push_node(&mut tables, ExportNode::Lam(prop, shared))?;
        terms.push(push_node(&mut tables, ExportNode::App(shared, nested))?);
        for _ in 0..48 {
            let a = rng.pick(&terms)?;
            let b = rng.pick(&terms)?;
            let node = match rng.below(6) {
                0 => ExportNode::Lam(a, b),
                1 => ExportNode::Forall(a, b),
                2 => ExportNode::Let(a, rng.pick(&terms)?, b),
                3 => ExportNode::Proj(NameId(0), 0, a),
                4 => ExportNode::App(a, a),
                _ => ExportNode::App(a, b),
            };
            terms.push(push_node(&mut tables, node)?);
        }
        let mut roots = Vec::new();
        for mut term in terms {
            for _ in 0..depth {
                term = push_node(&mut tables, ExportNode::Lam(prop, term))?;
            }
            roots.push(term_of(&tables, term)?);
        }
        let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        for term in roots {
            assert_eq!(
                inner_memo::uses_local(&core.heap, term),
                exact_local(&core, term, 0, &mut |_, _| true),
                "seed={seed} depth={depth} term={term:?}"
            );
        }
    }
    Ok(())
}

fn wrap_local(tables: &mut Tables, prop: ExportId, mut term: ExportId) -> Made<TermId> {
    for _ in 0..32 {
        term = push_node(tables, ExportNode::Lam(prop, term))?;
    }
    term_of(tables, term)
}

#[test]
fn wide_local_walks_match_exact_term_depth_sets() -> Made<()> {
    let lib = Library::new(Vec::new());
    for width in [2, 16] {
        for depth in [30, 31, 40] {
            let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
            let inner = push_node(&mut tables, ExportNode::Lam(ty, prop))?;
            let combine = push_node(&mut tables, ExportNode::Lam(ty, inner))?;
            let leaf = push_node(&mut tables, ExportNode::BVar(33))?;
            let mut layer = vec![leaf; width];
            for _ in 0..depth {
                let mut right = layer.clone();
                right.rotate_left(3_usize.wrapping_rem(width));
                for (left, right) in layer.iter_mut().zip(right) {
                    let partial = push_node(&mut tables, ExportNode::App(combine, *left))?;
                    *left = push_node(&mut tables, ExportNode::App(partial, right))?;
                }
            }
            let tail = layer.into_iter().try_fold(prop, |acc, item| {
                push_node(&mut tables, ExportNode::App(acc, item))
            })?;
            let nested = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
            let both = push_node(&mut tables, ExportNode::App(tail, nested))?;
            let absent = wrap_local(&mut tables, prop, tail)?;
            let present = wrap_local(&mut tables, prop, both)?;
            let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
            for (term, used) in [(absent, false), (present, true)] {
                let mut seen = BTreeSet::new();
                let model = exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d)));
                assert_eq!(model, used);
                assert_eq!(
                    inner_memo::uses_local(&core.heap, term),
                    model,
                    "{width} {depth}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn colliding_local_keys_wrap_and_rehash_without_hiding_a_reference() -> Made<()> {
    let lib = Library::new(Vec::new());
    let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
    let mut tail = prop;
    let mut count = 0_usize;
    let mut roots = Vec::new();
    for _ in 0..65_536 {
        let index = if count == 129 { 32 } else { 33 };
        let leaf = push_node(&mut tables, ExportNode::BVar(index))?;
        let id = term_of(&tables, leaf)?;
        if hash1(pair(id.0.wrapping_add(1), 32)) & 255 != 255 {
            continue;
        }
        let shared = push_node(&mut tables, ExportNode::App(leaf, leaf))?;
        tail = push_node(&mut tables, ExportNode::App(tail, shared))?;
        count = count.saturating_add(1);
        if matches!(count, 64 | 65 | 129 | 130) {
            roots.push((wrap_local(&mut tables, prop, tail)?, index == 32));
        }
        if count == 130 {
            break;
        }
    }
    assert_eq!(count, 130);
    let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
    for (term, used) in roots {
        let mut seen = BTreeSet::new();
        let model = exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d)));
        assert_eq!(model, used);
        assert_eq!(inner_memo::uses_local(&core.heap, term), model);
    }
    Ok(())
}

#[test]
fn shared_walk_growth_matches_unique_keys_and_fails_closed() -> Made<()> {
    let lib = Library::new(Vec::new());
    for diamonds in [63_usize, 64, 65, 128, 129, 257] {
        let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(33))?;
        for _ in 0..diamonds {
            tail = push_node(&mut tables, ExportNode::App(tail, tail))?;
        }
        let term = wrap_local(&mut tables, prop, tail)?;
        let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        let mut seen = BTreeSet::new();
        assert!(!exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d))));
        let mut sizes = Vec::new();
        assert!(!inner_memo::uses_local_with(
            &core.heap,
            term,
            |words, n| {
                sizes.push(words.len().saturating_add(n));
                words.try_reserve_exact(n).ok()
            }
        ));
        let expected: Vec<_> = [256, 512, 1024]
            .into_iter()
            .filter(|&size| size < diamonds.saturating_mul(4))
            .collect();
        assert_eq!(sizes, expected);
        for fail in sizes {
            assert!(inner_memo::uses_local_with(&core.heap, term, |words, n| {
                let requested = if words.len().saturating_add(n) == fail {
                    usize::MAX
                } else {
                    n
                };
                words.try_reserve_exact(requested).ok()
            }));
        }
    }
    Ok(())
}

#[test]
fn shared_diamonds_and_exhausted_walks_preserve_local_dependencies() -> Made<()> {
    let lib = Library::new(Vec::new());
    let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
    let mut roots = Vec::new();
    for idx in [32, 33] {
        let mut diamond = push_node(&mut tables, ExportNode::BVar(idx))?;
        for _ in 0..24 {
            diamond = push_node(&mut tables, ExportNode::App(diamond, diamond))?;
        }
        let mut deep = push_node(&mut tables, ExportNode::BVar(idx))?;
        for _ in 0..65_536 {
            if idx == 33 {
                let _ = push_node(&mut tables, ExportNode::App(deep, deep))?;
            }
            deep = push_node(&mut tables, ExportNode::Proj(NameId(0), 0, deep))?;
        }
        for _ in 0..32 {
            diamond = push_node(&mut tables, ExportNode::Lam(prop, diamond))?;
            deep = push_node(&mut tables, ExportNode::Lam(prop, deep))?;
        }
        roots.push((
            term_of(&tables, diamond)?,
            term_of(&tables, deep)?,
            idx == 32,
        ));
    }
    let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
    for (diamond, deep, used) in roots {
        assert_eq!(inner_memo::uses_local(&core.heap, diamond), used);
        assert!(inner_memo::uses_local(&core.heap, deep));
        if !used {
            let mut peak = 0;
            assert!(inner_memo::uses_local_with(&core.heap, deep, |words, n| {
                peak = peak.max(words.len().saturating_add(n));
                words.try_reserve_exact(n).ok()
            }));
            assert_eq!(peak, 1 << 17);
        }
    }
    Ok(())
}

fn local_tail(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    n: u32,
    diamonds: u32,
) -> Made<Vec<(TermId, TermId)>> {
    let mut tail = push_node(tables, ExportNode::BVar(n.saturating_add(64)))?;
    let mut pi = ty;
    let inner = push_node(tables, ExportNode::Lam(ty, prop))?;
    let combine = push_node(tables, ExportNode::Lam(ty, inner))?;
    for _ in 0..diamonds {
        let left = push_node(tables, ExportNode::App(combine, tail))?;
        tail = push_node(tables, ExportNode::App(left, tail))?;
    }
    for _ in 0..n {
        tail = push_node(tables, ExportNode::Lam(prop, tail))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let mut wrappers = Vec::new();
    for _ in 0..4 {
        let dom = push_node(tables, ExportNode::Forall(prop, prop))?;
        let wrapper = push_node(tables, ExportNode::Lam(dom, tail))?;
        let goal = push_node(tables, ExportNode::Forall(dom, pi))?;
        wrappers.push((term_of(tables, wrapper)?, term_of(tables, goal)?));
    }
    Ok(wrappers)
}

#[test]
fn local_tail_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (n, diamonds, all, none, main) in [
        (
            2047,
            0,
            (2070, 4161, 3),
            (32_797, 16_450, 3),
            (2070, 4161, 3),
        ),
        (
            2048,
            0,
            (2071, 4163, 3),
            (32_813, 16_458, 3),
            (8215, 16_458, 3),
        ),
        (64, 9, (102, 197, 11), (35_817, 594, 12), (102, 197, 11)),
        (64, 10, (103, 197, 12), (70_633, 594, 13), (325, 588, 12)),
    ] {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let wrappers = local_tail(&mut tables, prop, ty, n, diamonds)?;
        let prop = term_of(&tables, prop)?;
        let run = |core: &mut Core<'_>| -> Res<()> {
            let value = core.eval(prop, &TOP)?;
            let mut scope = TOP;
            for _ in 0..64 {
                scope = core.heap.deepen(&scope, value)?;
            }
            for &(wrapper, goal) in &wrappers {
                let expected = core.eval(goal, &scope)?;
                let before = snap(core);
                let result = core.check_goal(wrapper, &scope, expected, false);
                assert_clean(core, before, "local tail");
                result?;
            }
            Ok(())
        };
        exact_cliffs(&tables, &lib, run, all, none, main);
        let mut core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        for _ in 0..2 {
            let before = core.steps;
            run(&mut core).map_err(|e| format!("{e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), all.0);
            let far = core.caches.far.iter().flatten();
            assert_eq!(far.clone().map(Far::held).sum::<usize>(), 1);
            assert!(far.map(Far::size).sum::<usize>() <= 33_556);
            core.reset();
            assert!(core.caches.far.iter().flatten().all(|m| m.held() == 0));
        }
    }
    Ok(())
}
