use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, SCRATCH, TermId};
use super::super::value::Cell;
use super::{BoundPrefix, Subst, count, fvar_val, instantiate_at};
use crate::expr::ExportNode;
use crate::limits::Limits;

struct Trace {
    nodes: Vec<Node>,
    domains: Vec<TermId>,
    steps: [u64; 2],
    sizes: [usize; 4],
}

fn balanced(core: &Core<'_>) {
    assert_eq!(
        (
            core.depth,
            core.elided_depth,
            core.outer_eval_frames,
            core.heap.vars_len()
        ),
        (0, 0, 0, 0)
    );
}

fn trace(switches: Switches, isolated: bool, width: u32, mixed: bool) -> Res<Trace> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
    let sort = core.make(Node::Sort(core.levels.zero()))?;
    let ty = core.sort(core.levels.zero())?;
    let near = core.make(Node::BVar(0))?;
    let mut dag = core.make(Node::BVar(width))?;
    if mixed {
        dag = core.app(dag, near)?;
    }
    for _ in 0..48 {
        dag = core.app(dag, dag)?;
    }
    let mut terms = vec![dag];
    for at in 0..width {
        dag = core.make(match at % 3 {
            0 => Node::pi(sort, dag),
            1 => Node::lam(sort, dag),
            _ => Node::Let(sort, sort, dag),
        })?;
        terms.push(dag);
    }
    let mut subst = Subst::new(&core, 0, None);
    subst.bound.push(core.var_val(sort, ty)?);
    for &term in terms.iter().rev() {
        let domain = if isolated {
            core.quote_map.begin();
            instantiate_at(&mut core, term, &mut subst, 0)?
        } else {
            subst.instantiate_in_frame(&mut core, term)?
        };
        subst.bound.push(core.var_val(domain, ty)?);
    }
    let opened = core.steps;
    let domains = if isolated {
        let mut ids = Vec::new();
        let mut domains = Vec::new();
        for &var in &subst.bound {
            let written = core.var_type(var)?;
            domains.push(core.abstracted(written, &ids)?);
            ids.push(fvar_val(&core, var)?.0);
        }
        domains
    } else {
        BoundPrefix::build(&mut core, &subst.bound)?.domains
    };
    assert!(domains.iter().skip(1).copied().eq(terms.into_iter().rev()));
    balanced(&core);
    let nodes = (0..count(core.heap.terms.scratch_len())?)
        .map(|at| core.node(TermId(SCRATCH | at)))
        .collect();
    Ok(Trace {
        nodes,
        domains,
        steps: [opened, core.steps.saturating_sub(opened)],
        sizes: [
            core.heap.size(),
            core.heap.tables_size(),
            core.quote_map.size(),
            core.import_cache.size(),
        ],
    })
}

#[test]
fn shared_telescope_round_trips_match_isolated_walks_and_budgets() -> Res<()> {
    for width in [1, 16, 32, 129] {
        for mixed in [false, true] {
            let plain = trace(Switches::NONE, true, width, mixed)?;
            for switches in [
                Switches::ALL,
                Switches::NONE,
                Switches(1 << 7),
                Switches(u32::MAX ^ (1 << 7)),
            ] {
                let isolated = trace(switches, true, width, mixed)?;
                let shared = trace(switches, false, width, mixed)?;
                assert_eq!(shared.nodes, isolated.nodes);
                assert_eq!(shared.domains, isolated.domains);
                assert_eq!(shared.domains, plain.domains);
                assert_eq!(shared.nodes, plain.nodes);
                assert!(
                    shared
                        .sizes
                        .iter()
                        .zip(isolated.sizes)
                        .all(|(&got, old)| got <= old),
                    "width={width} mixed={mixed} enabled={} shared={:?} isolated={:?}",
                    switches.has(7),
                    shared.sizes,
                    isolated.sizes
                );
                for ((got, old), none) in shared
                    .steps
                    .into_iter()
                    .zip(isolated.steps)
                    .zip(plain.steps)
                {
                    assert!(got <= old && got <= none);
                    if !switches.has(7) {
                        assert_eq!(got, old);
                    } else if !mixed {
                        assert!(got < old);
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn prefix_keeps_future_locals_and_full_width_indices_distinct() -> Res<()> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        let sort = core.make(Node::Sort(core.levels.zero()))?;
        let ty = core.sort(core.levels.zero())?;
        let a = core.var_val(sort, ty)?;
        let b = core.var_val(sort, ty)?;
        let c = core.var_val(sort, ty)?;
        let d = core.var_val(sort, ty)?;
        let pair = core.app(a, b)?;
        let nested = core.make(Node::pi(sort, pair))?;
        core.var_types.insert(fvar_val(&core, b)?.0, nested);
        core.var_types.insert(fvar_val(&core, c)?.0, pair);
        core.var_types.insert(fvar_val(&core, d)?.0, pair);
        for vars in [[a, b, c, d], [a, b, a, d], [a, c, b, d]] {
            let prefix = BoundPrefix::build(&mut core, &vars)?;
            let mut ids = Vec::new();
            for (var, &domain) in vars.into_iter().zip(prefix.domains()) {
                let original = core.var_type(var)?;
                assert_eq!(domain, core.abstracted(original, &ids)?);
                ids.push(fvar_val(&core, var)?.0);
            }
        }
        let mut subst = Subst::new(&core, 0, None);
        let index = core.make(Node::BVar(0))?;
        let mut deep = a;
        for _ in 0..=u16::MAX {
            deep = core.make(Node::pi(sort, deep))?;
        }
        let id = fvar_val(&core, a)?.0;
        let mut memo = super::TelescopeMemo::new();
        for (n, last) in [(1, b), (65535, c), (65536, d), (65537, a)] {
            subst.bound.resize(n, a);
            *subst.bound.last_mut().ok_or(Fail::Invalid)? = last;
            assert_eq!(subst.instantiate_in_frame(&mut core, index)?, last);
            let mut ids = vec![fvar_val(&core, b)?.0; n];
            *ids.first_mut().ok_or(Fail::Invalid)? = id;
            let lookup = super::LocalIndex::build(&ids)?;
            let view = super::BinderView {
                locals: &ids,
                min_level: super::Reach::EMPTY,
                lookup: lookup.as_ref(),
                outer: None,
            };
            memo.binder(&mut core, n, deep);
            let got = core.abstract_in(deep, view, 0, &mut memo)?;
            assert_eq!(got, core.abstracted(deep, &ids)?);
            balanced(&core);
        }
    }
    Ok(())
}

#[test]
fn growing_prefix_matches_de_bruijn_offsets_across_depth_ranges() -> Res<()> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        let sort = core.make(Node::Sort(core.levels.zero()))?;
        let ty = core.sort(core.levels.zero())?;
        let first = core.var_val(sort, ty)?;
        let second = core.var_val(sort, ty)?;
        let mut ids = Vec::new();
        let mut memo = super::TelescopeMemo::new();
        for (offset, var) in [(0, first), (1, second)] {
            ids.push(fvar_val(&core, var)?.0);
            let view = super::BinderView {
                locals: &ids,
                min_level: super::Reach::EMPTY,
                lookup: None,
                outer: None,
            };
            memo.binder(&mut core, ids.len(), first);
            for depth in [
                0_u32,
                1,
                32_766,
                32_767,
                65_535,
                0x7fff_fffe,
                0x7fff_ffff,
                0x8000_ffff,
                0xffff_fffd,
            ] {
                let index = depth.checked_add(offset).ok_or(Fail::Nodes)?;
                let before = core.steps;
                for _ in 0..2 {
                    let result = core.abstract_in(first, view, depth, &mut memo)?;
                    assert_eq!(core.node(result), Node::BVar(index));
                }
                let steps = if depth < 0x7fff_ffff { 1 } else { 2 };
                assert_eq!(core.steps.checked_sub(before), Some(steps));
            }
            balanced(&core);
        }
    }
    Ok(())
}

fn deep_walk(switches: Switches, instantiate: bool, warm: bool) -> Res<(usize, usize)> {
    const DEPTH: u32 = 210_000;
    let limits = Limits {
        max_depth: DEPTH + 1,
        ..Limits::DEFAULT
    };
    let tables = Tables::new(limits, 1);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    if warm {
        let sort = core.make(Node::Sort(core.levels.zero()))?;
        let ty = core.sort(core.levels.zero())?;
        let first = core.var_val(sort, ty)?;
        let id = fvar_val(&core, first)?.0;
        let mut term = first;
        for _ in 0..100_000 {
            term = core.make(Node::pi(sort, term))?;
        }
        core.abstracted(term, &[id])?;
        assert_eq!(core.steps, 100_001);
        balanced(&core);
        core.reset();
        assert_eq!(core.quote_map.size(), 262_144);
        assert_eq!(core.quote_map.held(), 0);
    }
    let start = core.steps;
    let sort = core.make(Node::Sort(core.levels.zero()))?;
    let ty = core.sort(core.levels.zero())?;
    let first = core.var_val(sort, ty)?;
    let mut term = if instantiate {
        core.make(Node::BVar(DEPTH))?
    } else {
        first
    };
    for _ in 0..DEPTH {
        term = core.make(Node::pi(sort, term))?;
    }
    let mut result = if instantiate {
        super::instantiate_in_frame(&mut core, term, &[first], 0, None)?
    } else {
        let second = core.var_val(term, ty)?;
        let prefix = BoundPrefix::build(&mut core, &[first, second])?;
        assert_eq!(prefix.domains().first(), Some(&sort));
        *prefix.domains().get(1).ok_or(Fail::Invalid)?
    };
    for _ in 0..DEPTH {
        let Node::Pi(domain, body, _) = core.node(result) else {
            return Err(Fail::Invalid.into());
        };
        assert_eq!(domain, sort);
        result = body;
    }
    if instantiate {
        assert_eq!(result, first);
    } else {
        assert_eq!(core.node(result), Node::BVar(DEPTH));
    }
    balanced(&core);
    assert_eq!(core.steps.checked_sub(start), Some(u64::from(DEPTH) + 1));
    let sizes = (core.heap.size(), core.heap.terms.scratch_len());
    assert_eq!(core.quote_map.size(), 524_288);
    assert_eq!(core.quote_map.held(), 210_001);
    core.reset();
    assert_eq!(core.quote_map.size(), 0);
    Ok(sizes)
}

#[test]
fn deep_prefix_and_instantiation_match_without_retaining_overflow() -> Res<()> {
    extern crate std;
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            for instantiate in [false, true] {
                for warm in [false, true] {
                    assert_eq!(
                        deep_walk(Switches::ALL, instantiate, warm)?,
                        deep_walk(Switches::NONE, instantiate, warm)?
                    );
                }
            }
            Ok(())
        })
        .map_err(|_| Fail::Nodes)?
        .join()
        .map_err(|_| Fail::Invalid)?
}

#[test]
fn interrupted_telescope_and_projection_walks_restore_frames() -> Res<()> {
    let mut tables = Tables::new(Limits::DEFAULT, 64);
    let name = tables.intern_name("S").ok_or(Fail::Invalid)?;
    let mut term = tables
        .push_export(ExportNode::Sort(tables.levels.zero()))
        .ok_or(Fail::Invalid)?;
    for _ in 0..24 {
        term = tables
            .push_export(ExportNode::Proj(name, 0, term))
            .ok_or(Fail::Invalid)?;
    }
    let root = TermId(tables.resolve_export(term).ok_or(Fail::Invalid)?.0);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        for budget in [0, 1, 3, 12, 22] {
            core.reset();
            let mut value = core.sort(core.levels.zero())?;
            for _ in 0..24 {
                value = core.heap.make(Cell::Proj {
                    name,
                    idx: 0,
                    value,
                })?;
            }
            let loose = core.make(Node::BVar(1))?;
            let dom = core.make(Node::app(root, loose))?;
            assert_eq!(core.attempt(budget, |c| c.imported(root))?, None);
            balanced(&core);
            assert_eq!(core.attempt(budget, |c| c.quote(value))?, None);
            balanced(&core);
            let mut subst = Subst::new(&core, 0, None);
            assert_eq!(
                core.attempt(budget, |c| subst.instantiate_in_frame(c, dom))?,
                None
            );
            balanced(&core);
            assert_eq!(
                subst.instantiate_in_frame(&mut core, dom),
                Err(Code::from(Fail::Loose))
            );
            balanced(&core);
            assert_eq!(core.quote(value)?, core.imported(root)?);
            core.reset();
            assert_eq!((core.quote_map.held(), core.import_cache.held()), (0, 0));
        }
    }
    Ok(())
}
