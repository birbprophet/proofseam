use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Cell, Scope, Val};
use super::super::inner_memo::Host as _;
use super::{BIG_LIMITS, TOP, base_tables, push_node, term_of};
use crate::expr::{ExportId, ExportNode};

const WIDTH: u32 = 5;

fn bind_all(core: &mut Core<'_>, values: [Val; 5]) -> Made<Scope> {
    values.iter().try_fold(TOP, |scope, &value| {
        core.heap
            .bind(&scope, value)
            .map_err(|e| format!("bind: {e:?}"))
    })
}

struct Binder {
    ty: TermId,
    lam: TermId,
    pi: TermId,
    goal: TermId,
    leaves: [TermId; 2],
}

fn binder(
    tables: &mut Tables,
    (ty, goal): (ExportId, ExportId),
    (body, kind): (ExportId, ExportId),
) -> Made<Binder> {
    let lam = push_node(tables, ExportNode::Lam(ty, body))?;
    let pi = push_node(tables, ExportNode::Forall(goal, kind))?;
    Ok(Binder {
        ty: term_of(tables, ty)?,
        lam: term_of(tables, lam)?,
        pi: term_of(tables, pi)?,
        goal: term_of(tables, goal)?,
        leaves: [term_of(tables, body)?, term_of(tables, kind)?],
    })
}

fn compounds(tables: &mut Tables, prop: ExportId, ty0: ExportId) -> Made<[ExportId; 2]> {
    let bound = push_node(tables, ExportNode::BVar(0))?;
    let identity = push_node(tables, ExportNode::Lam(ty0, bound))?;
    Ok([
        push_node(tables, ExportNode::App(identity, prop))?,
        push_node(tables, ExportNode::Let(prop, ty0, prop))?,
    ])
}

fn warm<'a>(tables: &'a Tables, library: &'a Library, binder: &Binder) -> Made<(Core<'a>, Val)> {
    let mut core = Core::new(tables, library, BIG_LIMITS, Switches::ALL, true, None);
    let expected = (|| -> Res<Val> {
        let [body, kind] = binder.leaves;
        for term in [body, kind, binder.ty, binder.goal] {
            let value = core.eval(term, &TOP)?;
            core.infer(value)?;
            assert_eq!(core.fixed.get(term), value);
            let kind = core.caches.get(Side::Type, value);
            assert!(matches!(core.heap.cell(kind), Cell::Sort(_)));
        }
        core.eval(binder.pi, &TOP)
    })()
    .map_err(|e| format!("warm: {e:?}"))?;
    Ok((core, expected))
}

type Run = fn(&mut Core<'_>, &Binder, Val) -> Res<()>;

fn whole(core: &mut Core<'_>, binder: &Binder, expected: Val) -> Res<()> {
    core.check_goal(binder.lam, &TOP, expected, false).map(drop)
}

fn domain_alone(core: &mut Core<'_>, binder: &Binder, _: Val) -> Res<()> {
    let (_, own) = core.check_sort(binder.ty, &TOP, true)?;
    core.expect(own, binder.goal, &TOP)
}

fn cliffs(tables: &Tables, library: &Library, binder: &Binder, run: Run) -> Made<[u64; 2]> {
    let mut found = [0_u64; 2];
    for (at, least) in found.iter_mut().enumerate() {
        *least = u64::MAX;
        for limit in 0..64_u32 {
            let (mut core, expected) = warm(tables, library, binder)?;
            if at == 0 {
                core.ceiling = core.steps.wrapping_add(u64::from(limit));
            } else {
                core.limits.max_depth = core.depth.wrapping_add(limit);
            }
            if run(&mut core, binder, expected).is_ok() {
                *least = u64::from(limit);
                break;
            }
        }
    }
    Ok(found)
}

#[test]
fn an_evaluated_compound_binder_still_pays_for_its_check() -> Made<()> {
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let [applied, _] = compounds(&mut tables, prop, ty0)?;
    let leaf = binder(&mut tables, (prop, prop), (prop, ty0))?;
    let compound = binder(&mut tables, (applied, applied), (prop, ty0))?;
    let library = Library::new(Vec::new());
    let (core, _) = warm(&tables, &library, &leaf)?;
    assert!(core.stands((leaf.ty, &TOP), (leaf.goal, &TOP)).is_some());
    let (core, _) = warm(&tables, &library, &compound)?;
    assert_eq!(
        core.stands((compound.ty, &TOP), (compound.goal, &TOP)),
        None
    );
    let [leaf_steps, leaf_depth] = cliffs(&tables, &library, &leaf, whole)?;
    let [own_steps, own_depth] = cliffs(&tables, &library, &compound, domain_alone)?;
    let [all_steps, all_depth] = cliffs(&tables, &library, &compound, whole)?;
    assert!(own_steps > 0 && own_depth > 0, "{own_steps} {own_depth}");
    assert_eq!(all_steps, leaf_steps.wrapping_add(own_steps));
    assert_eq!(all_depth, leaf_depth.wrapping_add(own_depth));
    Ok(())
}

#[test]
fn an_evaluated_ill_typed_binder_is_refused() -> Made<()> {
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let [_, broken] = compounds(&mut tables, prop, ty0)?;
    let library = Library::new(Vec::new());
    for goal in [prop, broken] {
        let binder = binder(&mut tables, (broken, goal), (prop, ty0))?;
        let (mut core, expected) = warm(&tables, &library, &binder)?;
        assert_eq!(core.stands((binder.ty, &TOP), (binder.goal, &TOP)), None);
        for run in [domain_alone, whole] {
            let found = run(&mut core, &binder, expected).map_err(|code| code.fail(core.fault));
            assert!(matches!(found, Err(Fail::Mismatch(_))), "{found:?}");
        }
    }
    Ok(())
}

#[test]
fn a_standing_binder_is_exactly_a_free_check_and_a_free_match() -> Made<()> {
    let (mut tables, prop, ty0, ty1) = base_tables(BIG_LIMITS)?;
    let mut exports = [prop, ty0, ty1].to_vec();
    for idx in 0..WIDTH {
        exports.push(push_node(&mut tables, ExportNode::BVar(idx))?);
    }
    exports.extend(compounds(&mut tables, prop, ty0)?);
    let terms = exports
        .iter()
        .map(|&id| term_of(&tables, id))
        .collect::<Made<Vec<_>>>()?;
    let sorts = [term_of(&tables, prop)?, term_of(&tables, ty0)?];
    let library = Library::new(Vec::new());
    let (mut stood, mut refused, mut matched) = (0_usize, 0_usize, 0_usize);
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
        let [small, large] = sorts.map(|term| core.eval(term, &TOP));
        let small = small.map_err(|e| format!("prop: {e:?}"))?;
        let large = large.map_err(|e| format!("type: {e:?}"))?;
        let mut local = |level, ty| {
            core.heap
                .local(level, ty)
                .map_err(|e| format!("local: {e:?}"))
        };
        let (a, b) = (local(1, large)?, local(2, large)?);
        let (p, x) = (local(3, small)?, local(4, a)?);
        let scopes = [
            bind_all(&mut core, [a, b, p, x, small])?,
            bind_all(&mut core, [b, a, p, x, small])?,
            bind_all(&mut core, [x, a, small, p, b])?,
        ];
        for &term in &terms {
            if let Ok(value) = core.eval(term, &TOP) {
                core.infer(value).map_err(|e| format!("infer: {e:?}"))?;
            }
        }
        for round in 0..2 {
            for (own, scope) in terms
                .iter()
                .flat_map(|t| scopes.iter().map(move |s| (*t, s)))
            {
                for (goal, frame) in terms
                    .iter()
                    .flat_map(|t| scopes.iter().map(move |s| (*t, s)))
                {
                    let label = format!("{switches:?} {round} {own:?} {goal:?}");
                    let found = core.stands((own, scope), (goal, frame));
                    let before = (core.steps, core.depth, core.heap.size());
                    let checked = core.check_sort(own, scope, true).and_then(|(_, value)| {
                        core.expect(value, goal, frame)?;
                        Ok(value)
                    });
                    let after = (core.steps, core.depth, core.heap.size());
                    matched = matched.wrapping_add(usize::from(checked.is_ok()));
                    if let Some(value) = found {
                        assert_eq!(checked, Ok(value), "{label}");
                        assert_eq!(before, after, "{label}");
                        stood = stood.wrapping_add(1);
                    } else {
                        refused = refused.wrapping_add(1);
                    }
                }
            }
        }
    }
    assert!(
        stood > 200 && refused > 1000 && matched >= stood,
        "{stood} stood, {refused} refused, {matched} matched"
    );
    Ok(())
}
