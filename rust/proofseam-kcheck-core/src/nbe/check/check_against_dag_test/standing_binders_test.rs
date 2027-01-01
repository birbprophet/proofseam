use alloc::format;
use alloc::vec::Vec;

use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::value::{Scope, Val};
use super::super::inner_memo::Host as _;
use super::{BIG_LIMITS, TOP, base_tables, push_node, term_of};
use crate::expr::ExportNode;

const WIDTH: u32 = 5;

fn bind_all(core: &mut Core<'_>, values: [Val; 5]) -> Made<Scope> {
    values.iter().try_fold(TOP, |scope, &value| {
        core.heap
            .bind(&scope, value)
            .map_err(|e| format!("bind: {e:?}"))
    })
}

#[test]
fn a_standing_binder_is_exactly_a_free_check_and_a_free_match() -> Made<()> {
    let (mut tables, prop, ty0, ty1) = base_tables(BIG_LIMITS)?;
    let mut exports = [prop, ty0, ty1].to_vec();
    for idx in 0..WIDTH {
        exports.push(push_node(&mut tables, ExportNode::BVar(idx))?);
    }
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
