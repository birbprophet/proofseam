use alloc::format;
use alloc::string::String;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::Cell;
use super::helpers_test::wrapped_scope;
use super::{eval_twice, make_core, push_node, setup_base, term_of};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;
use crate::limits::Limits;

#[derive(Clone, Copy, Debug)]
enum Spine {
    Value,
    Body,
    Projection,
    Mixed,
}

fn shared_spine(
    tables: &mut Tables,
    prop: ExportId,
    name: NameId,
    shape: Spine,
    depth: u32,
) -> Made<TermId> {
    let var = push_node(tables, ExportNode::BVar(0))?;
    let mut term = var;
    if matches!(shape, Spine::Projection) {
        for _ in 0..3 {
            term = push_node(tables, ExportNode::Let(prop, term, var))?;
        }
    }
    for i in 0..depth {
        let step = match shape {
            Spine::Mixed if i % 3 == 0 => Spine::Body,
            Spine::Mixed if i % 3 == 1 => Spine::Value,
            _ => shape,
        };
        term = push_node(
            tables,
            match step {
                Spine::Value => ExportNode::Let(prop, term, var),
                Spine::Body => ExportNode::Let(prop, var, term),
                Spine::Projection | Spine::Mixed => ExportNode::Proj(name, i, term),
            },
        )?;
        let _ = push_node(tables, ExportNode::App(term, term))?;
    }
    term_of(tables, term)
}

#[test]
fn shared_spines_match_the_projection_model_at_exact_budgets() -> Made<()> {
    for (depth, max_depth) in [(12, 512), (512, 512), (32_770, 32_768)] {
        for shape in [Spine::Value, Spine::Body, Spine::Projection, Spine::Mixed] {
            let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
            let term = shared_spine(&mut tables, prop, name, shape, depth)?;
            let ty = term_of(&tables, prop)?;
            let indices = (0..depth).filter(|i| match shape {
                Spine::Projection => true,
                Spine::Mixed => i % 3 == 2,
                Spine::Value | Spine::Body => false,
            });
            let nodes = u32::try_from(indices.clone().count())
                .map_err(|_| "nodes")?
                .saturating_add(3);
            let frames = depth.saturating_add(if matches!(shape, Spine::Projection) {
                3
            } else {
                0
            });
            let work = u64::from(frames);
            for switches in [Switches::ALL, Switches::NONE] {
                let steps = work
                    .saturating_add(1)
                    .saturating_add(if switches == Switches::ALL { 1 } else { work });
                let run = |limits| {
                    let mut core = make_core(&tables, &library, limits, switches);
                    let scope = wrapped_scope(&mut core, ty, 1)?;
                    core.enter().map_err(|e| format!("{e:?}"))?;
                    let result = eval_twice(&mut core, term, &scope);
                    if limits.max_nodes == 3 {
                        assert_eq!(core.steps, 5);
                        assert_eq!(core.caches.recall.held(), 0);
                    }
                    assert_eq!(
                        (core.depth, core.heap.vars_len(), core.args.len()),
                        (1, 1, 0)
                    );
                    if let Ok((first, second, used)) = result {
                        assert_eq!((second, used), (first, steps));
                        assert_eq!(core.heap.size(), super::super::super::table::index(nodes));
                        let mut cur = first;
                        for i in indices.clone().rev() {
                            let Cell::Proj {
                                name: found,
                                idx,
                                value,
                            } = core.heap.cell(cur)
                            else {
                                return Err(format!("missing projection {i} in {shape:?}"));
                            };
                            assert_eq!((found, idx), (name, i));
                            cur = value;
                        }
                        assert_eq!(cur, core.heap.peek(&scope, 0));
                    }
                    Ok::<_, String>(result.map(|_| ()))
                };
                let exact = Limits {
                    max_steps: steps,
                    max_nodes: nodes.max(frames),
                    max_depth: 2,
                };
                assert_eq!(
                    run(Limits {
                        max_depth,
                        ..Limits::DEFAULT
                    })?,
                    Ok(())
                );
                assert_eq!(run(exact)?, Ok(()), "{shape:?} {depth} {switches:?}");
                assert_eq!(
                    run(Limits {
                        max_depth: 1,
                        ..exact
                    })?,
                    Err(Code::DEPTH)
                );
                assert_eq!(
                    run(Limits {
                        max_steps: steps.saturating_sub(1),
                        ..exact
                    })?,
                    Err(Code::STEPS)
                );
                for max_nodes in [3, exact.max_nodes.saturating_sub(1)] {
                    assert_eq!(
                        run(Limits { max_nodes, ..exact })?,
                        Err(Code::from(Fail::Nodes))
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn pending_and_speculative_spines_keep_each_logical_depth_check() -> Made<()> {
    for shape in [Spine::Value, Spine::Body, Spine::Projection, Spine::Mixed] {
        let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
        let term = shared_spine(&mut tables, prop, name, shape, 128)?;
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = make_core(
                &tables,
                &library,
                Limits {
                    max_depth: 4,
                    ..LIMITS
                },
                switches,
            );
            let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 1)?;
            for pending in [false, true] {
                if pending {
                    core.caches.begin_pending();
                }
                let before = core.steps;
                assert_eq!(core.attempt(16, |c| c.eval(term, &scope)), Ok(None));
                assert_eq!(core.steps.saturating_sub(before), 5);
                if pending {
                    assert_eq!(core.eval(term, &scope), Err(Code::DEPTH));
                    core.caches.end_pending();
                }
                assert_eq!(core.caches.recall.held(), 0);
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.heap.vars_len()),
                    (0, 0, 1)
                );
            }
            assert!(core.eval(term, &scope).is_ok());
        }
    }
    Ok(())
}
