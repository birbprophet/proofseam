use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Side, Switches};
use super::super::super::value::{Cell, Val};
use super::{BIG_LIMITS, TOP, base_tables, push_node, term_of};
use crate::expr::ExportNode;

#[test]
fn an_evaluated_ill_typed_binder_is_refused() -> Made<()> {
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let broken = push_node(&mut tables, ExportNode::Let(prop, ty0, prop))?;
    let library = Library::new(Vec::new());
    for (own, sound) in [(prop, true), (broken, false)] {
        for goal in [prop, broken] {
            let lam = push_node(&mut tables, ExportNode::Lam(own, prop))?;
            let pi = push_node(&mut tables, ExportNode::Forall(goal, ty0))?;
            let [own, goal, lam, pi] = [own, goal, lam, pi].map(|id| term_of(&tables, id));
            let (own, goal, lam, pi) = (own?, goal?, lam?, pi?);
            let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
            let expected = (|| -> Res<Val> {
                for term in [own, goal] {
                    let value = core.eval(term, &TOP)?;
                    let kind = core.infer(value)?;
                    assert_eq!(core.fixed.get(term), value);
                    assert_eq!(core.caches.get(Side::Inferred, value), kind);
                    assert_eq!(core.caches.get(Side::Type, value), Val::NONE);
                    assert!(matches!(core.heap.cell(kind), Cell::Sort(_)));
                }
                core.eval(pi, &TOP)
            })()
            .map_err(|e| format!("warm: {e:?}"))?;
            let found = core
                .check_goal(lam, &TOP, expected, false)
                .map_err(|code| code.fail(core.fault));
            if sound {
                assert!(found.is_ok(), "{found:?}");
            } else {
                assert!(matches!(found, Err(Fail::Mismatch(_))), "{found:?}");
            }
        }
    }
    Ok(())
}
