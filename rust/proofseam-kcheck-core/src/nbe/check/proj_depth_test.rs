mod chains_and_controls_test;
mod speculative_and_monotonicity_test;
mod unwind_and_elided_test;

use alloc::format;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use crate::level::NameId;
use crate::limits::Limits;

const REC_SCRIPT: &str = "\
(data S () 0 0 0 r Type ((S.mk 1 (-> S S)))\n\
 ((S.rec (u) n 1 1 ((m (-> S (S u))) (i (! (x S) (ih (m x)) (m (S.mk x)))))\n\
  (! (t S) (m t)) ((S.mk 1 (\\ (x S) (i x ((@ S.rec u) m i x))))))))\n\
(axiom a () S)\n\
(axiom b () S)\n\
(def aAlias () S a)\n\
(axiom f () (-> S S))\n";

fn with_core<T>(
    script: &Script,
    limits: Limits,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = Err(Fail::Invalid.into());
    session
        .checker
        .inside(&mut session.own.store, |base| {
            let mut core = Core::new(base.tables, base.library, limits, switches, base.v320, None);
            core.look_back(base.visible);
            out = work(&mut core);
            assert_eq!(
                (
                    core.depth,
                    core.elided_depth,
                    core.outer_eval_frames,
                    core.args.len(),
                    core.heap.vars_len()
                ),
                (0, 0, 0, 0, 0)
            );
            assert!(!core.speculating);
        })
        .map_err(|err| format!("{err:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn const_term(core: &mut Core<'_>, text: &str) -> Res<TermId> {
    let name = named(core, text)?;
    core.make(Node::Const { name, levels: 0 })
}

fn const_val(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn proj_term_chain(
    core: &mut Core<'_>,
    name: NameId,
    mut cur: TermId,
    depth: usize,
) -> Res<TermId> {
    for _ in 0..depth {
        cur = core.make(Node::Proj {
            name,
            idx: 0,
            value: cur,
        })?;
    }
    Ok(cur)
}

fn proj_val_chain(core: &mut Core<'_>, name: NameId, mut cur: Val, depth: usize) -> Res<Val> {
    for _ in 0..depth {
        cur = core.heap.make(Cell::Proj {
            name,
            idx: 0,
            value: cur,
        })?;
    }
    Ok(cur)
}

#[test]
fn import_proj_nodes_failure_never_leaks_depth_or_frames() -> Made<()> {
    use super::super::super::expr::ExportNode;
    use super::super::tables::Tables;
    let limits = Limits {
        max_depth: 16,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    let mut tables = Tables::new(limits, limits.max_nodes);
    let s_name = tables.intern_name("S").ok_or("intern S")?;
    let a_name = tables.intern_name("a").ok_or("intern a")?;
    let empty = tables.intern_levels(&[]).ok_or("empty levels")?;
    let mut cur = tables
        .push_export(ExportNode::Const(a_name, empty))
        .ok_or("push a")?;
    for _ in 0..24 {
        cur = tables
            .push_export(ExportNode::Proj(s_name, 0, cur))
            .ok_or("push proj")?;
    }
    let root = tables
        .resolve_export(cur)
        .map(|id| TermId(id.0))
        .ok_or("resolve root")?;
    let library = super::super::library::Library::new(alloc::vec::Vec::new());
    for persist in [false, true] {
        let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
        core.limits.max_nodes = 8;
        assert_eq!(core.import_at(root, persist), Err(Fail::Nodes.into()));
        assert_eq!(
            (core.depth, core.elided_depth, core.outer_eval_frames),
            (0, 0, 0)
        );
    }
    Ok(())
}
