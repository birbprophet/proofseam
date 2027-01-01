#[path = "inner_memo_test/buffer_and_arena_test.rs"]
mod buffer_and_arena_test;
#[path = "inner_memo_test/capture_and_pressure_test.rs"]
mod capture_and_pressure_test;
#[path = "inner_memo_test/far_suffix_cache_test.rs"]
mod far_suffix_cache_test;
#[path = "inner_memo_test/far_suffix_cliffs_test.rs"]
mod far_suffix_cliffs_test;
#[path = "inner_memo_test/saturation_and_local_cache_test.rs"]
mod saturation_and_local_cache_test;

use alloc::vec::Vec;

use super::{Fail, Far, FitProbe, Host, Res, Scope, TermId, Val, memoized};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::nbe::library::Library;
use crate::nbe::model::script::LIMITS;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;

fn capture_term(tables: &mut Tables, range: u32) -> Res<TermId> {
    let near = tables
        .push_export(ExportNode::BVar(30))
        .ok_or(Fail::Nodes)?;
    let last = tables
        .push_export(ExportNode::BVar(range.saturating_sub(1)))
        .ok_or(Fail::Nodes)?;
    let app = tables
        .push_export(ExportNode::App(near, last))
        .ok_or(Fail::Nodes)?;
    Ok(TermId(tables.resolve_export(app).ok_or(Fail::Invalid)?.0))
}

fn probe(
    core: &mut Core<'_>,
    term: TermId,
    scope: &Scope,
    goal: Option<&Scope>,
    commit: bool,
) -> Res<bool> {
    memoized(core, goal.is_none(), |core, missed| {
        let (heap, _, far) = core.memo(goal.is_none()).ok_or(Fail::Invalid)?;
        match far.probe(heap, term, scope, goal.map(|frame| (term, frame))) {
            FitProbe::Hit => Ok(true),
            FitProbe::Miss(key) => {
                missed.push(key);
                if commit {
                    Ok(false)
                } else {
                    Err(Fail::Invalid.into())
                }
            }
            FitProbe::Skip => Err(Fail::Nodes.into()),
        }
    })
}

fn direct(core: &mut Core<'_>, depth: u32, value: Val, changed: Option<u32>) -> Res<Scope> {
    let mut scope = Scope::empty();
    for i in (0..depth).rev() {
        scope = core
            .heap
            .deepen(&scope, if changed == Some(i) { Val::NONE } else { value })?;
    }
    Ok(scope)
}

fn deep_pair_with_extra(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    width: u32,
    extra_inner: bool,
) -> Res<(TermId, TermId)> {
    let mut push = |node| tables.push_export(node).ok_or(Fail::Nodes);
    let capture = push(ExportNode::BVar(width.saturating_add(26)))?;
    let (mut lam, mut pi) = (prop, ty);
    for i in (0..26).rev() {
        if extra_inner && i == 0 {
            let _ = push(ExportNode::Lam(ty, lam))?;
        }
        lam = push(ExportNode::Lam(if i == 25 { capture } else { prop }, lam))?;
        pi = push(ExportNode::Forall(prop, pi))?;
    }
    let _ = push(ExportNode::Lam(ty, lam))?;
    let wrapper = push(ExportNode::Lam(prop, lam))?;
    let goal = push(ExportNode::Forall(prop, pi))?;
    Ok((
        TermId(tables.resolve_export(wrapper).ok_or(Fail::Invalid)?.0),
        TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0),
    ))
}

fn deep_pair(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    width: u32,
) -> Res<(TermId, TermId)> {
    deep_pair_with_extra(tables, prop, ty, width, false)
}

fn push_node(tables: &mut Tables, node: ExportNode) -> Res<ExportId> {
    tables.push_export(node).ok_or_else(|| Fail::Nodes.into())
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Far>() == 160);

#[cfg(target_pointer_width = "32")]
const _: () = assert!(size_of::<Far>() == 88);

#[test]
fn replay_invariant_used_binder_is_fresh_for_its_evaluated_domain() -> Res<()> {
    let lib = Library::new(Vec::new());
    let mut wider = 0;
    let mut farther = 0;
    for depth in 126..=130 {
        let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
        let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
        let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
        let ty = push_node(&mut tables, ExportNode::Sort(one))?;
        let outer = push_node(&mut tables, ExportNode::BVar(depth))?;
        let pi = push_node(&mut tables, ExportNode::Forall(outer, prop))?;
        let domain = push_node(&mut tables, ExportNode::Let(ty, prop, pi))?;
        let body = push_node(&mut tables, ExportNode::BVar(0))?;
        let lam = push_node(&mut tables, ExportNode::Lam(domain, body))?;
        let previous = push_node(&mut tables, ExportNode::BVar(1))?;
        let both = push_node(&mut tables, ExportNode::Let(prop, previous, previous))?;
        let nested = push_node(&mut tables, ExportNode::Lam(previous, both))?;
        let pair = push_node(&mut tables, ExportNode::Lam(prop, nested))?;
        let resolve = |id| {
            tables
                .resolve_export(id)
                .map(|t| TermId(t.0))
                .ok_or(Fail::Invalid)
        };
        let mut core = Core::new(&tables, &lib, LIMITS, Switches::ALL, true, None);
        let sort = core.eval(resolve(ty)?, &Scope::empty())?;
        let mut scope = Scope::empty();
        for level in 0..depth {
            let local = core.heap.local(level, sort)?;
            scope = core.heap.deepen(&scope, local)?;
        }
        for (binder, dom, inner) in [(lam, domain, body), (pair, prop, nested)] {
            let term = resolve(binder)?;
            let reach = core.heap.reach(term, &scope)?;
            let mut newest = Val::NONE;
            let (_, entered) = super::enter_binder(
                &mut core,
                term,
                &scope,
                &mut newest,
                resolve(dom)?,
                resolve(inner)?,
            )?;
            let local = core.heap.lookup(&entered, 0)?;
            let super::Cell::Local { ty, .. } = core.heap.cell(local) else {
                return Err(Fail::Invalid.into());
            };
            let (captured, mark) = (core.heap.level(ty), core.heap.mark(local));
            assert_eq!(newest, local);
            farther += usize::from(!reach.within(captured));
            wider += usize::from(!captured.within(reach));
            assert!(
                reach.misses(mark) && captured.misses(mark),
                "depth {depth}, local {mark:?}, reach {reach:?}, domain {captured:?}"
            );
            if binder == pair {
                let next = resolve(nested)?;
                let exact = core.heap.reach(next, &entered)?;
                let (_, deeper) = super::enter_binder(
                    &mut core,
                    next,
                    &entered,
                    &mut newest,
                    resolve(previous)?,
                    resolve(both)?,
                )?;
                assert_eq!(core.heap.lookup(&deeper, 0)?, newest);
                let super::Cell::Local { ty, .. } = core.heap.cell(newest) else {
                    return Err(Fail::Invalid.into());
                };
                let used = exact.max(core.heap.level(ty));
                assert!(used.misses(core.heap.mark(newest)));
                assert_eq!(newest, core.heap.fresh(used, ty)?);
            }
        }
    }
    assert!(farther > 0);
    assert!(wider > 0);
    Ok(())
}
