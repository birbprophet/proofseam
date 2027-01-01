mod chain_limits_test;
mod chain_overrides_test;
mod checker_soft_test;
mod far_cap_isolation_test;
mod far_checker_test;
mod far_model_checks_test;
mod far_model_test;
mod far_wide_test;
mod helpers_test;
mod mixed_warm_test;
mod near_open_test;
mod proj_fit_mixed_test;
mod proj_fit_tel_test;
mod proj_fit_val_test;
mod proj_spine_budget_test;
mod proj_spine_depth_test;
mod shared_spine_test;
mod speculative_spine_test;
mod spill_fifo_test;
mod spill_pressure_test;

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::Res;
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::TermId;
use super::super::value::{Cell, Reach, Scope, Val};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::limits::Limits;

const VALUE_ONLY: Switches = Switches(1 << 7);

fn push_node(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: crate::expr::ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn make_core<'a>(
    tables: &'a Tables,
    library: &'a Library,
    limits: Limits,
    switches: Switches,
) -> Core<'a> {
    Core::new(tables, library, limits, switches, true, None)
}

fn setup_base(limits: Limits) -> Made<(Tables, Library, NameId, NameId, crate::expr::ExportId)> {
    let mut tables = Tables::new(limits, limits.max_nodes);
    let f = tables.intern_name("comb").ok_or("comb")?;
    let s = tables.intern_name("Pair").ok_or("Pair")?;
    let u = tables.intern_name("u").ok_or("u")?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let _ = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let library = Library::new(Vec::new());
    Ok((tables, library, f, s, prop))
}

fn build_let_dag(
    tables: &mut Tables,
    comb: NameId,
    ty: crate::expr::ExportId,
    free_var: u32,
    depth: usize,
) -> Made<crate::expr::ExportId> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(tables, ExportNode::Const(comb, empty))?;
    let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        let body = push_node(tables, ExportNode::BVar(0))?;
        cur = push_node(tables, ExportNode::Let(ty, b, body))?;
    }
    Ok(cur)
}

fn build_proj_dag(
    tables: &mut Tables,
    comb: NameId,
    struct_name: NameId,
    free_var: u32,
    depth: usize,
) -> Made<crate::expr::ExportId> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(tables, ExportNode::Const(comb, empty))?;
    let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        cur = push_node(tables, ExportNode::Proj(struct_name, 0, b))?;
    }
    Ok(cur)
}

struct WideSpec {
    comb: NameId,
    ty: ExportId,
    free_count: u32,
    far_var: Option<u32>,
    depth: usize,
    use_proj: Option<NameId>,
    share_inner_app: bool,
}

fn build_wide_let_dag(tables: &mut Tables, spec: &WideSpec) -> Made<ExportId> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(tables, ExportNode::Const(spec.comb, empty))?;
    let leaf = push_node(tables, ExportNode::BVar(0))?;
    let mut cur = leaf;
    for idx in 1..spec.free_count {
        let bv = push_node(tables, ExportNode::BVar(idx))?;
        let a = push_node(tables, ExportNode::App(f, cur))?;
        cur = push_node(tables, ExportNode::App(a, bv))?;
    }
    if let Some(far) = spec.far_var {
        let bv = push_node(tables, ExportNode::BVar(far))?;
        let a = push_node(tables, ExportNode::App(f, cur))?;
        cur = push_node(tables, ExportNode::App(a, bv))?;
    }
    for _ in 0..spec.depth {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let rhs = if spec.share_inner_app { cur } else { leaf };
        let b = push_node(tables, ExportNode::App(a, rhs))?;
        cur = if let Some(struct_name) = spec.use_proj {
            push_node(tables, ExportNode::Proj(struct_name, 0, b))?
        } else {
            let body = push_node(tables, ExportNode::BVar(0))?;
            push_node(tables, ExportNode::Let(spec.ty, b, body))?
        };
    }
    Ok(cur)
}

fn bind_locals(core: &mut Core<'_>, count: u32, ty: Val) -> Res<Scope> {
    let mut scope = Scope::empty();
    for level in 0..count {
        let local = core.heap.local(level, ty)?;
        scope = core.heap.bind(&scope, local)?;
    }
    Ok(scope)
}

fn eval_twice(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<(Val, Val, u64)> {
    let first = core.eval(term, scope)?;
    let second = core.eval(term, scope)?;
    Ok((first, second, core.steps))
}

fn val_tree_eq(left: &Core<'_>, a: Val, right: &Core<'_>, b: Val) -> bool {
    let mut stack = vec![(a, b)];
    let mut seen = alloc::collections::BTreeSet::new();
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x.0, y.0)) {
            continue;
        }
        match (left.heap.cell(x), right.heap.cell(y)) {
            (Cell::Sort(l1), Cell::Sort(l2)) => {
                if left.levels.get(l1) != right.levels.get(l2) {
                    return false;
                }
            }
            (
                Cell::Const {
                    name: n1,
                    levels: ls1,
                },
                Cell::Const {
                    name: n2,
                    levels: ls2,
                },
            ) => {
                if n1 != n2 {
                    return false;
                }
                let a1 = left.heap.terms.levels(ls1);
                let a2 = right.heap.terms.levels(ls2);
                if a1.len() != a2.len()
                    || !a1
                        .iter()
                        .zip(a2)
                        .all(|(&l1, &l2)| left.levels.get(l1) == right.levels.get(l2))
                {
                    return false;
                }
            }
            (Cell::Local { level: l1, ty: t1 }, Cell::Local { level: l2, ty: t2 }) => {
                if Reach::position(l1) != Reach::position(l2) {
                    return false;
                }
                stack.push((t1, t2));
            }
            (
                Cell::Proj {
                    name: n1,
                    idx: i1,
                    value: v1,
                },
                Cell::Proj {
                    name: n2,
                    idx: i2,
                    value: v2,
                },
            ) => {
                if n1 != n2 || i1 != i2 {
                    return false;
                }
                stack.push((v1, v2));
            }
            (Cell::App { .. } | Cell::AppStep { .. }, Cell::App { .. } | Cell::AppStep { .. }) => {
                let (mut xs, mut ys) = (Vec::new(), Vec::new());
                if left.heap.extend_args(x, &mut xs).is_err()
                    || right.heap.extend_args(y, &mut ys).is_err()
                {
                    return false;
                }
                if xs.len() != ys.len() {
                    return false;
                }
                stack.push((left.heap.head(x), right.heap.head(y)));
                for (ax, ay) in xs.into_iter().zip(ys) {
                    stack.push((ax, ay));
                }
            }
            (c1, c2) => {
                if c1 != c2 {
                    return false;
                }
            }
        }
    }
    true
}

fn min_limit(
    tables: &Tables,
    library: &Library,
    term: TermId,
    ty_term: TermId,
    bind_count: u32,
    switches: Switches,
    kind: u8,
) -> Made<u64> {
    let run = |cap: u64| -> bool {
        let cap32 = u32::try_from(cap).unwrap_or(u32::MAX);
        let limits = Limits {
            max_steps: if kind == 0 { cap } else { LIMITS.max_steps },
            max_depth: if kind == 1 { cap32 } else { LIMITS.max_depth },
            max_nodes: if kind == 2 { cap32 } else { LIMITS.max_nodes },
        };
        let mut core = make_core(tables, library, limits, switches);
        let Ok(ty) = core.eval(ty_term, &Scope::empty()) else {
            return false;
        };
        let Ok(scope) = bind_locals(&mut core, bind_count, ty) else {
            return false;
        };
        let res = core
            .eval(term, &scope)
            .and_then(|_| core.eval(term, &scope));
        res.is_ok()
    };
    let mut hi = 1_u64;
    let ceiling = match kind {
        0 => LIMITS.max_steps,
        1 => u64::from(LIMITS.max_depth),
        _ => u64::from(LIMITS.max_nodes),
    };
    while hi < ceiling && !run(hi) {
        hi = hi.saturating_mul(2).min(ceiling);
    }
    if !run(hi) {
        return Err(format!("did not succeed up to {hi} for kind {kind}"));
    }
    let mut lo = 0_u64;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
        if run(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}
