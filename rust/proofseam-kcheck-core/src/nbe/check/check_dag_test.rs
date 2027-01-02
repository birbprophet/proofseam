mod errors_and_budgets_test;
mod lam_body_budgets_test;
mod lam_body_memo_test;
mod shared_binders_test;

use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::fail::Res;
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Scope, Val};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelArena, LevelId};
use crate::limits::Limits;

const TOP: Scope = Scope::empty();

const TYPE_ONLY: Switches = Switches(1);

const VALUE_ONLY: Switches = Switches(1 << 7);

fn push_node(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn base_tables(limits: Limits) -> Made<(Tables, ExportId, ExportId, ExportId)> {
    let mut tables = Tables::new(limits, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let ty1 = push_node(&mut tables, ExportNode::Sort(two))?;
    Ok((tables, prop, ty0, ty1))
}

fn build_pi_fork(tables: &mut Tables, prop: ExportId, depth: usize) -> Made<ExportId> {
    let mut prev = prop;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::Forall(prop, prev))?;
        let b = push_node(tables, ExportNode::Forall(a, prev))?;
        prev = b;
    }
    Ok(prev)
}

fn build_let_fork(
    tables: &mut Tables,
    ty: ExportId,
    leaf: ExportId,
    depth: usize,
) -> Made<ExportId> {
    let mut prev = leaf;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::Let(ty, leaf, prev))?;
        let b = push_node(tables, ExportNode::Let(ty, a, prev))?;
        prev = b;
    }
    Ok(prev)
}

fn build_lam_body_quad(
    tables: &mut Tables,
    ty: ExportId,
    prop: ExportId,
    n: usize,
) -> Made<ExportId> {
    let mut lams = Vec::with_capacity(n);
    let mut tys = Vec::with_capacity(n);
    let mut prev_lam = push_node(tables, ExportNode::Lam(ty, prop))?;
    let mut prev_ty = push_node(tables, ExportNode::Forall(ty, ty))?;
    lams.push(prev_lam);
    tys.push(prev_ty);
    for _ in 1..n {
        prev_lam = push_node(tables, ExportNode::Lam(ty, prev_lam))?;
        prev_ty = push_node(tables, ExportNode::Forall(ty, prev_ty))?;
        lams.push(prev_lam);
        tys.push(prev_ty);
    }
    let mut cur = prop;
    for idx in (1..n).rev() {
        let Some(&lam) = lams.get(idx) else {
            return Err(String::from("lam idx"));
        };
        let Some(&want_ty) = tys.get(idx.wrapping_sub(1)) else {
            return Err(String::from("ty idx"));
        };
        let app = push_node(tables, ExportNode::App(lam, prop))?;
        cur = push_node(tables, ExportNode::Let(want_ty, app, cur))?;
    }
    Ok(cur)
}

#[derive(Clone, Copy, Debug)]
struct Snapshot {
    vars: usize,
    args: usize,
    trail: usize,
    depth: u32,
    var_types: usize,
}

fn snap(core: &Core<'_>) -> Snapshot {
    Snapshot {
        vars: core.heap.vars_len(),
        args: core.args.len(),
        trail: core.trail.len(),
        depth: core.depth,
        var_types: core.var_types.len(),
    }
}

fn assert_clean(core: &Core<'_>, before: Snapshot, label: &str) {
    let after = snap(core);
    assert_eq!(after.vars, before.vars, "vars leak: {label}");
    assert_eq!(after.args, before.args, "args leak: {label}");
    assert_eq!(after.trail, before.trail, "trail leak: {label}");
    assert_eq!(after.depth, before.depth, "depth leak: {label}");
    assert_eq!(after.var_types, before.var_types, "var_types leak: {label}");
}

fn level_tree_eq(
    left_arena: &LevelArena,
    left: LevelId,
    right_arena: &LevelArena,
    right: LevelId,
) -> bool {
    let mut stack = vec![(left, right)];
    let mut seen: Vec<(LevelId, LevelId)> = Vec::new();
    while let Some((a, b)) = stack.pop() {
        if seen.contains(&(a, b)) {
            continue;
        }
        seen.push((a, b));
        match (left_arena.get(a), right_arena.get(b)) {
            (Some(Level::Zero), Some(Level::Zero)) => {}
            (Some(Level::Param(p)), Some(Level::Param(q))) if p == q => {}
            (Some(Level::Succ(x)), Some(Level::Succ(y))) => stack.push((x, y)),
            (Some(Level::Max(x1, x2)), Some(Level::Max(y1, y2)))
            | (Some(Level::IMax(x1, x2)), Some(Level::IMax(y1, y2))) => {
                stack.push((x1, y1));
                stack.push((x2, y2));
            }
            _ => return false,
        }
    }
    true
}

fn term_shape_eq(left: &Core<'_>, a: TermId, right: &Core<'_>, b: TermId) -> bool {
    let mut stack = vec![(a, b)];
    let mut seen = Vec::new();
    while let Some((x, y)) = stack.pop() {
        if seen.contains(&(x, y)) {
            continue;
        }
        seen.push((x, y));
        match (left.node(x), right.node(y)) {
            (Node::BVar(i), Node::BVar(j)) if i == j => {}
            (Node::Sort(l1), Node::Sort(l2))
                if level_tree_eq(&left.levels, l1, &right.levels, l2) => {}
            (Node::App(f1, x1, _), Node::App(f2, x2, _))
            | (Node::Lam(f1, x1, _), Node::Lam(f2, x2, _))
            | (Node::Pi(f1, x1, _), Node::Pi(f2, x2, _)) => {
                stack.push((f1, f2));
                stack.push((x1, x2));
            }
            (Node::Let(t1, v1, b1), Node::Let(t2, v2, b2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            _ => return false,
        }
    }
    true
}

fn quote_pair_eq(left: &mut Core<'_>, a: Val, right: &mut Core<'_>, b: Val) -> Made<bool> {
    if let (Some(l1), Some(l2)) = (
        left.as_sort(a).map_err(|e| format!("{e:?}"))?,
        right.as_sort(b).map_err(|e| format!("{e:?}"))?,
    ) {
        return Ok(level_tree_eq(&left.levels, l1, &right.levels, l2));
    }
    let qa = left.quote(a).map_err(|e| format!("{e:?}"))?;
    let qb = right.quote(b).map_err(|e| format!("{e:?}"))?;
    Ok(term_shape_eq(left, qa, right, qb))
}

fn run_check(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    term: TermId,
    want: bool,
    label: &str,
) -> (Res<(Val, Val)>, u64) {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let res = core.check(term, &TOP, want).map(|t| (t.ty, t.value));
    assert_clean(&core, before, label);
    (res, core.steps)
}

fn assert_parity(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    label: &str,
) -> Made<(u64, u64)> {
    let mut core_all = Core::new(tables, library, LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(tables, library, LIMITS, Switches::NONE, true, None);
    let before_all = snap(&core_all);
    let before_none = snap(&core_none);
    let res_all = core_all.check(term, &TOP, want);
    let res_none = core_none.check(term, &TOP, want);
    assert_clean(&core_all, before_all, label);
    assert_clean(&core_none, before_none, label);
    match (res_all, res_none) {
        (Ok(ta), Ok(tn)) => {
            assert!(
                core_all.steps <= core_none.steps,
                "{label}: all_steps={} > none_steps={}",
                core_all.steps,
                core_none.steps
            );
            assert!(
                quote_pair_eq(&mut core_all, ta.ty, &mut core_none, tn.ty)?,
                "{label}: type mismatch between ALL and NONE"
            );
            if want {
                assert!(
                    quote_pair_eq(&mut core_all, ta.value, &mut core_none, tn.value)?,
                    "{label}: value mismatch between ALL and NONE"
                );
            }
            for sw in [TYPE_ONLY, VALUE_ONLY] {
                let mut core_sw = Core::new(tables, library, LIMITS, sw, true, None);
                let before_sw = snap(&core_sw);
                let res_sw = core_sw
                    .check(term, &TOP, want)
                    .map_err(|e| format!("{e:?}"))?;
                assert_clean(&core_sw, before_sw, label);
                assert!(
                    quote_pair_eq(&mut core_sw, res_sw.ty, &mut core_none, tn.ty)?,
                    "{label}: type mismatch for {sw:?}"
                );
            }
            Ok((core_all.steps, core_none.steps))
        }
        (Err(ea), Err(en)) => {
            assert_eq!(ea, en, "{label}: error mismatch");
            Ok((core_all.steps, core_none.steps))
        }
        (ra, rn) => Err(format!("{label}: verdict mismatch: all={ra:?} none={rn:?}")),
    }
}

fn min_limit(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    switches: Switches,
    hi: u64,
    set: impl Fn(Limits, u64) -> Limits,
) -> Option<u64> {
    let base = Limits {
        max_steps: 100_000,
        max_depth: 400,
        max_nodes: 1 << 16,
    };
    let check_at = |val: u64| {
        let mut core = Core::new(tables, library, set(base, val), switches, true, None);
        let before = snap(&core);
        let ok = core.check(term, &TOP, want).is_ok();
        assert_clean(&core, before, "min_limit");
        ok
    };
    if !check_at(hi) {
        return None;
    }
    let (mut lo, mut high) = (1_u64, hi);
    while lo < high {
        let mid = lo.wrapping_add(high.wrapping_sub(lo).wrapping_shr(1));
        if check_at(mid) {
            high = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Some(lo)
}

type LimitSetter = fn(Limits, u64) -> Limits;

const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 16_384,
    max_nodes: 1 << 22,
};
