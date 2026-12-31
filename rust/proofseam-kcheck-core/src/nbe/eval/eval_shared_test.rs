use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, SIZE_MAX, TermId};
use super::super::value::{Cell, Scope, Val};
use super::super::{Checker, Entry};
use crate::env::{Declaration, DeclarationHeader, InductiveFlags, RecursorRule, ReducibilityHint};
use crate::expr::{ExportId, ExportNode, ExprId};
use crate::level::{Level, NameId};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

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
                if l1 != l2 {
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

#[test]
fn shared_open_let_and_proj_dags_match_switches_none_and_scale_linearly() -> Made<()> {
    for is_proj in [false, true] {
        let mut steps_all = Vec::new();
        for depth in [1_usize, 4, 8, 12, 14, 18, 22] {
            let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
            let dag = if is_proj {
                build_proj_dag(&mut tables, comb, struct_name, 0, depth)?
            } else {
                build_let_dag(&mut tables, comb, prop, 0, depth)?
            };
            let term = term_of(&tables, dag)?;
            let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
            let ty_all = core_all
                .eval(term_of(&tables, prop)?, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let scope_all = bind_locals(&mut core_all, 1, ty_all).map_err(|e| format!("{e:?}"))?;
            let (v1, v2, s_all) =
                eval_twice(&mut core_all, term, &scope_all).map_err(|e| format!("{e:?}"))?;
            assert_eq!(v1, v2);
            steps_all.push((depth, s_all));

            if depth <= 14 {
                let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
                let ty_none = core_none
                    .eval(term_of(&tables, prop)?, &Scope::empty())
                    .map_err(|e| format!("{e:?}"))?;
                let scope_none =
                    bind_locals(&mut core_none, 1, ty_none).map_err(|e| format!("{e:?}"))?;
                let (n1, n2, s_none) =
                    eval_twice(&mut core_none, term, &scope_none).map_err(|e| format!("{e:?}"))?;
                assert_eq!(n1, n2);
                assert_eq!(v1, n1, "is_proj={is_proj} depth={depth}");
                assert!(
                    s_all <= s_none,
                    "is_proj={is_proj} depth={depth} all={s_all} none={s_none}"
                );
                if depth == 14 {
                    assert!(
                        s_none > s_all.saturating_mul(200),
                        "expected exponential gap at d=14: is_proj={is_proj} all={s_all} none={s_none}"
                    );
                }
            }
        }
        let s14 = steps_all
            .iter()
            .find(|&&(d, _)| d == 14)
            .map(|&(_, s)| s)
            .ok_or("s14")?;
        let s22 = steps_all
            .iter()
            .find(|&&(d, _)| d == 22)
            .map(|&(_, s)| s)
            .ok_or("s22")?;
        assert!(
            s22 < s14.saturating_mul(3),
            "expected O(d) scaling for is_proj={is_proj}: s14={s14} s22={s22}"
        );
    }
    Ok(())
}

fn build_poly_pair(
    tables: &mut Tables,
    f: ExportId,
    sort_u: ExportId,
    sort_0: ExportId,
    struct_name: NameId,
) -> Made<[TermId; 2]> {
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let bv1 = push_node(tables, ExportNode::BVar(1))?;
    let mut seed = push_node(tables, ExportNode::App(f, bv0))?;
    seed = push_node(tables, ExportNode::App(seed, bv1))?;
    seed = push_node(tables, ExportNode::App(seed, sort_u))?;
    let (mut let_term, mut proj_term) = (seed, seed);
    for _ in 0..4 {
        let a = push_node(tables, ExportNode::App(f, let_term))?;
        let b = push_node(tables, ExportNode::App(a, let_term))?;
        let_term = push_node(tables, ExportNode::Let(sort_0, b, bv0))?;
        let pa = push_node(tables, ExportNode::App(f, proj_term))?;
        let pb = push_node(tables, ExportNode::App(pa, proj_term))?;
        proj_term = push_node(tables, ExportNode::Proj(struct_name, 0, pb))?;
    }
    Ok([term_of(tables, let_term)?, term_of(tables, proj_term)?])
}

#[test]
fn distinct_contexts_and_universe_roots_never_alias_in_shared_let_or_proj() -> Made<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let comb = tables.intern_name("comb").ok_or("comb")?;
    let struct_name = tables.intern_name("Pair").ok_or("Pair")?;
    let u = tables.intern_name("u").ok_or("u")?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let sort_u = push_node(&mut tables, ExportNode::Sort(pu))?;
    let sort_0 = push_node(&mut tables, ExportNode::Sort(zero))?;
    let args_u = tables.intern_levels(&[pu]).ok_or("args_u")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, args_u))?;
    let targets = build_poly_pair(&mut tables, f, sort_u, sort_0, struct_name)?;
    let mut library = Library::new(Vec::new());
    let params_id = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
    let list_one = tables.intern_levels(&[one]).ok_or("list_one")?;
    let list_two = tables.intern_levels(&[two]).ok_or("list_two")?;
    let s0_id = term_of(&tables, sort_0)?;

    for target in targets {
        let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
        let mut plain = make_core(&tables, &library, LIMITS, Switches::NONE);
        let roots_a = [
            core.root(params_id, list_one.0)
                .map_err(|e| format!("{e:?}"))?,
            core.root(params_id, list_two.0)
                .map_err(|e| format!("{e:?}"))?,
        ];
        let roots_b = [
            plain
                .root(params_id, list_one.0)
                .map_err(|e| format!("{e:?}"))?,
            plain
                .root(params_id, list_two.0)
                .map_err(|e| format!("{e:?}"))?,
        ];
        let ty_a = core
            .eval(s0_id, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ty_b = plain
            .eval(s0_id, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;

        let mut seen = Vec::new();
        for (&root_a, &root_b) in roots_a.iter().zip(&roots_b) {
            for pair_idx in [(0_u32, 1_u32), (1_u32, 0_u32)] {
                let mut scope_a = core.heap.scope(root_a).map_err(|e| format!("{e:?}"))?;
                let mut scope_b = plain.heap.scope(root_b).map_err(|e| format!("{e:?}"))?;
                let la0 = core
                    .heap
                    .local(pair_idx.0, ty_a)
                    .map_err(|e| format!("{e:?}"))?;
                let la1 = core
                    .heap
                    .local(pair_idx.1, ty_a)
                    .map_err(|e| format!("{e:?}"))?;
                let lb0 = plain
                    .heap
                    .local(pair_idx.0, ty_b)
                    .map_err(|e| format!("{e:?}"))?;
                let lb1 = plain
                    .heap
                    .local(pair_idx.1, ty_b)
                    .map_err(|e| format!("{e:?}"))?;
                scope_a = core
                    .heap
                    .bind(&scope_a, la0)
                    .map_err(|e| format!("{e:?}"))?;
                scope_a = core
                    .heap
                    .bind(&scope_a, la1)
                    .map_err(|e| format!("{e:?}"))?;
                scope_b = plain
                    .heap
                    .bind(&scope_b, lb0)
                    .map_err(|e| format!("{e:?}"))?;
                scope_b = plain
                    .heap
                    .bind(&scope_b, lb1)
                    .map_err(|e| format!("{e:?}"))?;

                let va = core.eval(target, &scope_a).map_err(|e| format!("{e:?}"))?;
                let vb = plain.eval(target, &scope_b).map_err(|e| format!("{e:?}"))?;
                assert!(val_tree_eq(&core, va, &plain, vb));
                assert!(
                    !seen.contains(&va),
                    "distinct contexts or universe roots aliased: {va:?}"
                );
                seen.push(va);
            }
        }
    }
    Ok(())
}

#[test]
fn adversarial_shared_let_and_proj_errors_restore_state_and_poison_nothing() -> Made<()> {
    for is_proj in [false, true] {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = if is_proj {
            build_proj_dag(&mut tables, comb, struct_name, 0, 10)?
        } else {
            build_let_dag(&mut tables, comb, prop, 0, 10)?
        };
        let term = term_of(&tables, dag)?;
        let prop_term = term_of(&tables, prop)?;

        for fail_limits in [
            Limits {
                max_steps: 4,
                ..LIMITS
            },
            Limits {
                max_depth: 3,
                ..LIMITS
            },
            Limits {
                max_nodes: 6,
                ..LIMITS
            },
        ] {
            let mut core_all = make_core(&tables, &library, fail_limits, Switches::ALL);
            let mut core_none = make_core(&tables, &library, fail_limits, Switches::NONE);
            let ty_a = core_all
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let ty_n = core_none
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let scope_a = bind_locals(&mut core_all, 1, ty_a).map_err(|e| format!("{e:?}"))?;
            let scope_n = bind_locals(&mut core_none, 1, ty_n).map_err(|e| format!("{e:?}"))?;

            let (d0, a0, v0) = (
                core_all.depth,
                core_all.args.len(),
                core_all.heap.vars_len(),
            );
            let err_all = core_all.eval(term, &scope_a);
            let err_none = core_none.eval(term, &scope_n);
            assert!(err_all.is_err());
            assert_eq!(err_all, err_none);
            assert_eq!(core_all.depth, d0);
            assert_eq!(core_all.args.len(), a0);
            assert_eq!(core_all.heap.vars_len(), v0);
        }

        let mut core_loose = make_core(&tables, &library, LIMITS, Switches::ALL);
        let (d0, a0, v0) = (
            core_loose.depth,
            core_loose.args.len(),
            core_loose.heap.vars_len(),
        );
        let loose1 = core_loose.eval(term, &Scope::empty());
        assert_eq!(loose1, Err(Code::from(Fail::Loose)));
        assert_eq!(core_loose.depth, d0);
        assert_eq!(core_loose.args.len(), a0);
        assert_eq!(core_loose.heap.vars_len(), v0);
        let loose2 = core_loose.eval(term, &Scope::empty());
        assert_eq!(loose2, Err(Code::from(Fail::Loose)));

        let ty = core_loose
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = bind_locals(&mut core_loose, 1, ty).map_err(|e| format!("{e:?}"))?;
        let recovered = core_loose
            .eval(term, &scope)
            .map_err(|e| format!("{e:?}"))?;
        let mut ref_core = make_core(&tables, &library, LIMITS, Switches::NONE);
        let ref_ty = ref_core
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ref_scope = bind_locals(&mut ref_core, 1, ref_ty).map_err(|e| format!("{e:?}"))?;
        let expected = ref_core
            .eval(term, &ref_scope)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(recovered, expected);
    }
    Ok(())
}

#[test]
fn monotone_budget_parity_for_shared_let_proj_near_and_far_vars() -> Made<()> {
    let cases: [(u32, Option<u32>, usize, bool, bool); 14] = [
        (1, None, 1, false, true),
        (1, None, 1, true, true),
        (1, None, 6, false, true),
        (1, None, 6, true, true),
        (14, None, 3, false, true),
        (14, None, 3, true, true),
        (16, None, 3, false, false),
        (16, None, 3, true, false),
        (2, Some(33), 3, false, false),
        (2, Some(33), 3, true, false),
        (16, None, 3, false, true),
        (16, None, 3, true, true),
        (2, Some(33), 3, false, true),
        (2, Some(33), 3, true, true),
    ];
    for (free_count, far_var, depth, is_proj, share_inner_app) in cases {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = build_wide_let_dag(
            &mut tables,
            &WideSpec {
                comb,
                ty: prop,
                free_count,
                far_var,
                depth,
                use_proj: is_proj.then_some(struct_name),
                share_inner_app,
            },
        )?;
        let term = term_of(&tables, dag)?;
        let ty_term = term_of(&tables, prop)?;
        let bind_count = far_var.map_or(free_count, |f| f.saturating_add(1));
        let inline_case = far_var.is_none() && free_count <= 14;
        let check_nodes = inline_case || !share_inner_app;

        for kind in [0_u8, 1, 2] {
            if kind == 2 && !check_nodes {
                continue;
            }
            let min_none = min_limit(
                &tables,
                &library,
                term,
                ty_term,
                bind_count,
                Switches::NONE,
                kind,
            )?;
            let min_all = min_limit(
                &tables,
                &library,
                term,
                ty_term,
                bind_count,
                Switches::ALL,
                kind,
            )?;
            assert!(
                min_all <= min_none,
                "budget regression kind={kind} free={free_count} far={far_var:?} d={depth} proj={is_proj} inner={share_inner_app}: all={min_all} > none={min_none}"
            );
            let min_val = min_limit(
                &tables, &library, term, ty_term, bind_count, VALUE_ONLY, kind,
            )?;
            assert!(
                min_val <= min_none,
                "value-only budget regression kind={kind} free={free_count} far={far_var:?} d={depth} proj={is_proj} inner={share_inner_app}: val={min_val} > none={min_none}"
            );
        }
    }
    Ok(())
}

fn expr_of(tables: &Tables, id: ExportId) -> Made<ExprId> {
    tables
        .resolve_export(id)
        .ok_or_else(|| String::from("resolve_expr"))
}

fn header(name: &str, ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    }
}

fn pair_decls(tables: &mut Tables, elem_ty: ExportId) -> Made<Vec<Declaration>> {
    let sort1 = {
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        push_node(tables, ExportNode::Sort(one))?
    };
    let pair_name = tables.intern_name("Pair").ok_or("Pair")?;
    let mk_name = tables.intern_name("Pair.mk").ok_or("Pair.mk")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let pair_c = push_node(tables, ExportNode::Const(pair_name, empty))?;
    let mk_c = push_node(tables, ExportNode::Const(mk_name, empty))?;
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let bv1 = push_node(tables, ExportNode::BVar(1))?;
    let bv2 = push_node(tables, ExportNode::BVar(2))?;
    let mk_ty_1 = push_node(tables, ExportNode::Forall(elem_ty, pair_c))?;
    let mk_ty = push_node(tables, ExportNode::Forall(elem_ty, mk_ty_1))?;

    let u = tables.intern_name("u").ok_or("u")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let sort_u = push_node(tables, ExportNode::Sort(pu))?;
    let motive_ty = push_node(tables, ExportNode::Forall(pair_c, sort_u))?;
    let mk_ab = {
        let t = push_node(tables, ExportNode::App(mk_c, bv1))?;
        push_node(tables, ExportNode::App(t, bv0))?
    };
    let motive_mk = push_node(tables, ExportNode::App(bv2, mk_ab))?;
    let minor_1 = push_node(tables, ExportNode::Forall(elem_ty, motive_mk))?;
    let minor_ty = push_node(tables, ExportNode::Forall(elem_ty, minor_1))?;
    let motive_t = push_node(tables, ExportNode::App(bv2, bv0))?;
    let rec_tail = push_node(tables, ExportNode::Forall(pair_c, motive_t))?;
    let rec_1 = push_node(tables, ExportNode::Forall(minor_ty, rec_tail))?;
    let rec_ty = push_node(tables, ExportNode::Forall(motive_ty, rec_1))?;
    let rhs_app = {
        let t = push_node(tables, ExportNode::App(bv2, bv1))?;
        push_node(tables, ExportNode::App(t, bv0))?
    };
    let rhs_1 = push_node(tables, ExportNode::Lam(elem_ty, rhs_app))?;
    let rhs_2 = push_node(tables, ExportNode::Lam(elem_ty, rhs_1))?;
    let rhs_3 = push_node(tables, ExportNode::Lam(minor_ty, rhs_2))?;
    let rhs = push_node(tables, ExportNode::Lam(motive_ty, rhs_3))?;

    Ok(vec![
        Declaration::Inductive {
            header: header("Pair", expr_of(tables, sort1)?),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from("Pair")],
            ctors: vec![String::from("Pair.mk")],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V320 {
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            },
        },
        Declaration::Constructor {
            header: header("Pair.mk", expr_of(tables, mk_ty)?),
            is_unsafe: false,
            induct: String::from("Pair"),
            cidx: 0,
            num_params: 0,
            num_fields: 2,
        },
        Declaration::Recursor {
            header: DeclarationHeader {
                name: String::from("Pair.rec"),
                level_params: vec![String::from("u")],
                ty: expr_of(tables, rec_ty)?,
            },
            is_unsafe: false,
            all: vec![String::from("Pair")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: String::from("Pair.mk"),
                nfields: 2,
                rhs: expr_of(tables, rhs)?,
            }],
            k: false,
        },
    ])
}

type ErrKind = Option<core::mem::Discriminant<crate::error::KernelError>>;

struct CheckerFixture {
    tables: Tables,
    pair_list: Vec<Declaration>,
    axioms: [(&'static str, ExprId); 3],
    lhs_name: NameId,
    lhs_ty: ExportId,
    lhs_lam: ExportId,
    ok_name: NameId,
    ok_ty: ExportId,
    ok_val: ExportId,
    bad_conv_name: NameId,
    bad_conv_ty: ExportId,
    bad_ty_name: NameId,
    bad_ty: ExportId,
}

fn build_checker_fixture(is_proj: bool) -> Made<CheckerFixture> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let sort0 = push_node(&mut tables, ExportNode::Sort(zero))?;
    let sort1 = push_node(&mut tables, ExportNode::Sort(one))?;
    let elem = tables.intern_name("Elem").ok_or("Elem")?;
    let seed = tables.intern_name("seed").ok_or("seed")?;
    let comb = tables.intern_name("comb").ok_or("comb")?;
    let pair_name = tables.intern_name("Pair").ok_or("Pair")?;
    let lhs_name = tables.intern_name("lhs").ok_or("lhs")?;
    let ok_name = tables.intern_name("ok").ok_or("ok")?;
    let bad_conv_name = tables.intern_name("bad_conv").ok_or("bad_conv")?;
    let bad_ty_name = tables.intern_name("bad_ty").ok_or("bad_ty")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;

    let elem_c = push_node(&mut tables, ExportNode::Const(elem, empty))?;
    let seed_c = push_node(&mut tables, ExportNode::Const(seed, empty))?;
    let pair_c = push_node(&mut tables, ExportNode::Const(pair_name, empty))?;
    let pair_list = pair_decls(&mut tables, elem_c)?;
    let comb_ret = if is_proj { pair_c } else { elem_c };
    let pi2 = push_node(&mut tables, ExportNode::Forall(elem_c, comb_ret))?;
    let comb_ty = push_node(&mut tables, ExportNode::Forall(elem_c, pi2))?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let build_side = |tables: &mut Tables, free_var: u32, alter: bool| -> Made<ExportId> {
        let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
        for step in 0..8_usize {
            let a = push_node(tables, ExportNode::App(f, cur))?;
            let b = push_node(tables, ExportNode::App(a, cur))?;
            cur = if is_proj {
                let idx = u32::from(alter && step == 0);
                push_node(tables, ExportNode::Proj(pair_name, idx, b))?
            } else {
                let bv0 = push_node(tables, ExportNode::BVar(0))?;
                let inner = if alter && step == 0 {
                    push_node(tables, ExportNode::App(a, seed_c))?
                } else {
                    b
                };
                push_node(tables, ExportNode::Let(elem_c, inner, bv0))?
            };
        }
        Ok(cur)
    };
    let body = build_side(&mut tables, 0, false)?;
    let body_s2 = build_side(&mut tables, 2, false)?;
    let alt_s2 = build_side(&mut tables, 2, true)?;
    let lhs_lam = push_node(&mut tables, ExportNode::Lam(elem_c, body))?;
    let lhs_ty = push_node(&mut tables, ExportNode::Forall(elem_c, elem_c))?;
    let lhs_c = push_node(&mut tables, ExportNode::Const(lhs_name, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let bv1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let pred_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort1))?;
    let lhs_x = push_node(&mut tables, ExportNode::App(lhs_c, bv1))?;
    let p_lhs = push_node(&mut tables, ExportNode::App(bv0, lhs_x))?;
    let p_rhs = push_node(&mut tables, ExportNode::App(bv1, body_s2))?;
    let p_alt = push_node(&mut tables, ExportNode::App(bv1, alt_s2))?;
    let t_ok = push_node(&mut tables, ExportNode::Forall(p_lhs, p_rhs))?;
    let ok_mid = push_node(&mut tables, ExportNode::Forall(pred_ty, t_ok))?;
    let ok_ty = push_node(&mut tables, ExportNode::Forall(elem_c, ok_mid))?;
    let t_bad = push_node(&mut tables, ExportNode::Forall(p_lhs, p_alt))?;
    let bad_mid = push_node(&mut tables, ExportNode::Forall(pred_ty, t_bad))?;
    let bad_conv_ty = push_node(&mut tables, ExportNode::Forall(elem_c, bad_mid))?;
    let h_lam = push_node(&mut tables, ExportNode::Lam(p_lhs, bv0))?;
    let p_lam = push_node(&mut tables, ExportNode::Lam(pred_ty, h_lam))?;
    let ok_val = push_node(&mut tables, ExportNode::Lam(elem_c, p_lam))?;
    let bad_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort0))?;
    let axioms = [
        ("Elem", expr_of(&tables, sort1)?),
        ("seed", expr_of(&tables, elem_c)?),
        ("comb", expr_of(&tables, comb_ty)?),
    ];
    Ok(CheckerFixture {
        tables,
        pair_list,
        axioms,
        lhs_name,
        lhs_ty,
        lhs_lam,
        ok_name,
        ok_ty,
        ok_val,
        bad_conv_name,
        bad_conv_ty,
        bad_ty_name,
        bad_ty,
    })
}

fn fresh_checker(is_proj: bool, switches: Switches) -> Made<(CheckerFixture, Checker)> {
    let mut fx = build_checker_fixture(is_proj)?;
    let policy = AxiomPolicy::custom(vec![
        String::from("Elem"),
        String::from("seed"),
        String::from("comb"),
    ]);
    let mut checker = Checker::new(&mut fx.tables, policy, LIMITS, switches, true)
        .map_err(|e| format!("{e:?}"))?;
    for (i, &(name, ty)) in fx.axioms.iter().enumerate() {
        if i == 2 {
            checker
                .admit(&mut fx.tables, &fx.pair_list)
                .map_err(|e| format!("{e:?}"))?;
        }
        checker
            .admit(
                &mut fx.tables,
                &[Declaration::Axiom {
                    header: header(name, ty),
                    is_unsafe: false,
                }],
            )
            .map_err(|e| format!("{e:?}"))?;
    }
    checker
        .admit_entry(
            &mut fx.tables,
            &Entry {
                name: fx.lhs_name,
                params: &[],
                ty: fx.lhs_ty,
                value: fx.lhs_lam,
                hints: Some(ReducibilityHint::Regular(0)),
            },
        )
        .map_err(|e| format!("{e:?}"))?;
    Ok((fx, checker))
}

fn run_checker_round(is_proj: bool, switches: Switches) -> Made<[ErrKind; 2]> {
    let (mut ok_fx, mut ok_checker) = fresh_checker(is_proj, switches)?;
    let ok_res = ok_checker.admit_entry(
        &mut ok_fx.tables,
        &Entry {
            name: ok_fx.ok_name,
            params: &[],
            ty: ok_fx.ok_ty,
            value: ok_fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        ok_res.is_ok(),
        "is_proj={is_proj} switches={switches:?} err={ok_res:?}"
    );

    let (mut pos_fx, mut pos_checker) = fresh_checker(is_proj, switches)?;
    let pos_res = pos_checker.admit_entry(
        &mut pos_fx.tables,
        &Entry {
            name: pos_fx.bad_ty_name,
            params: &[],
            ty: pos_fx.lhs_ty,
            value: pos_fx.lhs_lam,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        pos_res.is_ok(),
        "is_proj={is_proj} switches={switches:?} err={pos_res:?}"
    );

    let (mut conv_fx, mut conv_checker) = fresh_checker(is_proj, switches)?;
    let bad_conv_res = conv_checker.admit_entry(
        &mut conv_fx.tables,
        &Entry {
            name: conv_fx.bad_conv_name,
            params: &[],
            ty: conv_fx.bad_conv_ty,
            value: conv_fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        matches!(
            bad_conv_res,
            Err(crate::error::KernelError::TypeMismatch { .. })
        ),
        "is_proj={is_proj} switches={switches:?} got={bad_conv_res:?}"
    );

    let (mut ty_fx, mut ty_checker) = fresh_checker(is_proj, switches)?;
    let bad_ty_res = ty_checker.admit_entry(
        &mut ty_fx.tables,
        &Entry {
            name: ty_fx.bad_ty_name,
            params: &[],
            ty: ty_fx.bad_ty,
            value: ty_fx.lhs_lam,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        matches!(
            bad_ty_res,
            Err(crate::error::KernelError::TypeMismatch { .. })
        ),
        "is_proj={is_proj} switches={switches:?} got={bad_ty_res:?}"
    );

    Ok([
        bad_conv_res.as_ref().err().map(core::mem::discriminant),
        bad_ty_res.as_ref().err().map(core::mem::discriminant),
    ])
}

fn check_recall_soft_isolation() {
    use super::super::recall::{Found, Key, Recall, WIDE};

    for used in [2_usize, 4, 8, WIDE] {
        let mut recall = Recall::new();
        let (mut w1, mut w2) = ([0_u32; WIDE], [0_u32; WIDE]);
        (w1[0], w2[0]) = (109, 162);
        if let Some(s) = w1.get_mut(2) {
            *s = 3;
        }
        if let Some(s) = w2.get_mut(2) {
            *s = 3;
        }
        let hash = 13_432_u32;
        let k_app = Key {
            words: w1,
            hash,
            used,
            cell: Val::NONE,
        };
        let k_soft = Key {
            words: w2,
            hash,
            used,
            cell: Val::NONE,
        };
        let app_found = Found {
            value: Val(111),
            ty: Val(222),
        };
        recall.store(&k_app, app_found, false);
        recall.store_soft(&k_soft, Val(333), true);
        let got_app = recall.find(&k_app);
        assert_eq!((got_app.value, got_app.ty), (Val(111), Val(222)));
        assert_eq!(recall.find_soft(&k_app), Val(111));
        assert_eq!(recall.find_soft(&k_soft), Val(333));
        recall.forget_noted();
        assert_eq!(recall.find_soft(&k_soft), Val::NONE);
        assert_eq!(recall.find(&k_app).value, Val(111));
        recall.store_soft(&k_soft, Val(444), false);
        assert_eq!(recall.find_soft(&k_soft), Val(444));
        recall.clear();
        assert_eq!(recall.held(), 0);
        assert_eq!(recall.find_soft(&k_app), Val::NONE);
        assert_eq!(recall.find_soft(&k_soft), Val::NONE);
    }
}

fn find_colliding_let(
    tables: &mut Tables,
    library: &Library,
    f: ExportId,
    bv0: ExportId,
    prop: ExportId,
    app_base: ExportId,
    app_term: TermId,
) -> Made<TermId> {
    use super::super::recall::Key;

    let prop_term = term_of(tables, prop)?;
    let mut ka = Key::EMPTY;
    {
        let mut core = make_core(tables, library, LIMITS, Switches::ALL);
        let ty = core
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
        core.heap
            .key(app_term, &scope, &mut ka)
            .map_err(|e| format!("{e:?}"))?;
    }
    for _ in 0..2048_usize {
        let _ = push_node(tables, ExportNode::App(f, bv0))?;
        let candidate = push_node(tables, ExportNode::Let(prop, app_base, bv0))?;
        let _ = push_node(tables, ExportNode::App(f, candidate))?;
        let _ = push_node(tables, ExportNode::App(f, candidate))?;
        let cand_term = term_of(tables, candidate)?;
        let mut core = make_core(tables, library, LIMITS, Switches::ALL);
        let ty = core
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
        let mut kl = Key::EMPTY;
        core.heap
            .key(cand_term, &scope, &mut kl)
            .map_err(|e| format!("{e:?}"))?;
        if (ka.hash & 1023) == (kl.hash & 1023) {
            return Ok(cand_term);
        }
    }
    Err(String::from("failed to find colliding App/Let slot"))
}

#[test]
fn isolated_soft_recall_never_evicts_colliding_app_entry() -> Made<()> {
    check_recall_soft_isolation();
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut app_base = bv0;
    for _ in 0..6 {
        let a = push_node(&mut tables, ExportNode::App(f, app_base))?;
        app_base = push_node(&mut tables, ExportNode::App(a, bv0))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let app_term = term_of(&tables, app_base)?;
    let let_term = find_colliding_let(&mut tables, &library, f, bv0, prop, app_base, app_term)?;

    let prop_term = term_of(&tables, prop)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = core
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
    let a1 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_after_a1 = core.steps;
    let _ = core.eval(let_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_before_a2 = core.steps;
    let a2 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let a2_cost = core.steps.saturating_sub(s_before_a2);
    assert_eq!(a1, a2);
    assert_eq!(
        a2_cost, 1,
        "colliding Let evicted App from TinyTable: a1_steps={s_after_a1} a2_cost={a2_cost}"
    );
    Ok(())
}

#[test]
fn checker_shared_open_let_and_proj_rejects_ill_typed_and_non_convertible() -> Made<()> {
    for is_proj in [false, true] {
        let with_all = run_checker_round(is_proj, Switches::ALL)?;
        let with_none = run_checker_round(is_proj, Switches::NONE)?;
        assert_eq!(with_all, with_none);
    }
    Ok(())
}

fn build_pure_wide_dag(tables: &mut Tables, spec: &WideSpec) -> Made<ExportId> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(tables, ExportNode::Const(spec.comb, empty))?;
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let mut seed = bv0;
    for idx in 1..spec.free_count {
        let bv = push_node(tables, ExportNode::BVar(idx))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    if let Some(far) = spec.far_var {
        let bv = push_node(tables, ExportNode::BVar(far))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    let mut cur = if let Some(struct_name) = spec.use_proj {
        push_node(tables, ExportNode::Proj(struct_name, 0, seed))?
    } else {
        push_node(tables, ExportNode::Let(spec.ty, seed, bv0))?
    };
    for _ in 0..spec.depth {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        cur = if let Some(struct_name) = spec.use_proj {
            push_node(tables, ExportNode::Proj(struct_name, 0, b))?
        } else {
            push_node(tables, ExportNode::Let(spec.ty, b, bv0))?
        };
    }
    Ok(cur)
}

fn check_far_scaling_case(free_count: u32, far_var: Option<u32>, is_proj: bool) -> Made<()> {
    let bind_count = far_var.map_or(free_count, |f| f.saturating_add(1));
    let mut steps_all = Vec::new();
    for depth in [1_usize, 4, 8, 12, 14, 18, 22] {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = if let Some(far) = far_var {
            if is_proj {
                build_proj_dag(&mut tables, comb, struct_name, far, depth)?
            } else {
                build_let_dag(&mut tables, comb, prop, far, depth)?
            }
        } else {
            build_pure_wide_dag(
                &mut tables,
                &WideSpec {
                    comb,
                    ty: prop,
                    free_count,
                    far_var: None,
                    depth,
                    use_proj: is_proj.then_some(struct_name),
                    share_inner_app: false,
                },
            )?
        };
        let term = term_of(&tables, dag)?;
        let prop_term = term_of(&tables, prop)?;
        let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
        let ty_all = core_all
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope_all =
            bind_locals(&mut core_all, bind_count, ty_all).map_err(|e| format!("{e:?}"))?;
        let (v1, v2, s_all) =
            eval_twice(&mut core_all, term, &scope_all).map_err(|e| format!("{e:?}"))?;
        assert_eq!(v1, v2);
        steps_all.push((depth, s_all));

        if depth <= 14 {
            let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
            let ty_none = core_none
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let scope_none =
                bind_locals(&mut core_none, bind_count, ty_none).map_err(|e| format!("{e:?}"))?;
            let (n1, n2, s_none) =
                eval_twice(&mut core_none, term, &scope_none).map_err(|e| format!("{e:?}"))?;
            assert_eq!(n1, n2);
            assert_eq!(
                v1, n1,
                "free={free_count} far={far_var:?} proj={is_proj} d={depth}"
            );
            assert_eq!(
                core_all.heap.size(),
                core_none.heap.size(),
                "extra Core.heap alloc free={free_count} far={far_var:?} proj={is_proj} d={depth}"
            );
            assert!(s_all <= s_none, "s_all={s_all} > s_none={s_none}");
            if depth == 14 {
                assert!(
                    s_none > s_all.saturating_mul(200),
                    "expected exponential gap at d=14: free={free_count} far={far_var:?} proj={is_proj} all={s_all} none={s_none}"
                );
            }
        }
    }
    let s14 = steps_all
        .iter()
        .find(|&&(d, _)| d == 14)
        .map(|&(_, s)| s)
        .ok_or("s14")?;
    let s22 = steps_all
        .iter()
        .find(|&&(d, _)| d == 22)
        .map(|&(_, s)| s)
        .ok_or("s22")?;
    assert!(
        s22 < s14.saturating_mul(3),
        "expected O(d) scaling for free={free_count} far={far_var:?} proj={is_proj}: s14={s14} s22={s22}"
    );
    Ok(())
}

#[test]
fn shared_far_and_wide_let_and_proj_dags_match_none_and_scale_linearly() -> Made<()> {
    for is_proj in [false, true] {
        for (free_count, far_var) in [(1, Some(31)), (1, Some(64)), (16, None)] {
            check_far_scaling_case(free_count, far_var, is_proj)?;
        }
    }
    Ok(())
}

fn build_far_poly_target(
    tables: &mut Tables,
    comb: NameId,
    struct_name: NameId,
    u: NameId,
    far_var: Option<u32>,
    free_count: u32,
    is_proj: bool,
) -> Made<(ExportId, ExportId)> {
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let sort_u = push_node(tables, ExportNode::Sort(pu))?;
    let sort_0 = push_node(tables, ExportNode::Sort(zero))?;
    let args_u = tables.intern_levels(&[pu]).ok_or("args_u")?;
    let f = push_node(tables, ExportNode::Const(comb, args_u))?;
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let mut seed = push_node(tables, ExportNode::App(f, bv0))?;
    seed = push_node(tables, ExportNode::App(seed, sort_u))?;
    for idx in 1..free_count {
        let bv = push_node(tables, ExportNode::BVar(idx))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    if let Some(far) = far_var {
        let bv = push_node(tables, ExportNode::BVar(far))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    let mut cur = seed;
    for _ in 0..4 {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, bv0))?;
        cur = if is_proj {
            push_node(tables, ExportNode::Proj(struct_name, 0, b))?
        } else {
            push_node(tables, ExportNode::Let(sort_0, b, bv0))?
        };
    }
    Ok((cur, sort_0))
}

fn eval_with_env(
    core: &mut Core<'_>,
    target: TermId,
    root: u32,
    ty: Val,
    levels: &[u32],
) -> Res<Val> {
    let mut scope = core.heap.scope(root)?;
    for &lvl in levels {
        let local = core.heap.local(lvl, ty)?;
        scope = if levels.len() > 16_384 {
            core.heap.deepen(&scope, local)?
        } else {
            core.heap.bind(&scope, local)?
        };
    }
    core.eval(target, &scope)
}

#[test]
fn distinct_far_and_wide_contexts_and_roots_never_alias_in_let_or_proj() -> Made<()> {
    for is_proj in [false, true] {
        for (free_count, far_var, flip_idx) in [
            (1, Some(31), 0),
            (1, Some(64), 0),
            (16, None, 0),
            (1, Some(16_384), 0),
        ] {
            let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
            let comb = tables.intern_name("comb").ok_or("comb")?;
            let struct_name = tables.intern_name("Pair").ok_or("Pair")?;
            let u = tables.intern_name("u").ok_or("u")?;
            let zero = tables.push_level(Level::Zero).ok_or("zero")?;
            let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
            let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
            let (dag, sort_0) = build_far_poly_target(
                &mut tables,
                comb,
                struct_name,
                u,
                far_var,
                free_count,
                is_proj,
            )?;
            if far_var == Some(16_384) {
                let _ = push_node(&mut tables, ExportNode::App(dag, dag))?;
            }
            let target = term_of(&tables, dag)?;
            let s0_id = term_of(&tables, sort_0)?;
            let mut library = Library::new(Vec::new());
            let params_id = library.note_params(&[u]).map_err(|e| format!("{e:?}"))?;
            let list_one = tables.intern_levels(&[one]).ok_or("list_one")?;
            let list_two = tables.intern_levels(&[two]).ok_or("list_two")?;
            let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
            let mut plain = make_core(&tables, &library, LIMITS, Switches::NONE);
            let ty_a = core
                .eval(s0_id, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let ty_b = plain
                .eval(s0_id, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let roots_a = [
                core.root(params_id, list_one.0)
                    .map_err(|e| format!("{e:?}"))?,
                core.root(params_id, list_two.0)
                    .map_err(|e| format!("{e:?}"))?,
            ];
            let roots_b = [
                plain
                    .root(params_id, list_one.0)
                    .map_err(|e| format!("{e:?}"))?,
                plain
                    .root(params_id, list_two.0)
                    .map_err(|e| format!("{e:?}"))?,
            ];
            let bind_count =
                usize::try_from(far_var.map_or(free_count, |f| f.saturating_add(1))).unwrap_or(0);
            if bind_count > 16_384 {
                core.caches.recall.soft_chain.entries.reserve_exact(64);
            }
            let mut seen = Vec::new();
            let base: Vec<u32> = (0..u32::try_from(bind_count).unwrap_or(0)).collect();
            let mut flip_near = base.clone();
            if let Some(s) = flip_near.last_mut() {
                *s = 999;
            }
            let mut flip_high = base.clone();
            if let Some(s) = flip_high.get_mut(flip_idx) {
                *s = 888;
            }
            for (&ra, &rb) in roots_a.iter().zip(&roots_b) {
                for env in [&base, &flip_near, &flip_high] {
                    let va = eval_with_env(&mut core, target, ra, ty_a, env)
                        .map_err(|e| format!("{e:?}"))?;
                    let vb = eval_with_env(&mut plain, target, rb, ty_b, env)
                        .map_err(|e| format!("{e:?}"))?;
                    assert!(val_tree_eq(&core, va, &plain, vb));
                    assert!(
                        !seen.contains(&va),
                        "aliased context in is_proj={is_proj} far={far_var:?}"
                    );
                    seen.push(va);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn monotone_budget_parity_for_randomized_far_and_wide_let_proj() -> Made<()> {
    let mut state = 0x5f37_59df_9e37_79b9_u64;
    let mut next = || -> u32 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state >> 32).unwrap_or(0)
    };
    let far_choices: [Option<u32>; 5] = [None, Some(31), Some(32), Some(64), Some(129)];
    let mut cases: Vec<(u32, Option<u32>, usize, bool)> = vec![
        (1, Some(600), 2, false),
        (1, Some(600), 2, true),
        (15, None, 3, false),
        (15, None, 3, true),
    ];
    for _ in 0..16_usize {
        let far_var = far_choices
            .get(usize::try_from(next() % 5).unwrap_or(0))
            .copied()
            .flatten();
        let free_count = if far_var.is_some() {
            (next() % 12).saturating_add(1)
        } else {
            (next() % 6).saturating_add(15)
        };
        let depth = usize::try_from((next() % 5).saturating_add(1)).unwrap_or(1);
        let is_proj = (next() & 1) != 0;
        cases.push((free_count, far_var, depth, is_proj));
    }
    for (free_count, far_var, depth, is_proj) in cases {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = build_pure_wide_dag(
            &mut tables,
            &WideSpec {
                comb,
                ty: prop,
                free_count,
                far_var,
                depth,
                use_proj: is_proj.then_some(struct_name),
                share_inner_app: false,
            },
        )?;
        let term = term_of(&tables, dag)?;
        let ty_term = term_of(&tables, prop)?;
        let bind_count = far_var.map_or(free_count, |f| f.saturating_add(1));
        for kind in [0_u8, 1, 2] {
            let min_none = min_limit(
                &tables,
                &library,
                term,
                ty_term,
                bind_count,
                Switches::NONE,
                kind,
            )?;
            let min_all = min_limit(
                &tables,
                &library,
                term,
                ty_term,
                bind_count,
                Switches::ALL,
                kind,
            )?;
            assert!(
                min_all <= min_none,
                "budget regression kind={kind} free={free_count} far={far_var:?} d={depth} proj={is_proj}: all={min_all} > none={min_none}"
            );
            let min_val = min_limit(
                &tables, &library, term, ty_term, bind_count, VALUE_ONLY, kind,
            )?;
            assert!(
                min_val <= min_none,
                "value-only regression kind={kind} free={free_count} far={far_var:?} d={depth} proj={is_proj}: val={min_val} > none={min_none}"
            );
        }
    }
    Ok(())
}

#[test]
fn isolated_soft_far_never_evicts_cells_or_inline_app_entries() -> Made<()> {
    use super::super::recall::{Found, Key, Recall, WIDE};
    use super::super::table::{hash1, pair};

    let mut recall = Recall::new();
    let k_cell = Key {
        words: [0; WIDE],
        hash: 0,
        used: 0,
        cell: Val(77),
    };
    let cell_found = Found {
        value: Val(101),
        ty: Val(202),
    };
    recall.store(&k_cell, cell_found, false);
    let mut inline_keys = Vec::new();
    for (idx, used) in [2_usize, 4, 8, WIDE].into_iter().enumerate() {
        let mut words = [0_u32; WIDE];
        words[0] = u32::try_from(idx.saturating_add(10)).unwrap_or(10);
        let key = Key {
            words,
            hash: hash1(pair(words[0], 99)),
            used,
            cell: Val::NONE,
        };
        let found = Found {
            value: Val(300_u32.saturating_add(u32::try_from(idx).unwrap_or(0))),
            ty: Val(400_u32.saturating_add(u32::try_from(idx).unwrap_or(0))),
        };
        recall.store(&key, found, false);
        inline_keys.push((key, found));
    }
    for i in 0_u32..5_000 {
        let base = recall.soft_far.buf.len();
        for w in 0_u32..60 {
            recall
                .soft_far
                .buf
                .push(i.wrapping_mul(131).wrapping_add(w));
        }
        let end = recall.soft_far.buf.len();
        let hash = hash1(pair(i.wrapping_add(1), 555));
        let pending = i.trailing_zeros() >= 3;
        super::shared::store_far(
            &mut recall.soft_far,
            (base, end),
            hash,
            Val(i.saturating_add(10_000)),
            pending,
        );
        recall.soft_far.buf.truncate(base);
    }
    recall.forget_noted();
    let got_cell = recall.find(&k_cell);
    assert_eq!(
        (got_cell.value, got_cell.ty),
        (cell_found.value, cell_found.ty)
    );
    for (key, expected) in &inline_keys {
        let got = recall.find(key);
        assert_eq!((got.value, got.ty), (expected.value, expected.ty));
    }
    recall.clear();
    assert_eq!(recall.held(), 0);
    assert_eq!(recall.find(&k_cell).value, Val::NONE);

    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut app_base = bv0;
    for _ in 0..6 {
        let a = push_node(&mut tables, ExportNode::App(f, app_base))?;
        app_base = push_node(&mut tables, ExportNode::App(a, bv0))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let far_let = build_let_dag(&mut tables, comb, prop, 31, 10)?;
    let app_term = term_of(&tables, app_base)?;
    let far_term = term_of(&tables, far_let)?;
    let prop_term = term_of(&tables, prop)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = core
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, 32, ty).map_err(|e| format!("{e:?}"))?;
    let a1 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let _ = core.eval(far_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_before = core.steps;
    let a2 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    assert_eq!(a1, a2);
    assert_eq!(core.steps.saturating_sub(s_before), 1);
    Ok(())
}

#[test]
fn adversarial_far_let_and_proj_errors_and_stale_scope() -> Made<()> {
    for is_proj in [false, true] {
        for (free_count, far_var) in [(1, Some(31)), (1, Some(64)), (1, Some(512)), (16, None)] {
            let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
            let dag = build_wide_let_dag(
                &mut tables,
                &WideSpec {
                    comb,
                    ty: prop,
                    free_count,
                    far_var,
                    depth: 6,
                    use_proj: is_proj.then_some(struct_name),
                    share_inner_app: false,
                },
            )?;
            let term = term_of(&tables, dag)?;
            let prop_term = term_of(&tables, prop)?;
            let bind_count = far_var.map_or(free_count, |f| f.saturating_add(1));
            for fail_limits in [
                Limits {
                    max_steps: 4,
                    ..LIMITS
                },
                Limits {
                    max_depth: 3,
                    ..LIMITS
                },
                Limits {
                    max_nodes: 40,
                    ..LIMITS
                },
            ] {
                let mut ca = make_core(&tables, &library, fail_limits, Switches::ALL);
                let mut cn = make_core(&tables, &library, fail_limits, Switches::NONE);
                let (Ok(ta), Ok(tn)) = (
                    ca.eval(prop_term, &Scope::empty()),
                    cn.eval(prop_term, &Scope::empty()),
                ) else {
                    continue;
                };
                let (Ok(sa), Ok(sn)) = (
                    bind_locals(&mut ca, bind_count, ta),
                    bind_locals(&mut cn, bind_count, tn),
                ) else {
                    continue;
                };
                let (d0, a0, v0) = (ca.depth, ca.args.len(), ca.heap.vars_len());
                assert_eq!(ca.eval(term, &sa), cn.eval(term, &sn));
                assert_eq!(
                    (
                        ca.depth,
                        ca.args.len(),
                        ca.heap.vars_len(),
                        ca.caches.recall.soft_far.buf.len(),
                        ca.caches.recall.soft_deep.buf.len(),
                    ),
                    (d0, a0, v0, 0, 0)
                );
            }
            let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
            let stale_ty = core
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let stale_scope =
                bind_locals(&mut core, bind_count, stale_ty).map_err(|e| format!("{e:?}"))?;
            assert_eq!(
                core.eval(term, &Scope::empty()),
                Err(Code::from(Fail::Loose))
            );
            assert_eq!(
                (
                    core.caches.recall.soft_far.buf.len(),
                    core.caches.recall.soft_deep.buf.len(),
                ),
                (0, 0)
            );
            core.heap.clear();
            let err = core.eval(term, &stale_scope);
            assert_eq!(err, Err(Code::from(Fail::Invalid)));
            assert_eq!(
                (
                    core.caches.recall.soft_far.buf.len(),
                    core.caches.recall.soft_deep.buf.len(),
                ),
                (0, 0)
            );
        }
    }
    Ok(())
}

struct FarCheckerFixture {
    fx: CheckerFixture,
    bad_alt_ty: ExportId,
    binders: u32,
}

fn build_far_side(
    tables: &mut Tables,
    f: ExportId,
    elem_c: ExportId,
    seed_c: ExportId,
    pair_name: Option<NameId>,
    free_var: u32,
    alter: bool,
) -> Made<ExportId> {
    let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
    for step in 0..8_usize {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        cur = if let Some(name) = pair_name {
            let idx = u32::from(alter && step == 0);
            push_node(tables, ExportNode::Proj(name, idx, b))?
        } else {
            let bv0 = push_node(tables, ExportNode::BVar(0))?;
            let inner = if alter && step == 0 {
                push_node(tables, ExportNode::App(a, seed_c))?
            } else {
                b
            };
            push_node(tables, ExportNode::Let(elem_c, inner, bv0))?
        };
    }
    Ok(cur)
}

fn wrap_binders(
    tables: &mut Tables,
    count: u32,
    ty: ExportId,
    mut inner: ExportId,
    is_lam: bool,
) -> Made<ExportId> {
    for _ in 0..count {
        inner = if is_lam {
            push_node(tables, ExportNode::Lam(ty, inner))?
        } else {
            push_node(tables, ExportNode::Forall(ty, inner))?
        };
    }
    Ok(inner)
}

fn wrap_thm_ty(
    tables: &mut Tables,
    binders: u32,
    elem_c: ExportId,
    pred_ty: ExportId,
    p_lhs: ExportId,
    p_rhs: ExportId,
) -> Made<ExportId> {
    let t = push_node(tables, ExportNode::Forall(p_lhs, p_rhs))?;
    let m = push_node(tables, ExportNode::Forall(pred_ty, t))?;
    wrap_binders(tables, binders, elem_c, m, false)
}

fn build_far_checker_fixture(is_proj: bool, binders: u32) -> Made<FarCheckerFixture> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let sort0 = push_node(&mut tables, ExportNode::Sort(zero))?;
    let sort1 = push_node(&mut tables, ExportNode::Sort(one))?;
    let elem = tables.intern_name("Elem").ok_or("Elem")?;
    let seed = tables.intern_name("seed").ok_or("seed")?;
    let comb = tables.intern_name("comb").ok_or("comb")?;
    let pair_name = tables.intern_name("Pair").ok_or("Pair")?;
    let lhs_name = tables.intern_name("lhs").ok_or("lhs")?;
    let ok_name = tables.intern_name("ok").ok_or("ok")?;
    let bad_conv_name = tables.intern_name("bad_conv").ok_or("bad_conv")?;
    let bad_ty_name = tables.intern_name("bad_ty").ok_or("bad_ty")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;

    let elem_c = push_node(&mut tables, ExportNode::Const(elem, empty))?;
    let seed_c = push_node(&mut tables, ExportNode::Const(seed, empty))?;
    let pair_c = push_node(&mut tables, ExportNode::Const(pair_name, empty))?;
    let pair_list = pair_decls(&mut tables, elem_c)?;
    let comb_ret = if is_proj { pair_c } else { elem_c };
    let pi2 = push_node(&mut tables, ExportNode::Forall(elem_c, comb_ret))?;
    let comb_ty = push_node(&mut tables, ExportNode::Forall(elem_c, pi2))?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let maybe_pair = is_proj.then_some(pair_name);
    let (below, above) = (binders.saturating_sub(1), binders.saturating_add(1));
    let body_lhs = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, below, false)?;
    let body_ok = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, above, false)?;
    let body_bad_env = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, binders, false)?;
    let body_bad_alt = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, above, true)?;
    let lhs_lam = wrap_binders(&mut tables, binders, elem_c, body_lhs, true)?;
    let lhs_ty = wrap_binders(&mut tables, binders, elem_c, elem_c, false)?;
    let bad_ty = wrap_binders(&mut tables, binders, elem_c, sort0, false)?;
    let lhs_c = push_node(&mut tables, ExportNode::Const(lhs_name, empty))?;
    let mut lhs_applied = lhs_c;
    for i in (0..binders).rev() {
        let bv = push_node(&mut tables, ExportNode::BVar(i.saturating_add(1)))?;
        lhs_applied = push_node(&mut tables, ExportNode::App(lhs_applied, bv))?;
    }
    let pred_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort1))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let bv1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let p_lhs = push_node(&mut tables, ExportNode::App(bv0, lhs_applied))?;
    let p_rhs = push_node(&mut tables, ExportNode::App(bv1, body_bad_env))?;
    let p_alt = push_node(&mut tables, ExportNode::App(bv1, body_bad_alt))?;
    let p_ok = push_node(&mut tables, ExportNode::App(bv1, body_ok))?;
    let ok_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_ok)?;
    let bad_conv_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_rhs)?;
    let bad_alt_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_alt)?;
    let h = push_node(&mut tables, ExportNode::Lam(p_lhs, bv0))?;
    let p = push_node(&mut tables, ExportNode::Lam(pred_ty, h))?;
    let ok_val = wrap_binders(&mut tables, binders, elem_c, p, true)?;
    let axioms = [
        ("Elem", expr_of(&tables, sort1)?),
        ("seed", expr_of(&tables, elem_c)?),
        ("comb", expr_of(&tables, comb_ty)?),
    ];
    Ok(FarCheckerFixture {
        fx: CheckerFixture {
            tables,
            pair_list,
            axioms,
            lhs_name,
            lhs_ty,
            lhs_lam,
            ok_name,
            ok_ty,
            ok_val,
            bad_conv_name,
            bad_conv_ty,
            bad_ty_name,
            bad_ty,
        },
        bad_alt_ty,
        binders,
    })
}

fn fresh_far_checker(
    is_proj: bool,
    switches: Switches,
    binders: u32,
) -> Made<(FarCheckerFixture, Checker)> {
    let mut ffx = build_far_checker_fixture(is_proj, binders)?;
    let policy = AxiomPolicy::custom(vec![
        String::from("Elem"),
        String::from("seed"),
        String::from("comb"),
    ]);
    let mut checker = Checker::new(&mut ffx.fx.tables, policy, LIMITS, switches, true)
        .map_err(|e| format!("{e:?}"))?;
    for (i, &(name, ty)) in ffx.fx.axioms.iter().enumerate() {
        if i == 2 {
            checker
                .admit(&mut ffx.fx.tables, &ffx.fx.pair_list)
                .map_err(|e| format!("{e:?}"))?;
        }
        checker
            .admit(
                &mut ffx.fx.tables,
                &[Declaration::Axiom {
                    header: header(name, ty),
                    is_unsafe: false,
                }],
            )
            .map_err(|e| format!("{e:?}"))?;
    }
    checker
        .admit_entry(
            &mut ffx.fx.tables,
            &Entry {
                name: ffx.fx.lhs_name,
                params: &[],
                ty: ffx.fx.lhs_ty,
                value: ffx.fx.lhs_lam,
                hints: Some(ReducibilityHint::Regular(0)),
            },
        )
        .map_err(|e| format!("{e:?}"))?;
    Ok((ffx, checker))
}

#[test]
fn checker_shared_far_let_and_proj_rejects_mismatched_far_env() -> Made<()> {
    for (is_proj, binders) in [false, true]
        .into_iter()
        .flat_map(|p| [32_u32, 513, 1025].map(|b| (p, b)))
    {
        for switches in [Switches::ALL, Switches::NONE] {
            let (mut ok_ffx, mut ok_checker) = fresh_far_checker(is_proj, switches, binders)?;
            assert_eq!(ok_ffx.binders, binders);
            let ok_res = ok_checker.admit_entry(
                &mut ok_ffx.fx.tables,
                &Entry {
                    name: ok_ffx.fx.ok_name,
                    params: &[],
                    ty: ok_ffx.fx.ok_ty,
                    value: ok_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                ok_res.is_ok(),
                "is_proj={is_proj} binders={binders} sw={switches:?} err={ok_res:?}"
            );

            let (mut bad_ffx, mut bad_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let bad_res = bad_checker.admit_entry(
                &mut bad_ffx.fx.tables,
                &Entry {
                    name: bad_ffx.fx.bad_conv_name,
                    params: &[],
                    ty: bad_ffx.fx.bad_conv_ty,
                    value: bad_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(bad_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "far env mismatch accepted! is_proj={is_proj} binders={binders} sw={switches:?} got={bad_res:?}"
            );

            let (mut alt_ffx, mut alt_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let alt_res = alt_checker.admit_entry(
                &mut alt_ffx.fx.tables,
                &Entry {
                    name: alt_ffx.fx.bad_conv_name,
                    params: &[],
                    ty: alt_ffx.bad_alt_ty,
                    value: alt_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(alt_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "altered far step-0 accepted! is_proj={is_proj} binders={binders} sw={switches:?} got={alt_res:?}"
            );

            let (mut ty_ffx, mut ty_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let ty_res = ty_checker.admit_entry(
                &mut ty_ffx.fx.tables,
                &Entry {
                    name: ty_ffx.fx.bad_ty_name,
                    params: &[],
                    ty: ty_ffx.fx.bad_ty,
                    value: ty_ffx.fx.lhs_lam,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(ty_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "is_proj={is_proj} binders={binders} sw={switches:?} got={ty_res:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn shared_let_and_proj_dags_memoize_past_range_512_up_to_the_far_cap() -> Made<()> {
    for is_proj in [false, true] {
        for far in [511_u32, 512, 1023, 4095, 16_383] {
            check_far_scaling_case(1, Some(far), is_proj)?;
        }
    }
    Ok(())
}

#[test]
fn ranges_past_the_far_cap_fall_back_without_touching_soft_far() -> Made<()> {
    for is_proj in [false, true] {
        for (far, in_far, in_deep) in [
            (511_u32, true, false),
            (512, false, true),
            (16_383, false, true),
            (16_384, false, false),
            (20_000, false, false),
        ] {
            let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
            let dag = if is_proj {
                build_proj_dag(&mut tables, comb, struct_name, far, 10)?
            } else {
                build_let_dag(&mut tables, comb, prop, far, 10)?
            };
            let term = term_of(&tables, dag)?;
            let prop_term = term_of(&tables, prop)?;
            let mut runs = Vec::new();
            for switches in [Switches::ALL, Switches::NONE] {
                let mut core = make_core(&tables, &library, LIMITS, switches);
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
                let ty = core
                    .eval(prop_term, &Scope::empty())
                    .map_err(|e| format!("{e:?}"))?;
                let scope = bind_locals(&mut core, far.saturating_add(1), ty)
                    .map_err(|e| format!("{e:?}"))?;
                let (v1, v2, steps) =
                    eval_twice(&mut core, term, &scope).map_err(|e| format!("{e:?}"))?;
                assert_eq!(v1, v2);
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
                if (in_far || in_deep) && switches == Switches::ALL {
                    assert_eq!(steps, 35_u64.saturating_add(u64::from(is_proj)));
                    let sf = target_far(&core.caches.recall, in_deep);
                    let words = usize::try_from(far.saturating_sub(28)).map_err(|_| "range")?;
                    let slots = if is_proj { 8 } else { 16 };
                    assert_eq!(sf.words.capacity(), words.saturating_mul(slots));
                    assert_eq!(sf.buf.capacity(), words.saturating_add(1));
                    assert_eq!(sf.slots.capacity(), 256);
                }
                let held_far = core.caches.recall.soft_far.held();
                let held_deep = core.caches.recall.soft_deep.held();
                assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(core.caches.recall.soft_deep.buf.len(), 0);
                runs.push((v1, steps, core.heap.size(), held_far, held_deep));
            }
            let (Some(&(va, sa, ha, far_all, deep_all)), Some(&(vn, sn, hn, far_none, deep_none))) =
                (runs.first(), runs.get(1))
            else {
                return Err(String::from("runs"));
            };
            assert_eq!(
                (va, ha, far_none, deep_none),
                (vn, hn, 0, 0),
                "far={far} proj={is_proj}"
            );
            assert!(sa <= sn, "far={far} proj={is_proj} all={sa} none={sn}");
            assert_eq!(
                (far_all > 0, deep_all > 0),
                (in_far, in_deep),
                "far={far} proj={is_proj}"
            );
            if in_far || in_deep {
                assert!(sn > sa.saturating_mul(16), "far={far} proj={is_proj}");
            }
        }
    }
    Ok(())
}

#[test]
fn far_cliffs_past_range_512_stay_monotone_under_every_switch() -> Made<()> {
    for (far, depth, is_proj) in [
        (511_u32, 3_usize, false),
        (512, 3, false),
        (512, 3, true),
        (1023, 2, false),
        (1023, 2, true),
        (16_383, 2, true),
    ] {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = build_pure_wide_dag(
            &mut tables,
            &WideSpec {
                comb,
                ty: prop,
                free_count: 3,
                far_var: Some(far),
                depth,
                use_proj: is_proj.then_some(struct_name),
                share_inner_app: false,
            },
        )?;
        let term = term_of(&tables, dag)?;
        let ty_term = term_of(&tables, prop)?;
        let bind_count = far.saturating_add(1);
        for kind in [0_u8, 1, 2] {
            let cliff =
                |switches| min_limit(&tables, &library, term, ty_term, bind_count, switches, kind);
            let none = cliff(Switches::NONE)?;
            let all = cliff(Switches::ALL)?;
            let value = cliff(VALUE_ONLY)?;
            assert!(
                all <= none && value <= none,
                "kind={kind} far={far} d={depth} proj={is_proj}: all={all} value={value} none={none}"
            );
        }
    }
    Ok(())
}

fn check_exact_cliff(
    tables: &Tables,
    library: &Library,
    term: TermId,
    ty_term: TermId,
    bind_count: u32,
    switches: Switches,
    (kind, cap): (u8, u64),
) -> bool {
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
    core.eval(term, &scope)
        .and_then(|_| core.eval(term, &scope))
        .is_ok()
}

fn build_mixed_range_fixture(
    is_proj: bool,
    cold_count: u32,
) -> Made<(Tables, Library, ExportId, ExportId, ExportId, Vec<ExportId>)> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let hot = if is_proj {
        build_proj_dag(&mut tables, comb, struct_name, 511, 6)?
    } else {
        build_let_dag(&mut tables, comb, prop, 511, 6)?
    };
    let mut deep_hot = hot;
    for _ in 0..6 {
        deep_hot = if is_proj {
            push_node(&mut tables, ExportNode::Proj(struct_name, 0, deep_hot))?
        } else {
            let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
            push_node(&mut tables, ExportNode::Let(prop, deep_hot, bv0))?
        };
    }
    let mut spine = push_node(&mut tables, ExportNode::App(prop, deep_hot))?;
    let mut colds = Vec::new();
    for idx in 0..cold_count {
        let bv = push_node(
            &mut tables,
            ExportNode::BVar(16_383_u32.saturating_sub(idx)),
        )?;
        let mut inner = prop;
        for _ in 0..5 {
            inner = push_node(&mut tables, ExportNode::App(inner, bv))?;
        }
        let cold = if is_proj {
            push_node(&mut tables, ExportNode::Proj(struct_name, 0, inner))?
        } else {
            let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
            push_node(&mut tables, ExportNode::Let(prop, inner, bv0))?
        };
        let _ = push_node(&mut tables, ExportNode::App(prop, cold))?;
        spine = push_node(&mut tables, ExportNode::App(spine, cold))?;
        colds.push(cold);
    }
    spine = push_node(&mut tables, ExportNode::App(spine, hot))?;
    Ok((tables, library, prop, hot, spine, colds))
}

fn verify_mixed_range_isolation(
    tables: &Tables,
    library: &Library,
    ty_term: TermId,
    hot: ExportId,
    colds: &[ExportId],
    bind_count: u32,
) -> Made<()> {
    let mut core = make_core(tables, library, LIMITS, Switches::ALL);
    let ty = core
        .eval(ty_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, bind_count, ty).map_err(|e| format!("{e:?}"))?;
    let hot_term = term_of(tables, hot)?;
    let _ = core.eval(hot_term, &scope).map_err(|e| format!("{e:?}"))?;
    let far_before = (
        core.caches.recall.soft_far.slots.clone(),
        core.caches.recall.soft_far.words.clone(),
        core.caches.recall.soft_far.len,
        core.caches.recall.soft_far.buf.len(),
    );
    assert!(far_before.2 > 0);
    assert_eq!(core.caches.recall.soft_deep.held(), 0);

    let mut deep_wiped = false;
    let mut prev_deep_words = 0_usize;
    for &cold in colds {
        let cold_term = term_of(tables, cold)?;
        let _ = core.eval(cold_term, &scope).map_err(|e| format!("{e:?}"))?;
        let cur_words = core.caches.recall.soft_deep.words.len();
        if cur_words < prev_deep_words {
            deep_wiped = true;
        }
        prev_deep_words = cur_words;
    }
    assert!(
        deep_wiped,
        "expected soft_deep arena wipe during 65 cold deep keys"
    );
    assert_eq!(
        (
            core.caches.recall.soft_far.slots.as_slice(),
            core.caches.recall.soft_far.words.as_slice(),
            core.caches.recall.soft_far.len,
            core.caches.recall.soft_far.buf.len(),
        ),
        (
            far_before.0.as_slice(),
            far_before.1.as_slice(),
            far_before.2,
            far_before.3,
        )
    );
    Ok(())
}

#[test]
fn mixed_range_deep_overflow_and_collisions_never_regress_legacy_far_cliffs() -> Made<()> {
    let bind_count = 16_384_u32;
    let (tables, library, prop, hot, spine, colds) = build_mixed_range_fixture(true, 65)?;
    let term = term_of(&tables, spine)?;
    let ty_term = term_of(&tables, prop)?;

    let mut all_cliffs = [0_u64; 3];
    let mut none_cliffs = [0_u64; 3];
    for kind in 0_u8..3 {
        let none = min_limit(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::NONE,
            kind,
        )?;
        let all = min_limit(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            kind,
        )?;
        let value = min_limit(
            &tables, &library, term, ty_term, bind_count, VALUE_ONLY, kind,
        )?;
        assert!(
            all <= none && value <= none,
            "mixed proj kind={kind}: all={all} value={value} none={none}"
        );
        assert!(check_exact_cliff(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            (kind, all),
        ));
        assert!(!check_exact_cliff(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            (kind, all.saturating_sub(1)),
        ));
        if let Some(slot) = all_cliffs.get_mut(usize::from(kind)) {
            *slot = all;
        }
        if let Some(slot) = none_cliffs.get_mut(usize::from(kind)) {
            *slot = none;
        }
    }
    assert_eq!(all_cliffs, [313, 13, 16_539]);
    let [steps, depth, nodes] = none_cliffs;
    let [cached_steps, ..] = all_cliffs;
    assert!(steps > cached_steps);
    assert_eq!((depth, nodes), (13, 16_539));

    let (let_tables, let_library, let_prop, _, let_spine, _) =
        build_mixed_range_fixture(false, 65)?;
    let let_term = term_of(&let_tables, let_spine)?;
    let let_ty = term_of(&let_tables, let_prop)?;
    for kind in 0_u8..3 {
        let none = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            Switches::NONE,
            kind,
        )?;
        let all = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            Switches::ALL,
            kind,
        )?;
        let value = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            VALUE_ONLY,
            kind,
        )?;
        assert!(
            all <= none && value <= none,
            "mixed let kind={kind}: all={all} value={value} none={none}"
        );
    }

    verify_mixed_range_isolation(&tables, &library, ty_term, hot, &colds, bind_count)
}

fn open_warm_tail(core: &mut Core<'_>) -> Res<(TermId, Val)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut tail = core.make(Node::BVar(6))?;
    for _ in 0..5 {
        tail = core.make(Node::Pi(prop, tail))?;
    }
    Ok((tail, core.eval(prop, &Scope::empty())?))
}

fn compare_warm_tail(
    core: &mut Core<'_>,
    tail: TermId,
    dom: Val,
    capture: Val,
    right: u32,
) -> Res<u64> {
    let mut scope = Scope::empty();
    for _ in 0..right {
        core.heap.extend(&mut scope, dom)?;
    }
    core.heap.extend(&mut scope, capture)?;
    let mut close = |index| {
        let var = core.make(Node::BVar(index))?;
        let pi = core.make(Node::Pi(var, tail))?;
        core.eval(pi, &scope)
    };
    let (a, b) = (close(1)?, close(right)?);
    assert_ne!(a, b);
    let start = core.steps;
    assert!(core.conv(a, b)?);
    Ok(core.steps.saturating_sub(start))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WarmDeepTrace {
    total_steps: u64,
    first_a: u64,
    first_b: u64,
    recheck_a: u64,
    gen_before: u64,
    gen_after: u64,
    deep_wiped: bool,
}

fn run_warm_deep_trace(
    tables: &Tables,
    library: &Library,
    ty_term: TermId,
    colds: &[ExportId],
    limits: Limits,
    count: usize,
    pending_rollback: bool,
) -> Res<WarmDeepTrace> {
    let mut core = make_core(tables, library, limits, Switches::ALL);
    let ty = core.eval(ty_term, &Scope::empty())?;
    let scope = bind_locals(&mut core, 16_384, ty)?;
    let (tail, dom) = open_warm_tail(&mut core)?;
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let cap_a = core.sort(zero)?;
    let cap_b = core.sort(one)?;
    let first_a = compare_warm_tail(&mut core, tail, dom, cap_a, 2)?;
    let first_b = compare_warm_tail(&mut core, tail, dom, cap_b, 2)?;
    let gen_before = core.caches.recall.evictions;
    let mut deep_wiped = false;
    if pending_rollback {
        core.caches.begin_pending();
        for &cold in colds.iter().take(count) {
            let cold_term = tables
                .resolve_export(cold)
                .map(|expr| TermId(expr.0))
                .ok_or(Fail::Invalid)?;
            let _ = core.eval(cold_term, &scope)?;
        }
        assert_ne!(core.caches.recall.soft_deep.noted.len(), 0);
        core.caches.end_pending();
        assert_eq!(core.caches.recall.soft_deep.held_pending(), 0);
    } else {
        let mut prev_words = 0_usize;
        for &cold in colds.iter().take(count) {
            let cold_term = tables
                .resolve_export(cold)
                .map(|expr| TermId(expr.0))
                .ok_or(Fail::Invalid)?;
            let _ = core.eval(cold_term, &scope)?;
            let cur_words = core.caches.recall.soft_deep.words.len();
            if cur_words < prev_words {
                deep_wiped = true;
            }
            prev_words = cur_words;
        }
    }
    let gen_after = core.caches.recall.evictions;
    let recheck_a = compare_warm_tail(&mut core, tail, dom, cap_a, 3)?;
    Ok(WarmDeepTrace {
        total_steps: core.steps,
        first_a,
        first_b,
        recheck_a,
        gen_before,
        gen_after,
        deep_wiped,
    })
}

#[test]
fn warm_binders_survive_deep_arena_wipe_and_pending_rollback() -> Made<()> {
    let (tables, library, prop, _, _, colds) = build_mixed_range_fixture(true, 65)?;
    let ty_term = term_of(&tables, prop)?;
    for (count, pending_rollback, want_steps, want_wipe) in [
        (64_usize, false, 155_u64, false),
        (65, false, 157, true),
        (1, true, 29, false),
    ] {
        let full = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            LIMITS,
            count,
            pending_rollback,
        )
        .map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            (full.first_a, full.first_b, full.recheck_a, full.total_steps),
            (8, 8, 3, want_steps),
            "count={count} pending_rollback={pending_rollback}"
        );
        assert_eq!(
            full.gen_after, full.gen_before,
            "legacy generation advanced on deep-only event: count={count} pending_rollback={pending_rollback}"
        );
        assert_eq!(
            full.deep_wiped, want_wipe,
            "count={count} pending_rollback={pending_rollback}"
        );
        let at_cap = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            Limits {
                max_steps: want_steps,
                ..LIMITS
            },
            count,
            pending_rollback,
        );
        assert_eq!(
            at_cap,
            Ok(full),
            "exact cap rejected: count={count} pending_rollback={pending_rollback}"
        );
        let below_cap = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            Limits {
                max_steps: want_steps.saturating_sub(1),
                ..LIMITS
            },
            count,
            pending_rollback,
        );
        assert_eq!(
            below_cap,
            Err(Code::STEPS),
            "cap - 1 accepted: count={count} pending_rollback={pending_rollback}"
        );
    }
    Ok(())
}

fn far_key(id: u32, len: usize, twist: u32) -> Vec<u32> {
    (0..len)
        .map(|at| {
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            if at == 0 {
                id
            } else if at.trailing_zeros() >= 3 {
                0
            } else {
                id.wrapping_mul(0x9e37).wrapping_add(at).wrapping_add(twist)
            }
        })
        .collect()
}

fn target_far(recall: &super::super::recall::Recall, deep: bool) -> &super::super::recall::SoftFar {
    if deep {
        &recall.soft_deep
    } else {
        &recall.soft_far
    }
}

fn target_far_mut(
    recall: &mut super::super::recall::Recall,
    deep: bool,
) -> &mut super::super::recall::SoftFar {
    if deep {
        &mut recall.soft_deep
    } else {
        &mut recall.soft_far
    }
}

fn store_into(
    sf: &mut super::super::recall::SoftFar,
    key: &[u32],
    hash: u32,
    value: Val,
    pending: bool,
) -> bool {
    let base = sf.buf.len();
    sf.buf.extend_from_slice(key);
    let end = sf.buf.len();
    let evicted = super::shared::store_far(sf, (base, end), hash, value, pending);
    sf.buf.truncate(base);
    evicted
}

const MODEL_FAR_START: usize = 1 << 8;
const MODEL_FAR_PENDING: u32 = 1 << 31;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ModelSlot {
    key_idx: usize,
    hash: u32,
    off: usize,
    len: usize,
    value: u32,
    pending: bool,
}

struct FarModel {
    keys: Vec<(Vec<u32>, u32)>,
    slots: Vec<Option<ModelSlot>>,
    noted: Vec<usize>,
    kept: alloc::collections::BTreeMap<usize, u32>,
    pending: alloc::collections::BTreeMap<usize, u32>,
    words_len: usize,
    live_len: usize,
    words_cap: usize,
    mark: Option<usize>,
    kept_words: usize,
    grows: usize,
    wipes: usize,
    pending_overflows: usize,
    promotions: usize,
    committed_evictions: usize,
    pending_evictions: usize,
    pending_skips: usize,
}

impl FarModel {
    const fn new(keys: Vec<(Vec<u32>, u32)>, words_cap: usize) -> Self {
        Self {
            keys,
            slots: Vec::new(),
            noted: Vec::new(),
            kept: alloc::collections::BTreeMap::new(),
            pending: alloc::collections::BTreeMap::new(),
            words_len: 0,
            live_len: 0,
            words_cap,
            mark: None,
            kept_words: 0,
            grows: 0,
            wipes: 0,
            pending_overflows: 0,
            promotions: 0,
            committed_evictions: 0,
            pending_evictions: 0,
            pending_skips: 0,
        }
    }

    fn check_exact(&self, sf: &super::super::recall::SoftFar) {
        assert_eq!(
            self.kept.len().saturating_add(self.pending.len()),
            self.live_len
        );
        for (at, (key, hash)) in self.keys.iter().enumerate() {
            let got = sf.find(key, *hash);
            let want = self
                .kept
                .get(&at)
                .or_else(|| self.pending.get(&at))
                .copied()
                .map_or(Val::NONE, Val);
            assert_eq!(got, want, "exact mismatch key={at}");
        }
        assert_eq!(sf.slots.len(), self.slots.len());
        assert_eq!(sf.words.len(), self.words_len);
        assert_eq!(sf.len, self.live_len);
        assert_eq!(sf.held(), self.live_len);
        assert_eq!(sf.held_pending(), self.pending.len());
        assert_eq!(sf.noted.len(), self.noted.len());
        assert!(sf.slots.len() <= super::super::recall::FAR_CAP);
        assert!(sf.words.len() <= self.words_cap);
        assert_eq!(sf.buf.len(), 0);
    }

    fn check_kept_preserved(
        &self,
        sf: &super::super::recall::SoftFar,
        snapshot: &alloc::collections::BTreeMap<usize, u32>,
    ) {
        for (&at, &val) in snapshot {
            if let Some((key, hash)) = self.keys.get(at) {
                assert_eq!(
                    sf.find(key, *hash),
                    Val(val),
                    "committed key {at} unexpectedly lost or mutated"
                );
            }
        }
    }

    fn rehash(&self, next: usize) -> Option<(Vec<Option<ModelSlot>>, usize)> {
        use super::super::recall::FAR_PROBE;
        use super::super::table::index;

        let mut slots = vec![None; next];
        let mask = next.wrapping_sub(1);
        let window = next.min(FAR_PROBE);
        let mut live = 0_usize;
        for entry in &self.slots {
            let Some(slot) = *entry else {
                continue;
            };
            if slot.pending {
                continue;
            }
            let home = index(slot.hash) & mask;
            let at = (0..window)
                .map(|offset| home.wrapping_add(offset) & mask)
                .find(|&at| slots.get(at).is_some_and(Option::is_none))?;
            *slots.get_mut(at)? = Some(slot);
            live = live.saturating_add(1);
        }
        Some((slots, live))
    }

    fn grow(&mut self) -> bool {
        use super::super::recall::FAR_CAP;

        let mut next = if self.slots.is_empty() {
            MODEL_FAR_START
        } else {
            self.slots.len().saturating_mul(2)
        };
        while next <= FAR_CAP {
            if let Some((slots, live)) = self.rehash(next) {
                let dropped = live < self.live_len;
                self.slots = slots;
                self.live_len = live;
                self.noted.clear();
                self.pending.clear();
                self.grows = self.grows.saturating_add(1);
                return dropped;
            }
            next = next.saturating_mul(2);
        }
        false
    }

    fn wipe(&mut self) {
        self.slots.fill(None);
        self.words_len = 0;
        self.noted.clear();
        self.live_len = 0;
        self.mark = None;
        self.kept_words = 0;
        self.kept.clear();
        self.pending.clear();
        self.wipes = self.wipes.saturating_add(1);
    }

    fn predict_update(&mut self, slot_idx: usize, value: u32, pending: bool) -> bool {
        let Some(Some(entry)) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        if pending && !entry.pending {
            return false;
        }
        let displaced = entry.value != 0 && value != 0 && entry.value != value;
        entry.value = value;
        let key_idx = entry.key_idx;
        let end = entry.off.saturating_add(entry.len);
        if pending {
            self.pending.insert(key_idx, value);
        } else {
            if entry.pending {
                entry.pending = false;
                self.pending.remove(&key_idx);
                self.promotions = self.promotions.saturating_add(1);
            }
            self.kept.insert(key_idx, value);
            self.kept_words = self.kept_words.max(end);
        }
        displaced
    }

    fn predict_insert(
        &mut self,
        target: usize,
        (at, hash, key_len): (usize, u32, usize),
        value: u32,
        pending: bool,
    ) -> bool {
        if u32::try_from(self.words_len).is_err() || u32::try_from(target).is_err() {
            return false;
        }
        let Some(slot) = self.slots.get_mut(target) else {
            return false;
        };
        let victim = *slot;
        let fresh = victim.is_none();
        if pending && victim.is_some_and(|v| !v.pending) {
            return false;
        }
        if let Some(evicted) = victim {
            if evicted.pending {
                self.pending.remove(&evicted.key_idx);
                self.pending_evictions = self.pending_evictions.saturating_add(1);
            } else {
                self.kept.remove(&evicted.key_idx);
                self.committed_evictions = self.committed_evictions.saturating_add(1);
            }
        }
        if pending && self.mark.is_none() {
            self.mark = Some(self.words_len);
        }
        let off = self.words_len;
        self.words_len = self.words_len.saturating_add(key_len);
        *slot = Some(ModelSlot {
            key_idx: at,
            hash,
            off,
            len: key_len,
            value,
            pending,
        });
        if fresh {
            self.live_len = self.live_len.saturating_add(1);
        }
        if pending {
            self.noted.push(target);
            self.pending.insert(at, value);
        } else {
            self.kept_words = self.kept_words.max(self.words_len);
            self.kept.insert(at, value);
        }
        !fresh
    }

    fn probe_window(
        &self,
        at: usize,
        hash: u32,
    ) -> (usize, Option<usize>, Option<usize>, Option<usize>) {
        use super::super::recall::FAR_PROBE;
        use super::super::table::index;

        let cap = self.slots.len();
        let mask = cap.wrapping_sub(1);
        let home = index(hash) & mask;
        let window = cap.min(FAR_PROBE);
        let target_key = self.keys.get(at).map(|(key, _)| key.as_slice());
        let mut free = None;
        let mut spare = None;
        for offset in 0..window {
            let slot_idx = home.wrapping_add(offset) & mask;
            match self.slots.get(slot_idx).copied().flatten() {
                None => {
                    free = free.or(Some(slot_idx));
                }
                Some(entry) => {
                    if entry.pending {
                        spare = spare.or(Some(slot_idx));
                    }
                    if entry.hash == hash
                        && self.keys.get(entry.key_idx).map(|(k, _)| k.as_slice()) == target_key
                    {
                        return (home, free, spare, Some(slot_idx));
                    }
                }
            }
        }
        (home, free, spare, None)
    }

    fn predict_store(&mut self, at: usize, value: u32, pending: bool, forbid_evict: bool) -> bool {
        use super::super::recall::FAR_CAP;

        if value == 0 {
            return false;
        }
        let Some((key_len, hash)) = self.keys.get(at).map(|(key, hash)| (key.len(), *hash)) else {
            return false;
        };
        let valid_len = u32::try_from(key_len)
            .is_ok_and(|len| len != 0 && len & MODEL_FAR_PENDING == 0 && key_len <= self.words_cap);
        if !valid_len {
            return false;
        }
        if !pending {
            self.mark = None;
        }
        let mut evicted = false;
        if self.words_len.saturating_add(key_len) > self.words_cap {
            if pending {
                self.pending_overflows = self.pending_overflows.saturating_add(1);
                return false;
            }
            evicted |= self.live_len != 0;
            self.wipe();
        }
        if self.slots.is_empty()
            || (self.slots.len() < FAR_CAP
                && self.live_len.saturating_mul(4) >= self.slots.len().saturating_mul(3))
        {
            evicted |= self.grow();
        }
        if self.slots.is_empty() {
            return evicted;
        }
        let (home, free, spare, matched) = self.probe_window(at, hash);
        if let Some(slot_idx) = matched {
            let displaced = self.predict_update(slot_idx, value, pending);
            return evicted || displaced;
        }
        let target = match (free, spare, pending) {
            (Some(slot_idx), _, _) | (None, Some(slot_idx), true) => slot_idx,
            (None, None, true) => {
                self.pending_skips = self.pending_skips.saturating_add(1);
                return evicted;
            }
            (None, _, false) => home,
        };
        if forbid_evict {
            assert!(
                self.slots.get(target).is_some_and(Option::is_none),
                "unexpected slot eviction while forbid_evict=true at target={target}"
            );
        }
        let displaced = self.predict_insert(target, (at, hash, key_len), value, pending);
        evicted || displaced
    }

    fn apply_store(
        &mut self,
        sf: &mut super::super::recall::SoftFar,
        at: usize,
        value: u32,
        pending: bool,
        forbid_evict: bool,
    ) {
        let Some((key, hash)) = self.keys.get(at).cloned() else {
            return;
        };
        let pre_kept = self.kept.clone();
        let expected_evicted = self.predict_store(at, value, pending, forbid_evict);
        let got_evicted = store_into(sf, &key, hash, Val(value), pending);
        assert_eq!(
            got_evicted, expected_evicted,
            "evicted mismatch at={at} pending={pending}"
        );
        if pending {
            self.check_kept_preserved(sf, &pre_kept);
        }
        self.check_exact(sf);
    }

    fn apply_rollback(&mut self, recall: &mut super::super::recall::Recall, deep: bool) {
        let pre_kept = self.kept.clone();
        let pre_evictions = recall.evictions;
        let had_legacy_noted = !deep && !self.noted.is_empty();
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.slots.get_mut(slot)
                && entry.is_some_and(|e| e.pending)
            {
                if let Some(evicted) = entry.take() {
                    self.pending.remove(&evicted.key_idx);
                }
                self.live_len = self.live_len.saturating_sub(1);
            }
        }
        assert_eq!(self.pending.len(), 0);
        if let Some(mark) = self.mark.take()
            && self.kept_words <= mark
            && mark <= self.words_len
        {
            self.words_len = mark;
        }
        recall.forget_noted();
        assert_eq!(
            recall.evictions,
            pre_evictions.wrapping_add(u64::from(had_legacy_noted))
        );
        let sf = target_far(recall, deep);
        assert_eq!(sf.held_pending(), 0);
        assert_eq!(sf.noted.len(), 0);
        self.check_kept_preserved(sf, &pre_kept);
        self.check_exact(sf);
    }

    fn apply_clear(&mut self, recall: &mut super::super::recall::Recall, deep: bool) {
        let pre_evictions = recall.evictions;
        if deep {
            self.slots.clear();
        } else {
            self.slots.fill(None);
        }
        self.words_len = 0;
        self.noted.clear();
        self.live_len = 0;
        self.mark = None;
        self.kept_words = 0;
        self.kept.clear();
        self.pending.clear();
        recall.clear();
        assert_eq!(recall.evictions, pre_evictions.wrapping_add(1));
        assert_eq!(recall.held(), 0);
        let sf = target_far(recall, deep);
        assert!(sf.words.capacity() <= sf.words_kept());
        assert!(sf.buf.capacity() <= sf.buf_kept());
        if deep {
            assert_eq!(sf.slots.capacity(), 0);
            assert_eq!(sf.words.capacity(), 0);
            assert_eq!(sf.buf.capacity(), 0);
        }
        self.check_exact(sf);
    }
}

fn verify_lossless_growth_and_rehash_retry(deep: bool) {
    use super::super::recall::{FAR_CAP, Recall};

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let unique_keys: Vec<(Vec<u32>, u32)> =
        (1_u32..=2_400).map(|id| (far_key(id, 4, 0), id)).collect();
    let mut model = FarModel::new(unique_keys, words_cap);
    for idx in 0_usize..2_400 {
        let val = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        if idx % 17 == 3 {
            model.apply_store(target_far_mut(&mut recall, deep), idx, val, true, true);
            if idx % 34 == 3 {
                model.apply_store(
                    target_far_mut(&mut recall, deep),
                    idx,
                    val.saturating_add(100_000),
                    false,
                    true,
                );
            }
        } else {
            model.apply_store(target_far_mut(&mut recall, deep), idx, val, false, true);
        }
        if idx % 97 == 96 {
            model.apply_rollback(&mut recall, deep);
        }
    }
    model.apply_rollback(&mut recall, deep);
    assert_eq!(target_far(&recall, deep).slots.len(), FAR_CAP);
    assert!(model.grows >= 4);
    assert!(model.promotions > 0);
    model.apply_clear(&mut recall, deep);

    let mut retry_recall = Recall::new();
    let mut retry_keys = Vec::new();
    for id in 0_u32..8 {
        let hash = if id < 4 { 255_u32 } else { 767_u32 };
        retry_keys.push((far_key(id.saturating_add(1), 5, 0), hash));
    }
    retry_keys.push((far_key(9, 5, 0), 256_u32));
    for id in 0_u32..184 {
        let hash = 30_u32.wrapping_add(id);
        retry_keys.push((far_key(id.saturating_add(10), 5, 0), hash));
    }
    let retry_total = retry_keys.len();
    let mut retry_model = FarModel::new(retry_keys, words_cap);
    for idx in 0_usize..retry_total {
        let val = u32::try_from(idx.saturating_add(500)).unwrap_or(500);
        retry_model.apply_store(
            target_far_mut(&mut retry_recall, deep),
            idx,
            val,
            false,
            true,
        );
    }
    assert_eq!(target_far(&retry_recall, deep).slots.len(), 1_024);
    retry_model.apply_clear(&mut retry_recall, deep);
}

fn verify_interleaved_collision_and_overflow_model(deep: bool) {
    use super::super::recall::Recall;

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let lens: &[usize] = if deep {
        &[2, 3, 34, 484, 1_026, 4_096, 16_386, 16_386]
    } else {
        &[3, 34, 256, 483, 512, 512, 512, 512]
    };
    let count = if deep { 640_u32 } else { 1_200_u32 };
    let mut keys = Vec::new();
    for id in 1_u32..=count {
        let pick = usize::try_from(id).unwrap_or(0).wrapping_mul(7) & 7;
        let len = lens.get(pick).copied().unwrap_or(2);
        let len = if id % 7 == 0 { 3 } else { len };
        let hash = if id % 3 == 0 {
            0x51
        } else {
            id.wrapping_mul(0x2545_f491)
        };
        keys.push((far_key(id, len, 0), hash));
        if id % 4 == 0 {
            keys.push((far_key(id, len, 1), hash));
        }
    }
    let max_len = if deep { 16_386_usize } else { 512_usize };
    let max_at = keys
        .iter()
        .position(|(k, _)| k.len() == max_len)
        .unwrap_or(0);
    let total = keys.len();
    let mut model = FarModel::new(keys, words_cap);
    let mut state = if deep {
        0x9e37_79b9_7f4a_7c15_u64
    } else {
        0x517c_c1b7_2722_0a95_u64
    };
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state >> 32).unwrap_or(0)
    };
    let steps = if deep { 1_200_u32 } else { 2_400_u32 };
    for round in 0_u32..4 {
        for step in 0_u32..steps {
            let rem = words_cap.saturating_sub(target_far(&recall, deep).words.len());
            if rem < max_len {
                let ov_val = 700_000_u32.wrapping_add(step).wrapping_add(round);
                model.apply_store(
                    target_far_mut(&mut recall, deep),
                    max_at,
                    ov_val,
                    true,
                    true,
                );
            }
            let roll = next();
            let at = if roll.trailing_zeros() >= 3 && !model.pending.is_empty() {
                let pick = usize::try_from(roll >> 3)
                    .unwrap_or(0)
                    .checked_rem(model.pending.len())
                    .unwrap_or(0);
                model.pending.keys().nth(pick).copied().unwrap_or(0)
            } else {
                usize::try_from(next())
                    .unwrap_or(0)
                    .checked_rem(total)
                    .unwrap_or(0)
            };
            let pending = (roll & 3) == 1;
            let value = round
                .wrapping_mul(10_000)
                .wrapping_add(step)
                .wrapping_add(1);
            model.apply_store(target_far_mut(&mut recall, deep), at, value, pending, false);
            if step % 90 == 89 {
                model.apply_rollback(&mut recall, deep);
            }
        }
        model.apply_rollback(&mut recall, deep);
        if round % 2 == 1 {
            model.apply_clear(&mut recall, deep);
        }
    }
    assert!(model.grows > 0, "deep={deep}");
    assert!(model.promotions > 0, "deep={deep}");
    assert!(model.wipes > 0, "deep={deep}");
    assert!(model.pending_overflows > 0, "deep={deep}");
    assert!(model.committed_evictions > 0, "deep={deep}");
    assert!(model.pending_evictions > 0, "deep={deep}");
    assert!(model.pending_skips > 0, "deep={deep}");
}

fn verify_full_window_victim_prediction(deep: bool) {
    use super::super::recall::Recall;

    let mut recall = Recall::new();
    let words_cap = target_far(&recall, deep).words_cap();
    let keys: Vec<(Vec<u32>, u32)> = (1_u32..=10).map(|id| (far_key(id, 483, 0), 0x51)).collect();
    let mut model = FarModel::new(keys, words_cap);

    for idx in 0_usize..8 {
        let val = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        model.apply_store(target_far_mut(&mut recall, deep), idx, val, false, true);
    }
    model.apply_store(target_far_mut(&mut recall, deep), 8, 9, false, false);
    assert_eq!(model.committed_evictions, 1);
    assert!(!model.kept.contains_key(&0));
    assert_eq!(model.kept.get(&1), Some(&2));
    assert_eq!(model.kept.get(&8), Some(&9));

    model.apply_store(target_far_mut(&mut recall, deep), 9, 10, true, false);
    assert_eq!(model.pending_skips, 1);
    assert!(!model.pending.contains_key(&9));
    model.apply_clear(&mut recall, deep);

    for (idx, pending) in [
        (0_usize, false),
        (1, false),
        (2, false),
        (3, true),
        (4, false),
        (5, false),
        (6, true),
        (7, false),
    ] {
        let val = u32::try_from(idx.saturating_add(20)).unwrap_or(20);
        model.apply_store(target_far_mut(&mut recall, deep), idx, val, pending, true);
    }
    model.apply_store(target_far_mut(&mut recall, deep), 8, 90, true, false);
    assert_eq!(model.pending_evictions, 1);
    assert!(!model.pending.contains_key(&3));
    assert_eq!(model.pending.get(&6), Some(&26));
    assert_eq!(model.pending.get(&8), Some(&90));

    model.apply_store(target_far_mut(&mut recall, deep), 9, 100, false, false);
    assert_eq!(model.committed_evictions, 2);
    assert!(!model.kept.contains_key(&0));
    assert_eq!(model.kept.get(&1), Some(&21));
    assert_eq!(model.kept.get(&9), Some(&100));
    model.apply_rollback(&mut recall, deep);
    model.apply_clear(&mut recall, deep);
}

fn verify_cross_table_isolation() {
    use super::super::recall::Recall;

    let mut recall = Recall::new();
    for id in 1_u32..=64 {
        let key = far_key(id, 483, 0);
        store_into(
            &mut recall.soft_far,
            &key,
            id.wrapping_mul(0x9e37),
            Val(id.saturating_add(100)),
            false,
        );
    }
    let far_snap = (
        recall.soft_far.slots.clone(),
        recall.soft_far.words.clone(),
        recall.soft_far.len,
        recall.soft_far.buf.clone(),
        recall.soft_far.noted.clone(),
    );
    for id in 1_u32..=120 {
        let key = far_key(id, 16_386, 0);
        let hash = if id % 2 == 0 { 0x51 } else { id };
        store_into(
            &mut recall.soft_deep,
            &key,
            hash,
            Val(id.saturating_add(1_000)),
            id % 5 == 0,
        );
    }
    let gen_before_deep_rollback = recall.evictions;
    recall.forget_noted();
    assert_eq!(recall.evictions, gen_before_deep_rollback);
    assert_eq!(
        (
            recall.soft_far.slots.as_slice(),
            recall.soft_far.words.as_slice(),
            recall.soft_far.len,
            recall.soft_far.buf.as_slice(),
            recall.soft_far.noted.as_slice(),
        ),
        (
            far_snap.0.as_slice(),
            far_snap.1.as_slice(),
            far_snap.2,
            far_snap.3.as_slice(),
            far_snap.4.as_slice(),
        )
    );

    let deep_snap = (
        recall.soft_deep.slots.clone(),
        recall.soft_deep.words.clone(),
        recall.soft_deep.len,
        recall.soft_deep.buf.clone(),
        recall.soft_deep.noted.clone(),
    );
    assert!(deep_snap.2 > 0);
    for id in 100_u32..=750 {
        let key = far_key(id, 512, 0);
        let hash = if id % 2 == 0 { 0x51 } else { id };
        store_into(
            &mut recall.soft_far,
            &key,
            hash,
            Val(id.saturating_add(5_000)),
            id % 5 == 0,
        );
    }
    let gen_before_far_rollback = recall.evictions;
    recall.forget_noted();
    assert_eq!(recall.evictions, gen_before_far_rollback.wrapping_add(1));
    assert_eq!(
        (
            recall.soft_deep.slots.as_slice(),
            recall.soft_deep.words.as_slice(),
            recall.soft_deep.len,
            recall.soft_deep.buf.as_slice(),
            recall.soft_deep.noted.as_slice(),
        ),
        (
            deep_snap.0.as_slice(),
            deep_snap.1.as_slice(),
            deep_snap.2,
            deep_snap.3.as_slice(),
            deep_snap.4.as_slice(),
        )
    );
    recall.clear();
    assert_eq!(recall.held(), 0);
    assert_eq!(recall.soft_deep.slots.capacity(), 0);
    assert_eq!(recall.soft_deep.words.capacity(), 0);
    assert_eq!(recall.soft_deep.buf.capacity(), 0);
}

#[test]
fn soft_far_matches_an_exact_model_across_pending_rollback_growth_and_clear() {
    for deep in [false, true] {
        verify_full_window_victim_prediction(deep);
        verify_lossless_growth_and_rehash_retry(deep);
        verify_interleaved_collision_and_overflow_model(deep);
    }
    verify_cross_table_isolation();
}

fn wrapped_dag(
    range: u32,
    wrappers: u32,
    is_proj: bool,
) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, pair, prop) = setup_base(LIMITS)?;
    let far = range.saturating_sub(1);
    let mut root = if is_proj {
        build_proj_dag(&mut tables, comb, pair, far, 23)?
    } else {
        build_let_dag(&mut tables, comb, prop, far, 23)?
    };
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    for _ in 0..wrappers {
        let _ = push_node(&mut tables, ExportNode::App(prop, root))?;
        root = if is_proj {
            push_node(&mut tables, ExportNode::Proj(pair, 0, root))?
        } else {
            push_node(&mut tables, ExportNode::Let(prop, root, body))?
        };
    }
    let _ = push_node(&mut tables, ExportNode::App(root, root))?;
    let term = term_of(&tables, root)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

fn wrapped_scope(core: &mut Core<'_>, ty: TermId, range: u32) -> Made<Scope> {
    core.eval(ty, &Scope::empty())
        .and_then(|val| bind_locals(core, range, val))
        .map_err(|e| format!("{e:?}"))
}

fn chain_locals(core: &mut Core<'_>, ty: TermId, range: u32) -> Res<Scope> {
    let ty = core.eval(ty, &Scope::empty())?;
    let mut scope = Scope::empty();
    for i in 0..range {
        let local = core.heap.local(i, ty)?;
        scope = core.heap.deepen(&scope, local)?;
    }
    Ok(scope)
}

fn check_wrapped_cliffs(range: u32, wrappers: u32, is_proj: bool) -> Made<()> {
    let (tables, library, term, ty) = wrapped_dag(range, wrappers, is_proj)?;
    let deep = range > 512;
    let projections = if is_proj {
        wrappers.saturating_add(23)
    } else {
        0
    };
    let exact = Limits {
        max_steps: u64::from(wrappers)
            .saturating_add(70)
            .saturating_add(u64::from(is_proj)),
        max_nodes: range.saturating_add(26).saturating_add(projections),
        max_depth: 46,
    };
    let uncached = Limits {
        max_steps: u64::from(wrappers).saturating_add(25_165_822),
        ..exact
    };
    let run = |switches, limits| {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = if range > 16_384 {
            chain_locals(&mut core, ty, range).map_err(|e| format!("{e:?}"))?
        } else {
            wrapped_scope(&mut core, ty, range)?
        };
        let base = core.heap.vars_len();
        let result = core.eval(term, &scope);
        assert_eq!(
            (core.depth, core.args.len(), core.heap.vars_len()),
            (0, 0, base)
        );
        assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        if range > 16_384 {
            assert_eq!(core.caches.recall.soft_deep.slots.capacity(), 0);
            assert_eq!(core.caches.recall.soft_far.slots.capacity(), 0);
        }
        assert_eq!(target_far(&core.caches.recall, deep).buf.len(), 0);
        assert_eq!(target_far(&core.caches.recall, !deep).held(), 0);
        Ok::<_, String>((core, result))
    };
    let (all, value) = run(Switches::ALL, uncached)?;
    let (none, reference) = run(Switches::NONE, uncached)?;
    let value = value.map_err(|e| format!("{e:?}"))?;
    assert_eq!(reference, Ok(value));
    assert!(val_tree_eq(&all, value, &none, value));
    assert_eq!(all.heap.size(), none.heap.size());
    assert_eq!(all.steps, exact.max_steps);
    assert_eq!(none.steps, uncached.max_steps);
    assert!(all.steps.saturating_mul(10_000) < none.steps);
    let key_len = usize::try_from(range.saturating_sub(29)).map_err(|_| "range")?;
    let sf = target_far(&all.caches.recall, deep);
    assert!(sf.buf.capacity() <= key_len.saturating_add(1).saturating_mul(2));
    assert_eq!(target_far(&none.caches.recall, deep).held(), 0);
    assert_eq!(run(Switches::ALL, exact)?.1, Ok(value));
    assert_eq!(run(Switches::NONE, exact)?.1, Err(Code::STEPS));
    for (switches, exact) in [(Switches::ALL, exact), (Switches::NONE, uncached)] {
        for (limits, error) in [
            (
                Limits {
                    max_steps: exact.max_steps.saturating_sub(1),
                    ..exact
                },
                Fail::Steps,
            ),
            (
                Limits {
                    max_nodes: exact.max_nodes.saturating_sub(1),
                    ..exact
                },
                Fail::Nodes,
            ),
            (
                Limits {
                    max_depth: exact.max_depth.saturating_sub(1),
                    ..exact
                },
                Fail::Depth,
            ),
        ] {
            assert_eq!(run(switches, limits)?.1, Err(Code::from(error)));
        }
    }
    Ok(())
}

fn repeated_chain(core: &mut Core<'_>, depth: u32, change: u32) -> Res<Scope> {
    let mut scope = Scope::empty();
    let val = core.sort(core.levels.zero())?;
    let other = core.heap.local(0, val)?;
    for i in (0..depth).rev() {
        scope = core
            .heap
            .deepen(&scope, if i == change { other } else { val })?;
    }
    Ok(scope)
}

fn shared_chain_projection(
    tables: &mut Tables,
    name: NameId,
    prop: ExportId,
    select: u32,
) -> Made<ExportId> {
    let far = push_node(tables, ExportNode::BVar(16_384))?;
    let body = push_node(tables, ExportNode::BVar(select))?;
    let mut seed = push_node(tables, ExportNode::Let(prop, far, body))?;
    let identity = push_node(tables, ExportNode::BVar(0))?;
    for _ in 0..3 {
        seed = push_node(tables, ExportNode::Let(prop, seed, identity))?;
    }
    let projected = push_node(tables, ExportNode::Proj(name, 0, seed))?;
    let _ = push_node(tables, ExportNode::App(projected, projected))?;
    Ok(projected)
}

#[test]
fn opened_chain_overrides_match_uncached_values_errors_and_costs() -> Made<()> {
    use super::super::value::Shape;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let mut terms = Vec::new();
    for locals in 1..=31 {
        let projected = shared_chain_projection(&mut tables, name, prop, locals)?;
        terms.push((locals, term_of(&tables, projected)?));
    }
    let limits = Limits {
        max_depth: 1,
        ..LIMITS
    };
    let run = |switches| -> Res<_> {
        let mut core = make_core(&tables, &library, limits, switches);
        let val = core.sort(core.levels.zero())?;
        let other = core.heap.local(0, val)?;
        let mut full = Scope::empty();
        let mut missing = Scope::empty();
        for i in 0..16_385 {
            full = core
                .heap
                .deepen(&full, if i == 32 { Val::NONE } else { val })?;
        }
        for i in 0..16_385 {
            missing = core
                .heap
                .deepen(&missing, if i <= 31 { Val::NONE } else { val })?;
        }
        let base = core.heap.vars_len();
        let mut trace = Vec::new();
        for &(locals, term) in &terms {
            let good = core.heap.close(Shape::Thunk, term, &full)?;
            let bad = core.heap.close(Shape::Thunk, term, &missing)?;
            let opened = core.heap.opened(good)?;
            assert_eq!(
                core.heap.bind(&opened, Val(u32::MAX)).err(),
                Some(Fail::Invalid.into())
            );
            core.caches.recall.clear();
            if switches == Switches::ALL {
                assert!(super::shared::eligible(&core, term));
                core.caches.recall.soft_chain.entries.reserve_exact(64);
            }
            for (closure, shadow) in [(good, val), (bad, val), (good, Val::NONE), (good, other)] {
                let mut scope = core.heap.opened(closure)?;
                core.heap.extend(&mut scope, shadow)?;
                for _ in 1..locals {
                    core.heap.extend(&mut scope, val)?;
                }
                assert!(core.heap.capture_chain(&scope, 16_385).is_some());
                core.enter()?;
                assert_eq!(core.eval(term, &scope), Err(Code::DEPTH));
                assert_eq!(core.depth, 1);
                core.leave();
                let before = core.steps;
                let result = core.eval(term, &scope).map(|id| core.heap.cell(id));
                let expected = if closure == bad || shadow == Val::NONE {
                    Err(Fail::Loose.into())
                } else {
                    Ok(Cell::Proj {
                        name,
                        idx: 0,
                        value: shadow,
                    })
                };
                assert_eq!(result, expected);
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.heap.vars_len()),
                    (0, 0, base.saturating_add(super::index(locals)))
                );
                core.heap.truncate_vars(base);
                assert_eq!(core.steps, before.saturating_add(5));
                trace.push((result, core.steps, core.heap.size(), core.depth));
            }
        }
        Ok(trace)
    };
    let none = run(Switches::NONE).map_err(|e| format!("{e:?}"))?;
    let all = run(Switches::ALL).map_err(|e| format!("{e:?}"))?;
    assert_eq!(all, none);
    Ok(())
}

#[test]
fn opened_lambda_shared_projection_has_bounded_work_at_equal_steps() -> Made<()> {
    extern crate std;
    use super::super::value::Shape;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let projected = shared_chain_projection(&mut tables, name, prop, 0)?;
    let lambda = push_node(&mut tables, ExportNode::Lam(prop, projected))?;
    let term = term_of(&tables, lambda)?;
    let projection = term_of(&tables, projected)?;
    let run = |switches| -> Res<_> {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = repeated_chain(&mut core, 16_384, 16_383)?;
        let arg = core.heap.peek(&scope, 0);
        let expected = Cell::Proj {
            name,
            idx: 0,
            value: core.heap.peek(&scope, 16_383),
        };
        let closure = core.heap.close(Shape::Lam, term, &scope)?;
        assert_eq!(
            super::shared::eligible(&core, projection),
            switches == Switches::ALL
        );
        let nodes = core.heap.size();
        let mut best = core::time::Duration::MAX;
        for _ in 0..3 {
            let before = core.steps;
            let start = std::time::Instant::now();
            for _ in 0..200 {
                let result = core.body_with(closure, arg)?;
                assert_eq!(core.heap.cell(result), expected);
            }
            best = best.min(start.elapsed());
            assert_eq!(core.steps.saturating_sub(before), 1_000);
            assert_eq!(core.heap.size(), nodes.saturating_add(1));
            assert_eq!((core.depth, core.heap.vars_len()), (0, 16_384));
            assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        }
        let opened = core.heap.opened(closure)?;
        let frame = core.heap.bind(&opened, Val::NONE)?;
        if switches == Switches::ALL {
            core.caches.recall.soft_chain.entries.reserve_exact(64);
        }
        let value = core.eval(projection, &frame)?;
        assert_eq!(core.heap.cell(value), expected);
        let before = core.steps;
        assert_eq!(core.eval(projection, &frame), Ok(value));
        let cost = if switches == Switches::ALL { 1 } else { 5 };
        assert_eq!(core.steps.saturating_sub(before), cost);
        core.heap.truncate_vars(16_384);
        assert_eq!(core.eval(projection, &frame), Err(Fail::Invalid.into()));
        Ok(best)
    };
    let none = run(Switches::NONE).map_err(|e| format!("{e:?}"))?;
    let all = run(Switches::ALL).map_err(|e| format!("{e:?}"))?;
    assert!(all <= none.saturating_mul(16), "ALL {all:?}, NONE {none:?}");
    Ok(())
}

#[test]
fn chain_hits_match_visible_capture_vectors_across_frames_and_epochs() -> Made<()> {
    use super::super::value::Shape;
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let range = 16_385_u32;
    let dag = build_wide_let_dag(
        &mut tables,
        &WideSpec {
            comb,
            ty: prop,
            free_count: 32,
            far_var: Some(range.saturating_sub(1)),
            depth: 1,
            use_proj: None,
            share_inner_app: false,
        },
    )?;
    let _ = push_node(&mut tables, ExportNode::App(dag, dag))?;
    let term = term_of(&tables, dag)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let mut run = || -> Res<()> {
        let depth = range.saturating_add(1);
        let original = repeated_chain(&mut core, depth, depth)?;
        let closure = core.heap.close(Shape::Thunk, term, &original)?;
        let opened = core.heap.opened(closure)?;
        assert!(core.heap.capture_chain(&opened, depth).is_none());
        let mut scopes = vec![opened];
        for change in [0, 30, 31, range.saturating_sub(1), range] {
            let scope = repeated_chain(&mut core, depth, change)?;
            assert_eq!(
                core.heap.capture_chain(&original, range) == core.heap.capture_chain(&scope, range),
                change < 31
            );
            scopes.push(scope);
        }
        let val = core.heap.peek(&original, 0);
        let other = core.heap.local(1, val)?;
        for locals in [1, 30, 31, 32, 33] {
            for change in [30, 31, 33] {
                let mut frame = opened;
                for i in (0..locals).rev() {
                    core.heap
                        .extend(&mut frame, if i == change { other } else { val })?;
                }
                assert_eq!(
                    core.heap.capture_chain(&frame, range).is_some(),
                    locals <= 31
                );
                scopes.push(frame);
            }
        }
        for scope in scopes {
            let same =
                (0..range).all(|i| core.heap.peek(&original, i) == core.heap.peek(&scope, i));
            for (a, b) in [(original, scope), (scope, original)] {
                core.caches.recall.clear();
                core.caches.recall.soft_chain.entries.reserve_exact(64);
                let first = core.eval(term, &a)?;
                let before = core.steps;
                let second = core.eval(term, &b)?;
                let linked = [a, b]
                    .iter()
                    .all(|s| core.heap.capture_chain(s, range).is_some());
                assert_eq!(core.steps == before.saturating_add(1), same && linked);
                assert_eq!(first == second, same);
            }
        }
        core.reset();
        assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        assert!(core.heap.capture_chain(&original, range).is_none());
        assert_eq!(core.eval(term, &original), Err(Fail::Invalid.into()));
        Ok(())
    };
    run().map_err(|e| format!("{e:?}"))
}

#[test]
fn chain_pressure_preserves_literal_arenas_and_bypasses_pending_entries() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let last = push_node(&mut tables, ExportNode::BVar(16_384))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut terms = Vec::new();
    for i in 0..80 {
        let mut term = push_node(&mut tables, ExportNode::Proj(name, i, last))?;
        for _ in 0..4 {
            term = push_node(&mut tables, ExportNode::Let(prop, term, body))?;
        }
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
        terms.push(term_of(&tables, term)?);
    }
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let scope = repeated_chain(&mut core, 16_385, 0).map_err(|e| format!("{e:?}"))?;
    let val = core.heap.peek(&scope, 16_384);
    for deep in [true, false] {
        let sf = target_far_mut(&mut core.caches.recall, deep);
        fill_primary_to(sf, sf.words_cap(), val)?;
    }
    fill_active_tables(&mut core)?;
    let snapshot = |core: &Core<'_>| {
        let recall = &core.caches.recall;
        (
            recall.evictions,
            [false, true].map(|deep| {
                let sf = target_far(recall, deep);
                (
                    sf.len,
                    sf.slots.clone(),
                    sf.words.clone(),
                    sf.buf.clone(),
                    sf.noted.clone(),
                    [
                        sf.slots.capacity(),
                        sf.words.capacity(),
                        sf.buf.capacity(),
                        sf.noted.capacity(),
                    ],
                )
            }),
        )
    };
    let baseline = snapshot(&core);
    let Some((&first, rest)) = terms.split_first() else {
        return Err(String::from("terms"));
    };
    core.caches.recall.soft_chain.entries.reserve_exact(64);
    let expected = core.eval(first, &scope).map_err(|e| format!("{e:?}"))?;
    for pending in [true, false] {
        if pending {
            core.caches.begin_pending();
            let before = core.steps;
            assert_eq!(core.eval(first, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(5));
        }
        for &term in rest {
            let got = core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            assert!(matches!(core.heap.cell(got), Cell::Proj { value, .. } if value == val));
        }
        let table = &core.caches.recall.soft_chain;
        assert_eq!(table.entries.len(), if pending { 1 } else { 64 });
        assert_eq!(table.tables_size(), 8_960);
        assert!(table.entries.iter().all(|e| e.tagged & (1 << 31) != 0));
        if pending {
            core.caches.end_pending();
            assert_eq!(core.caches.recall.soft_chain.entries.len(), 1);
            let before = core.steps;
            assert_eq!(core.eval(first, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(1));
        }
        assert_eq!(snapshot(&core), baseline);
    }
    core.caches.recall.clear();
    assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
    Ok(())
}

#[test]
fn metered_chain_dags_preserve_rollback_steps_and_heap_at_each_depth() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let far = push_node(&mut tables, ExportNode::BVar(16_384))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut seed = far;
    for _ in 0..4 {
        seed = push_node(&mut tables, ExportNode::Let(prop, seed, body))?;
    }
    let mut project = |mut value, count| -> Made<_> {
        for _ in 0..count {
            value = push_node(&mut tables, ExportNode::Proj(name, 0, value))?;
        }
        Ok(value)
    };
    let shared = project(seed, 10)?;
    let deeper = project(shared, 5)?;
    let last = project(far, 20)?;
    let head = push_node(&mut tables, ExportNode::App(last, deeper))?;
    let app = push_node(&mut tables, ExportNode::App(head, shared))?;
    let root = push_node(&mut tables, ExportNode::Proj(name, 0, app))?;
    let _ = push_node(&mut tables, ExportNode::App(root, root))?;
    let term = term_of(&tables, root)?;
    for max_depth in 16..=20 {
        let limits = Limits {
            max_depth,
            ..LIMITS
        };
        for pending in [true, false] {
            for switches in [Switches::NONE, Switches::ALL] {
                let mut core = make_core(&tables, &library, limits, switches);
                let scope = repeated_chain(&mut core, 16_385, 0).map_err(|e| format!("{e:?}"))?;
                if pending {
                    core.caches.begin_pending();
                }
                let (steps, nodes) = (core.steps, core.heap.size());
                let result = core.attempt(100, |c| c.eval(term, &scope));
                let used = (
                    core.steps.saturating_sub(steps),
                    core.heap.size().saturating_sub(nodes),
                );
                assert_eq!(result, Ok(None));
                assert_eq!(used, (u64::from(max_depth).saturating_add(15), 10));
                if pending {
                    core.caches.end_pending();
                }
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.args.len()),
                    (0, 0, 0)
                );
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
            }
        }
    }
    Ok(())
}

#[test]
fn chain_dags_match_uncached_let_16385_0_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(16_385, 0, false)
}

#[test]
fn chain_dags_match_uncached_proj_20000_80_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(20_000, 80, true)
}

#[test]
fn nested_shared_far_keys_let_512_135_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 135, false)
}

#[test]
fn nested_shared_far_keys_let_512_136_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 136, false)
}

#[test]
fn nested_shared_far_keys_let_512_137_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 137, false)
}

#[test]
fn nested_shared_far_keys_let_512_138_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 138, false)
}

#[test]
fn nested_shared_far_keys_let_512_139_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 139, false)
}

#[test]
fn nested_shared_far_keys_let_512_140_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 140, false)
}

#[test]
fn nested_shared_far_keys_let_512_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 200, false)
}

#[test]
fn nested_shared_far_keys_let_1024_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(1024, 200, false)
}

#[test]
fn nested_shared_far_keys_proj_512_135_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 135, true)
}

#[test]
fn nested_shared_far_keys_proj_512_136_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 136, true)
}

#[test]
fn nested_shared_far_keys_proj_512_137_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 137, true)
}

#[test]
fn nested_shared_far_keys_proj_512_138_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 138, true)
}

#[test]
fn nested_shared_far_keys_proj_512_139_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 139, true)
}

#[test]
fn nested_shared_far_keys_proj_512_140_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 140, true)
}

#[test]
fn nested_shared_far_keys_proj_512_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(512, 200, true)
}

#[test]
fn nested_shared_far_keys_proj_1024_200_match_uncached_at_exact_limits() -> Made<()> {
    check_wrapped_cliffs(1024, 200, true)
}

fn alternating_dag(channels: u32, layers: u32) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut terms = (0..channels)
        .map(|i| push_node(&mut tables, ExportNode::BVar(511_u32.saturating_sub(i))))
        .collect::<Made<Vec<_>>>()?;
    for _ in 0..layers {
        let mut next = Vec::new();
        for (&left, &right) in terms.iter().zip(terms.iter().cycle().skip(1)) {
            let app = push_node(&mut tables, ExportNode::App(f, left))?;
            let value = push_node(&mut tables, ExportNode::App(app, right))?;
            next.push(push_node(&mut tables, ExportNode::Let(prop, value, body))?);
        }
        terms = next;
    }
    let mut root = *terms.first().ok_or("channels")?;
    for _ in 0..136 {
        let _ = push_node(&mut tables, ExportNode::App(f, root))?;
        root = push_node(&mut tables, ExportNode::Let(prop, root, body))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, root))?;
    let term = term_of(&tables, root)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

#[test]
fn alternating_spills_match_uncached_values_and_survive_pending_rollback() -> Made<()> {
    for (channels, max_steps, max_nodes) in [(2, 270, 582), (4, 389, 644)] {
        let (tables, library, term, ty) = alternating_dag(channels, 10)?;
        let mut none = make_core(&tables, &library, LIMITS, Switches::NONE);
        let scope = wrapped_scope(&mut none, ty, 512)?;
        let expected = none.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
        let mut all = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut all, ty, 512)?;
        for pending in [true, false] {
            if pending {
                all.caches.begin_pending();
                assert_eq!(all.attempt(165, |c| c.eval(term, &scope)), Ok(None));
                assert_eq!(all.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(
                    (all.depth, all.outer_eval_frames, all.heap.vars_len()),
                    (0, 0, 512)
                );
            }
            let before = all.steps;
            let got = all.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            let steps = all.steps.saturating_sub(before);
            assert!(steps > 136 && steps < 300 && steps < none.steps);
            assert!(val_tree_eq(&all, got, &none, expected));
            let sf = &all.caches.recall.soft_far;
            assert_eq!(sf.buf.len(), 0);
            assert!(sf.buf.capacity() <= 488);
            if pending {
                assert!(sf.held_pending() > 0);
                all.caches.end_pending();
                assert_eq!(all.caches.recall.soft_far.held(), 0);
            }
        }
        let (tables, library, term, ty) = alternating_dag(channels, 23)?;
        let mut core = make_core(
            &tables,
            &library,
            Limits {
                max_steps,
                max_nodes,
                max_depth: 46,
            },
            Switches::ALL,
        );
        let scope = wrapped_scope(&mut core, ty, 512)?;
        core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        assert!(core.caches.recall.soft_far.buf.capacity() <= 488);
    }
    Ok(())
}

#[test]
fn spill_fifo_matches_exact_captures_across_eviction_errors_and_reset() -> Made<()> {
    use super::shared::ACTIVE_FRAME;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let far = push_node(&mut tables, ExportNode::BVar(511))?;
    let mut terms = Vec::new();
    for i in 0..65 {
        let mut term = push_node(&mut tables, ExportNode::Proj(name, i, far))?;
        for _ in 0..4 {
            term = push_node(&mut tables, ExportNode::Let(prop, term, body))?;
        }
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
        terms.push(term_of(&tables, term)?);
    }
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = term_of(&tables, prop)?;
    let scope = wrapped_scope(&mut core, ty, 512)?;
    let live = 65_400;
    let header = ACTIVE_FRAME | live;
    core.caches.recall.soft_far.buf.push(header);
    let check = |core: &mut Core<'_>, i: usize, scope: &Scope, cost| -> Made<()> {
        let before = core.steps;
        let term = *terms.get(i).ok_or("channel")?;
        let got = core.eval(term, scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.steps.saturating_sub(before), cost);
        assert_eq!(
            core.heap.cell(got),
            Cell::Proj {
                name,
                idx: u32::try_from(i).map_err(|_| "index")?,
                value: core.heap.peek(scope, 511),
            }
        );
        let sf = &core.caches.recall.soft_far;
        assert_eq!(sf.buf.first(), Some(&header));
        assert!(sf.buf.capacity() <= 488);
        assert_eq!(sf.held(), 0);
        Ok(())
    };
    for i in 0..65 {
        check(&mut core, i, &scope, 5)?;
    }
    for i in 1..65 {
        check(&mut core, i, &scope, 1)?;
    }
    check(&mut core, 0, &scope, 5)?;
    let shifted = core
        .heap
        .bind(&scope, core.heap.peek(&scope, 0))
        .map_err(|e| format!("{e:?}"))?;
    for (s, cost) in [(&shifted, 5), (&scope, 1)] {
        check(&mut core, 0, s, cost)?;
    }
    let term = *terms.get(1).ok_or("evicted")?;
    assert_eq!(core.attempt(2, |c| c.eval(term, &scope)), Ok(None));
    assert_eq!(core.caches.recall.soft_far.buf, [header]);
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 1, &scope, 5)?;
    core.caches.recall.evictions = core.caches.recall.evictions.wrapping_add(1);
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 1, &scope, 5)?;
    let mut repeated = Scope::empty();
    for _ in 0..512 {
        repeated = core
            .heap
            .bind(&repeated, core.heap.peek(&scope, 0))
            .map_err(|e| format!("{e:?}"))?;
    }
    check(&mut core, 0, &repeated, 5)?;
    check(&mut core, 0, &repeated, 1)?;
    for word in [123, ACTIVE_FRAME | 1, ACTIVE_FRAME | 2] {
        core.caches.recall.soft_deep.buf = vec![word];
        check(&mut core, 0, &repeated, 1)?;
    }
    core.caches.recall.soft_deep.buf.clear();
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 0, &scope, 1)?;
    check(&mut core, 1, &scope, 5)?;
    let saved = core.caches.recall.soft_far.buf.clone();
    core.caches.recall.soft_deep.buf = vec![ACTIVE_FRAME | 2];
    check(&mut core, 0, &scope, 1)?;
    assert_eq!(core.caches.recall.soft_far.buf, saved);
    check(&mut core, 2, &scope, 5)?;
    core.caches.recall.soft_deep.buf = vec![123];
    check(&mut core, 2, &scope, 1)?;
    check(&mut core, 1, &scope, 5)?;
    core.reset();
    assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
    let scope = wrapped_scope(&mut core, ty, 512)?;
    core.caches.recall.soft_far.buf.push(header);
    check(&mut core, 0, &scope, 5)?;
    Ok(())
}

#[test]
fn nested_far_keys_match_the_original_scope_and_rollback_pending_stores() -> Made<()> {
    for (range, deep) in [(512, false), (1024, true)] {
        for is_proj in [false, true] {
            let (tables, library, term, ty) = wrapped_dag(range, 200, is_proj)?;
            let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
            let scope = wrapped_scope(&mut core, ty, range)?;
            let mut key = vec![term.0, scope.root()];
            key.extend((31..range).map(|idx| core.heap.peek(&scope, idx).0));
            let sf = target_far_mut(&mut core.caches.recall, deep);
            sf.buf.resize(sf.buf_cap().saturating_sub(key.len()), 123);
            let prefix = sf.buf.clone();
            core.caches.begin_pending();
            assert_eq!(core.attempt(267, |host| host.eval(term, &scope)), Ok(None));
            core.caches.end_pending();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert_eq!(sf.held(), 0);
            core.caches.begin_pending();
            let value = core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert!(sf.words.ends_with(&key));
            assert!(sf.held_pending() > 0);
            let before = core.steps;
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert_eq!(core.steps, before.saturating_add(1));
            let generation = core.caches.recall.evictions;
            core.caches.end_pending();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert_eq!(sf.held(), 0);
            assert_eq!(sf.words.len(), 0);
            assert_eq!(
                core.caches.recall.evictions,
                generation.wrapping_add(u64::from(!deep))
            );
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert!(core.steps > before.saturating_add(2));
            assert_eq!(target_far(&core.caches.recall, deep).buf, prefix);
            core.reset();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf.len(), 0);
            assert_eq!(sf.held(), 0);
            let scope = wrapped_scope(&mut core, ty, range)?;
            let start = core.steps;
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert!(core.steps > start.saturating_add(1));
        }
    }
    Ok(())
}

fn pressure_terms(tables: &mut Tables, prop: ExportId) -> Made<(ExportId, ExportId, ExportId)> {
    let body = push_node(tables, ExportNode::BVar(0))?;
    let hot = push_node(tables, ExportNode::BVar(511))?;
    let a = push_node(tables, ExportNode::BVar(510))?;
    let b = push_node(tables, ExportNode::BVar(509))?;
    let mut chain = |mut cur: ExportId, count: usize, padding: usize| -> Made<ExportId> {
        for _ in 0..padding {
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        for _ in 0..count {
            cur = push_node(tables, ExportNode::Let(prop, cur, body))?;
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        Ok(cur)
    };
    Ok((chain(hot, 40, 2)?, chain(a, 300, 7)?, chain(b, 300, 2)?))
}

#[test]
fn far_overflow_preserves_hot_entries_and_primary_admission_limits() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let (hot, a, b) = pressure_terms(&mut tables, prop)?;
    let mut projected = hot;
    for _ in 0..270 {
        projected = push_node(&mut tables, ExportNode::Proj(name, 0, projected))?;
    }
    let run = |switches, limits, last| {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        for (term, idx) in [(hot, 511), (a, 510), (b, 509)] {
            let expected = core.heap.peek(&scope, idx);
            assert_eq!(core.eval(term_of(&tables, term)?, &scope), Ok(expected));
        }
        assert_eq!(core.steps, 641);
        let result = core.eval(term_of(&tables, last)?, &scope);
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        Ok::<_, String>((core, result))
    };
    for (last, steps) in [(hot, 642), (projected, 912)] {
        let limits = Limits {
            max_steps: steps,
            max_depth: 300,
            ..LIMITS
        };
        let (all, val) = run(Switches::ALL, limits, last)?;
        assert_eq!(run(Switches::NONE, limits, last)?.1, Err(Code::STEPS));
        let (none, reference) = run(Switches::NONE, LIMITS, last)?;
        let (relaxed, cached) = run(Switches::ALL, LIMITS, last)?;
        assert_eq!((cached, relaxed.steps), (val, all.steps));
        assert!(relaxed.steps <= none.steps);
        let val = val.map_err(|e| format!("{e:?}"))?;
        assert_eq!(reference, Ok(val));
        assert!(val_tree_eq(&all, val, &none, val));
        assert_eq!(all.steps, steps);
        assert_eq!(none.steps, steps.saturating_add(39));
        let nodes = if last == hot { 514 } else { 784 };
        for (switches, max_steps) in [(Switches::ALL, steps), (Switches::NONE, none.steps)] {
            let tight = Limits {
                max_steps,
                max_depth: 1,
                max_nodes: nodes,
            };
            assert_eq!(run(switches, tight, last)?.1, Ok(val));
        }
        assert_eq!(all.caches.recall.evictions, 10);
        let sf = &all.caches.recall.soft_far;
        assert_eq!((sf.slots.capacity(), sf.words.capacity()), (512, 247_296));
        assert_eq!((sf.len, sf.words.len()), (301, 149_323));
        let bytes = sf
            .slots
            .capacity()
            .saturating_mul(size_of::<[u32; 4]>())
            .saturating_add(
                sf.words
                    .capacity()
                    .saturating_add(sf.buf.capacity())
                    .saturating_mul(size_of::<u32>()),
            );
        assert!(bytes <= 999_312);
        let tighter = Limits {
            max_steps: steps.saturating_sub(1),
            ..limits
        };
        assert_eq!(run(Switches::ALL, tighter, last)?.1, Err(Code::STEPS));
    }
    Ok(())
}

fn mixed_size_pressure(tables: &mut Tables, prop: ExportId, name: NameId) -> Made<[ExportId; 5]> {
    let body = push_node(tables, ExportNode::BVar(0))?;
    let leaf = push_node(tables, ExportNode::BVar(249))?;
    let middle = push_node(tables, ExportNode::BVar(509))?;
    let outer = push_node(tables, ExportNode::BVar(511))?;
    let mut wrap = |mut cur: ExportId, tail, count| -> Made<ExportId> {
        for _ in 0..count {
            cur = push_node(tables, ExportNode::Let(prop, cur, tail))?;
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        Ok(cur)
    };
    let child = wrap(leaf, body, 40)?;
    let parent = wrap(child, middle, 1)?;
    let warm = wrap(parent, body, 135)?;
    let pressure = wrap(parent, outer, 1)?;
    let pressure = wrap(pressure, body, 134)?;
    let mut projected = child;
    for _ in 0..270 {
        projected = push_node(tables, ExportNode::Proj(name, 0, projected))?;
    }
    Ok([child, parent, warm, pressure, projected])
}

#[test]
fn spilling_parent_preserves_smaller_descendant_admission_at_identical_limits() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let [child, _, warm, pressure, projected] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = term_of(&tables, child)?;
    let run = |switches, max_steps, max_depth| {
        let limits = Limits {
            max_steps,
            max_depth,
            max_nodes: 784,
        };
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        for (term, steps) in [(warm, 177), (pressure, 353)] {
            core.eval(term_of(&tables, term)?, &scope)
                .map_err(|e| format!("{e:?}"))?;
            assert_eq!(core.steps, steps);
        }
        if switches == Switches::ALL {
            let sf = &core.caches.recall.soft_far;
            assert_eq!(
                (sf.len, sf.words.len(), core.caches.recall.evictions),
                (266, 130_842, 7)
            );
            let mut key = vec![child.0, scope.root()];
            key.extend((31..250).map(|idx| core.heap.peek(&scope, idx).0));
            assert!(sf.words.windows(key.len()).any(|saved| saved == key));
        }
        let result = core.eval(term_of(&tables, projected)?, &scope);
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        Ok::<_, String>((core, result))
    };
    let (all, found) = run(Switches::ALL, 663, 310)?;
    let (none, expected) = run(Switches::NONE, 663, 310)?;
    let value = found.map_err(|e| format!("{e:?}"))?;
    assert_eq!(expected, Ok(value));
    assert!(val_tree_eq(&all, value, &none, value));
    assert_eq!((all.steps, none.steps), (624, 663));
    for (steps, depth, cached, uncached) in [
        (663, 300, Ok(value), Ok(value)),
        (663, 1, Ok(value), Ok(value)),
        (624, 300, Ok(value), Err(Code::STEPS)),
        (623, 300, Err(Code::STEPS), Err(Code::STEPS)),
    ] {
        assert_eq!(run(Switches::ALL, steps, depth)?.1, cached);
        assert_eq!(run(Switches::NONE, steps, depth)?.1, uncached);
    }
    Ok(())
}

fn fill_primary_to(sf: &mut super::super::recall::SoftFar, target: usize, value: Val) -> Made<()> {
    for id in 1_u32.. {
        let left = target.saturating_sub(sf.words.len());
        if left == 0 {
            return Ok(());
        }
        let key = far_key(id, left.min(512), 0);
        assert!(!store_into(sf, &key, id.wrapping_mul(3), value, false));
    }
    Err(String::from("primary fill"))
}

fn latest_spill_dag(nested: bool) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let outer = push_node(&mut tables, ExportNode::BVar(16_157))?;
    let mut shared = push_node(&mut tables, ExportNode::BVar(512))?;
    if nested {
        for _ in 0..20 {
            shared = push_node(&mut tables, ExportNode::App(f, shared))?;
        }
    }
    for _ in 0..10 {
        shared = push_node(&mut tables, ExportNode::Let(prop, shared, var))?;
    }
    let first = push_node(&mut tables, ExportNode::Let(prop, var, shared))?;
    let _ = push_node(&mut tables, ExportNode::App(first, first))?;
    let mut wrapped = shared;
    if nested {
        for _ in 0..22 {
            wrapped = push_node(&mut tables, ExportNode::App(f, wrapped))?;
        }
    }
    let value = push_node(&mut tables, ExportNode::App(var, var))?;
    let second = push_node(&mut tables, ExportNode::Let(prop, value, wrapped))?;
    let left = push_node(&mut tables, ExportNode::App(f, second))?;
    let mut term = push_node(&mut tables, ExportNode::App(left, first))?;
    for _ in 0..67 {
        term = push_node(&mut tables, ExportNode::Let(prop, term, outer))?;
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
    }
    let term = term_of(&tables, term)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

fn latest_spill_scope(core: &mut Core<'_>, ty: TermId, literal: bool) -> Made<Scope> {
    if !literal {
        return wrapped_scope(core, ty, 16_158);
    }
    let mut scope = wrapped_scope(core, ty, 1)?;
    let value = core.heap.peek(&scope, 0);
    for _ in 1..16_158 {
        scope = core
            .heap
            .bind(&scope, value)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok(scope)
}

#[test]
fn newest_spill_preserves_single_slot_step_and_depth_limits_when_companion_changes() -> Made<()> {
    for (nested, steps) in [(false, 84_u64), (true, 126)] {
        let (tables, library, term, ty) = latest_spill_dag(nested)?;
        for literal in [false, true] {
            for (max_steps, max_depth, error) in [
                (steps, 25, None),
                (steps, 32, None),
                (steps, 42, None),
                (steps.saturating_sub(1), 42, Some(Code::STEPS)),
                (steps, 24, nested.then_some(Code::DEPTH)),
            ] {
                let mut core = make_core(
                    &tables,
                    &library,
                    Limits {
                        max_steps,
                        max_depth,
                        ..LIMITS
                    },
                    Switches::ALL,
                );
                let scope = latest_spill_scope(&mut core, ty, literal)?;
                let expected = core.heap.peek(&scope, 16_156);
                let result = core.eval(term, &scope);
                assert_eq!(
                    result,
                    error.map_or(Ok(expected), Err),
                    "{nested} {literal} {max_steps} {max_depth}"
                );
                if error.is_none() {
                    assert_eq!(core.steps, steps);
                }
                assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(core.caches.recall.soft_deep.buf.len(), 0);
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.heap.vars_len()),
                    (0, 0, 16_158)
                );
            }
        }
    }
    Ok(())
}

fn cross_table_dag(deep: bool, wrap_parent: bool) -> Made<(Tables, Library, [TermId; 4])> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let outer = push_node(&mut tables, ExportNode::BVar(if deep { 1024 } else { 511 }))?;
    let mut inner = push_node(&mut tables, ExportNode::BVar(if deep { 511 } else { 512 }))?;
    for _ in 0..20 {
        inner = push_node(&mut tables, ExportNode::App(f, inner))?;
    }
    let descendant = push_node(&mut tables, ExportNode::Let(prop, inner, var))?;
    let nested = push_node(&mut tables, ExportNode::App(f, descendant))?;
    let first = if deep {
        push_node(&mut tables, ExportNode::Let(prop, nested, outer))?
    } else {
        push_node(&mut tables, ExportNode::Let(prop, var, nested))?
    };
    let mut second = outer;
    for _ in 0..4 {
        second = push_node(&mut tables, ExportNode::Let(prop, second, var))?;
    }
    for term in [first, second] {
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
    }
    let mut wrapped = if wrap_parent { first } else { descendant };
    for _ in 0..22 {
        wrapped = push_node(&mut tables, ExportNode::App(var, wrapped))?;
    }
    let terms = [prop, first, second, wrapped].map(|id| term_of(&tables, id));
    let [ty, a, b, last] = terms;
    Ok((tables, library, [ty?, a?, b?, last?]))
}

fn fill_active_tables(core: &mut Core<'_>) -> Made<()> {
    use super::shared::ACTIVE_FRAME;
    for table in [true, false] {
        let sf = target_far_mut(&mut core.caches.recall, table);
        let live = u32::try_from(sf.buf_cap()).map_err(|_| "live")?;
        sf.buf.push(ACTIVE_FRAME | live);
    }
    Ok(())
}

#[test]
fn repeated_spills_preserve_the_last_single_slot_hit_after_companion_release() -> Made<()> {
    for deep in [true, false] {
        let (tables, library, [ty, a, b, last]) = cross_table_dag(deep, true)?;
        for max_depth in [23, 32, 42] {
            let limits = Limits {
                max_depth,
                max_steps: 76,
                ..LIMITS
            };
            let mut core = make_core(&tables, &library, limits, Switches::ALL);
            let scope = wrapped_scope(&mut core, ty, 1025)?;
            fill_active_tables(&mut core)?;
            for term in [a, b, a, a] {
                core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            }
            target_far_mut(&mut core.caches.recall, !deep).buf.clear();
            let before = core.steps;
            core.eval(last, &scope)
                .map_err(|e| format!("{deep} {max_depth} {e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), 23);
            assert_eq!(target_far(&core.caches.recall, !deep).held(), 0);
        }
    }
    Ok(())
}

#[test]
fn cross_table_spills_admit_descendants_when_companion_headroom_returns() -> Made<()> {
    for deep in [true, false] {
        let (tables, library, [ty, a, b, last]) = cross_table_dag(deep, false)?;
        for max_depth in [32, 42, 23, 22] {
            let mut core = make_core(
                &tables,
                &library,
                Limits {
                    max_depth,
                    ..LIMITS
                },
                Switches::ALL,
            );
            let scope = wrapped_scope(&mut core, ty, 1025)?;
            fill_active_tables(&mut core)?;
            let first = core.eval(a, &scope);
            if max_depth == 22 {
                assert_eq!(first, Err(Code::DEPTH));
                continue;
            }
            let value = first.map_err(|e| format!("first {deep} {max_depth} {e:?}"))?;
            core.eval(b, &scope).map_err(|e| format!("second {e:?}"))?;
            let companion = target_far_mut(&mut core.caches.recall, !deep);
            assert_eq!(companion.held(), 0);
            assert!(companion.buf.len() > 1);
            companion.buf.clear();
            assert_eq!(core.eval(a, &scope), Ok(value));
            let inner = if deep {
                scope
            } else {
                core.heap
                    .bind(&scope, core.heap.peek(&scope, 0))
                    .map_err(|e| format!("{e:?}"))?
            };
            let before = core.steps;
            core.eval(last, &inner)
                .map_err(|e| format!("wrapped {deep} {max_depth} {e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), 23);
            assert_eq!(target_far(&core.caches.recall, !deep).held(), 1);
        }
    }
    Ok(())
}

#[test]
fn spill_reuse_requires_unchanged_headroom_and_no_eviction_during_or_since_evaluation() -> Made<()>
{
    use super::shared::ACTIVE_FRAME;
    let active = |live| ACTIVE_FRAME | live;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let [child, parent, ..] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = term_of(&tables, child)?;
    let parent = term_of(&tables, parent)?;
    for remaining in [0_usize, 221] {
        let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        let expected = core.heap.peek(&scope, 508);
        let eval_parent = |core: &mut Core<'_>, cost| {
            let before = core.steps;
            assert_eq!(core.eval(parent, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(cost));
        };
        let sf = &mut core.caches.recall.soft_far;
        fill_primary_to(sf, sf.words_cap().saturating_sub(remaining), expected)?;
        sf.buf.push(active(65_400));
        eval_parent(&mut core, 41);
        eval_parent(&mut core, 1);
        let generation = core.caches.recall.evictions;
        let sf = &mut core.caches.recall.soft_far;
        *sf.buf.first_mut().ok_or("active spill")? = active(65_205);
        eval_parent(&mut core, 41);
        if remaining == 0 {
            assert_eq!(core.caches.recall.evictions, generation.wrapping_add(1));
            assert_eq!(core.caches.recall.soft_far.buf.len(), 1);
            eval_parent(&mut core, 2);
        } else {
            assert_eq!(core.caches.recall.evictions, generation);
            eval_parent(&mut core, 1);
            let saved = core::mem::take(&mut core.caches.recall.soft_far.buf);
            let Node::Let(_, inner, _) = core.node(child) else {
                return Err(String::from("child let"));
            };
            core.eval(inner, &scope).map_err(|e| format!("{e:?}"))?;
            assert!(core.caches.recall.evictions > generation);
            core.caches.recall.soft_far.buf = saved;
            eval_parent(&mut core, 41);
        }
        eval_parent(&mut core, 1);
        core.reset();
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
    }
    Ok(())
}

#[test]
fn deep_evictions_and_refused_pending_stores_invalidate_spills_without_bumping_recall() -> Made<()>
{
    use super::shared::ACTIVE_FRAME;
    let (mut tables, library, comb, name, prop) = setup_base(LIMITS)?;
    let [_, far, ..] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = build_let_dag(&mut tables, comb, prop, 699, 3)?;
    let _ = push_node(&mut tables, ExportNode::App(child, child))?;
    let body = push_node(&mut tables, ExportNode::BVar(1024))?;
    let deep = push_node(&mut tables, ExportNode::Let(prop, child, body))?;
    let _ = push_node(&mut tables, ExportNode::App(deep, deep))?;
    for pending in [false, true] {
        let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 1024)?;
        let expected = core.heap.peek(&scope, 1023);
        let sf = &mut core.caches.recall.soft_deep;
        fill_primary_to(sf, sf.words_cap(), expected)?;
        let generation = core.caches.recall.evictions;
        if pending {
            core.caches.begin_pending();
        }
        let live = 65_400;
        core.caches.recall.soft_far.buf.push(ACTIVE_FRAME | live);
        core.eval(term_of(&tables, far)?, &scope)
            .map_err(|e| format!("{e:?}"))?;
        assert!(core.caches.recall.soft_far.buf.len() > 1);
        let sf = &mut core.caches.recall.soft_deep;
        let live = u32::try_from(sf.buf_cap().saturating_sub(800)).map_err(|_| "live")?;
        sf.buf.push(ACTIVE_FRAME | live);
        assert_eq!(core.eval(term_of(&tables, deep)?, &scope), Ok(expected));
        let recall = &core.caches.recall;
        assert_eq!(recall.evictions, generation);
        assert_eq!(recall.soft_far.buf.len(), 1);
        assert_eq!(recall.soft_deep.buf.len(), 1);
        assert_eq!(
            recall.soft_deep.words.len() == recall.soft_deep.words_cap(),
            pending
        );
        if pending {
            core.caches.end_pending();
        }
        core.reset();
        assert_eq!(core.caches.recall.held(), 0);
    }
    Ok(())
}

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
                        assert_eq!(core.heap.size(), super::super::table::index(nodes));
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

#[derive(Clone, Copy, Debug)]
enum ErasedLets {
    Identity,
    Allocating,
    Open,
}

fn erased_let_pair(core: &mut Core<'_>, shape: ErasedLets) -> Res<(Val, Val)> {
    use super::super::constant::{Constant, Kind, Proof};
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let open = matches!(shape, ErasedLets::Open);
    let mut body = prop;
    let mut pi = prop;
    for _ in 0..if open { 1024 } else { 128 } {
        body = match shape {
            ErasedLets::Allocating => {
                pi = core.make(Node::Pi(prop, pi))?;
                core.make(Node::Let(ty, body, pi))?
            }
            ErasedLets::Open => core.make(Node::Let(ty, var, body))?,
            ErasedLets::Identity => core.make(Node::Let(ty, body, var))?,
        };
    }
    let dom = if open { ty } else { prop };
    let simple = if matches!(shape, ErasedLets::Allocating) {
        core.make(Node::Pi(prop, prop))?
    } else {
        prop
    };
    let left = core.make(Node::Pi(dom, simple))?;
    let right = core.make(Node::Pi(dom, body))?;
    let first = core.eval(left, &Scope::empty())?;
    let second = core.eval(right, &Scope::empty())?;
    let arrow = core.make(Node::Pi(ty, ty))?;
    let value = core.make(Node::Lam(ty, prop))?;
    let name = NameId(u32::MAX.saturating_sub(1));
    core.own.by_name.insert(name, core.own.constants.len());
    core.own.constants.push(Constant {
        params: 0,
        arity: 0,
        ty: arrow,
        kind: Kind::Definition {
            value,
            rank: u64::MAX,
            native: None,
            method: 0,
        },
        proof: Proof::Never,
        skip: 0,
        pmask: 0,
    });
    let erase = core.heap.make(Cell::Const { name, levels: 0 })?;
    Ok((
        core.heap.apply(erase, &[first])?,
        core.heap.apply(erase, &[second])?,
    ))
}

#[test]
fn speculative_let_comparison_preserves_erasing_fallback() -> Res<()> {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        for (shape, cached, nodes) in [
            (ErasedLets::Identity, 11, 1),
            (ErasedLets::Allocating, 12, 2),
            (ErasedLets::Open, 12, 3),
        ] {
            let steps = if switches == Switches::ALL {
                cached
            } else {
                15_u64
            };
            for cap in [16, steps, steps.saturating_sub(1)] {
                let mut core = make_core(&tables, &library, Limits::DEFAULT, switches);
                let (left, right) = erased_let_pair(&mut core, shape)?;
                core.steps = 0;
                core.limits.max_depth = 4;
                core.limits.max_steps = cap;
                core.ceiling = cap;
                let before = core.heap.size();
                let recall = format!("{:?}", core.caches.recall);
                let result = core.conv(left, right);
                assert_eq!(
                    result,
                    if cap < steps {
                        Err(Code::STEPS)
                    } else {
                        Ok(true)
                    },
                    "{shape:?} {switches:?} {cap}"
                );
                assert_eq!(core.steps, steps);
                if result.is_ok() {
                    assert_eq!(core.heap.size().saturating_sub(before), nodes);
                }
                assert_eq!(core.caches.recall.held(), 0);
                assert_eq!(format!("{:?}", core.caches.recall), recall);
                assert_eq!(
                    (
                        core.depth,
                        core.elided_depth,
                        core.outer_eval_frames,
                        core.heap.vars_len()
                    ),
                    (0, 0, 0, 0)
                );
                assert!(!core.speculating);
            }
        }
    }
    Ok(())
}

#[test]
fn nested_apps_and_beta_share_the_live_frame_budget() -> Made<()> {
    for beta in [false, true] {
        let (mut tables, library, _, _, prop) = setup_base(LIMITS)?;
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        let ty = push_node(&mut tables, ExportNode::Sort(one))?;
        let var = push_node(&mut tables, ExportNode::BVar(0))?;
        let mut inner = var;
        for _ in 0..9 {
            inner = push_node(&mut tables, ExportNode::Let(ty, var, inner))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, inner))?;
        }
        let lambda = push_node(
            &mut tables,
            ExportNode::Lam(ty, if beta { inner } else { var }),
        )?;
        let mut outer = push_node(
            &mut tables,
            ExportNode::App(var, if beta { prop } else { inner }),
        )?;
        for _ in 0..7 {
            outer = push_node(&mut tables, ExportNode::Let(ty, outer, var))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, outer))?;
        }
        let lambda = term_of(&tables, lambda)?;
        let prop = term_of(&tables, prop)?;
        let outer = term_of(&tables, outer)?;
        let inner = term_of(&tables, inner)?;
        for switches in [Switches::ALL, Switches::NONE] {
            for max_nodes in [9, 15, 16, 17] {
                let mut core = make_core(
                    &tables,
                    &library,
                    Limits {
                        max_nodes,
                        ..LIMITS
                    },
                    switches,
                );
                let setup = |c: &mut Core<'_>| -> Res<_> {
                    let f = c.eval(lambda, &Scope::empty())?;
                    let x = c.eval(prop, &Scope::empty())?;
                    Ok((c.heap.bind(&Scope::empty(), f)?, if beta { x } else { f }))
                };
                let (scope, expected) = setup(&mut core).map_err(|e| format!("{e:?}"))?;
                for _ in 0..2 {
                    let result = core.eval(outer, &scope);
                    assert_eq!(
                        result,
                        if max_nodes < 16 {
                            Err(Fail::Nodes.into())
                        } else {
                            Ok(expected)
                        }
                    );
                    assert_eq!(
                        (
                            core.outer_eval_frames,
                            core.depth,
                            core.args.len(),
                            core.heap.vars_len()
                        ),
                        (0, 0, 0, 1)
                    );
                }
                let scope = core
                    .heap
                    .bind(&scope, expected)
                    .map_err(|e| format!("{e:?}"))?;
                assert_eq!(core.eval(inner, &scope), Ok(expected));
                assert_eq!(core.outer_eval_frames, 0);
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

#[test]
fn checker_accepts_deep_let_bodies_and_rejects_changed_witnesses() -> Made<()> {
    use crate::error::KernelError;
    for (depth, max_depth) in [(512, 512), (32_770, 32_768)] {
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = Limits {
                max_depth,
                ..Limits::DEFAULT
            };
            let mut tables = Tables::new(limits, limits.max_nodes);
            let zero = tables.push_level(Level::Zero).ok_or("zero")?;
            let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
            let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
            let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
            let ty = push_node(&mut tables, ExportNode::Sort(one))?;
            let domain = push_node(&mut tables, ExportNode::Sort(two))?;
            let var = push_node(&mut tables, ExportNode::BVar(0))?;
            let mut body = var;
            for _ in 0..depth {
                body = push_node(&mut tables, ExportNode::Let(domain, var, body))?;
                let _ = push_node(&mut tables, ExportNode::Lam(domain, body))?;
            }
            let f = tables.intern_name("identity").ok_or("identity")?;
            let good = tables.intern_name("good").ok_or("good")?;
            let bad = tables.intern_name("bad").ok_or("bad")?;
            let empty = tables.intern_levels(&[]).ok_or("empty")?;
            let id = push_node(&mut tables, ExportNode::Const(f, empty))?;
            let arrow = push_node(&mut tables, ExportNode::Forall(domain, domain))?;
            let identity = push_node(&mut tables, ExportNode::Lam(domain, var))?;
            let applied = push_node(&mut tables, ExportNode::App(identity, body))?;
            let lambda = push_node(&mut tables, ExportNode::Lam(domain, applied))?;
            let goal = push_node(&mut tables, ExportNode::App(id, ty))?;
            let entry = |name, ty, value| Entry {
                name,
                params: &[],
                ty,
                value,
                hints: Some(ReducibilityHint::Regular(0)),
            };
            let mut checker =
                Checker::new(&mut tables, AxiomPolicy::strict(), limits, switches, true)
                    .map_err(|e| format!("{e:?}"))?;
            assert_eq!(
                checker.admit_entry(&mut tables, &entry(f, arrow, lambda)),
                Ok(())
            );
            assert_eq!(
                checker.admit_entry(&mut tables, &entry(good, goal, prop)),
                Ok(())
            );
            assert!(matches!(
                checker.admit_entry(&mut tables, &entry(bad, goal, ty)),
                Err(KernelError::TypeMismatch { .. })
            ));
            assert_eq!(checker.checked(), 2);
        }
    }
    Ok(())
}

fn pure_proj_spine(
    tables: &mut Tables,
    struct_name: NameId,
    root: ExportId,
    depth: usize,
) -> Made<Vec<ExportId>> {
    let mut ids = Vec::with_capacity(depth.saturating_add(1));
    let mut cur = root;
    ids.push(cur);
    for _ in 0..depth {
        cur = push_node(tables, ExportNode::Proj(struct_name, 0, cur))?;
        ids.push(cur);
    }
    Ok(ids)
}

#[test]
fn proj_spine_increments_size_saturates_and_clears_flags() -> Made<()> {
    let depth = usize::try_from(SIZE_MAX)
        .map_err(|_| "size_max")?
        .saturating_add(64);
    let (mut tables, library, comb, struct_name, _) = setup_base(LIMITS)?;
    let u = tables.intern_name("u").ok_or("u")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let levels = tables.intern_levels(&[pu]).ok_or("levels")?;
    let open_root = push_node(&mut tables, ExportNode::BVar(0))?;
    let poly_root = push_node(&mut tables, ExportNode::Const(comb, levels))?;
    let open_spine = pure_proj_spine(&mut tables, struct_name, open_root, depth)?;
    let poly_spine = pure_proj_spine(&mut tables, struct_name, poly_root, depth)?;
    let shared_child = push_node(&mut tables, ExportNode::Proj(struct_name, 0, open_root))?;
    let _ = push_node(&mut tables, ExportNode::App(shared_child, shared_child))?;
    let single_proj = push_node(&mut tables, ExportNode::Proj(struct_name, 0, shared_child))?;
    let core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let base_params = core.heap.terms.get(term_of(&tables, poly_root)?).params();
    assert_ne!(base_params, 0);
    for (k, (&open_id, &poly_id)) in open_spine.iter().zip(&poly_spine).enumerate() {
        let expected_size = u32::try_from(k.saturating_add(1))
            .unwrap_or(SIZE_MAX)
            .min(SIZE_MAX);
        let open_info = core.heap.terms.get(term_of(&tables, open_id)?);
        let poly_info = core.heap.terms.get(term_of(&tables, poly_id)?);
        assert_eq!(open_info.size(), expected_size, "open k={k}");
        assert_eq!(open_info.params(), 0, "open k={k}");
        assert!(!open_info.closed(), "open k={k}");
        assert_eq!(poly_info.size(), expected_size, "poly k={k}");
        assert_eq!(poly_info.params(), base_params, "poly k={k}");
        assert!(poly_info.closed(), "poly k={k}");
    }
    let child_info = core.heap.terms.get(term_of(&tables, shared_child)?);
    let single_info = core.heap.terms.get(term_of(&tables, single_proj)?);
    assert!(child_info.shared());
    assert!(!single_info.shared());
    assert_eq!(single_info.size(), 3);
    assert_eq!(single_info.params(), 0);
    Ok(())
}

fn min_steps_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    hi: u64,
    mut run: F,
) -> Made<u64>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u64;
    let mut hi = hi.max(1);
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let mut probe = make_core(tables, library, limits, switches);
        if probe
            .attempt(mid, |c| run(c, tables))
            .is_ok_and(|v| v.is_some())
        {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_steps"))
}

fn min_depth_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    mut run: F,
) -> Made<u32>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u32;
    let mut hi = limits.max_depth;
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let trial = Limits {
            max_depth: mid,
            ..limits
        };
        let mut probe = make_core(tables, library, trial, switches);
        if run(&mut probe, tables).is_ok() {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_depth"))
}

fn min_nodes_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    mut run: F,
) -> Made<u32>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u32;
    let mut hi = limits.max_nodes;
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let trial = Limits {
            max_nodes: mid,
            ..limits
        };
        let mut probe = make_core(tables, library, trial, switches);
        if run(&mut probe, tables).is_ok() {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_nodes"))
}

fn wrapped_scope_res(core: &mut Core<'_>, ty: TermId, range: u32) -> Res<Scope> {
    core.eval(ty, &Scope::empty())
        .and_then(|val| bind_locals(core, range, val))
}

fn measure_pure_proj_spine(
    tables: &Tables,
    library: &Library,
    prop: ExportId,
    root: TermId,
    limits: Limits,
    switches: Switches,
) -> Made<(u64, u64, u32, u32, Val)> {
    let prop_term = term_of(tables, prop)?;
    let mut core = make_core(tables, library, limits, switches);
    let scope = wrapped_scope(&mut core, prop_term, 1)?;
    let val = core
        .eval(root, &scope)
        .map_err(|e| format!("eval {switches:?}: {e:?}"))?;
    let eval_at = |c: &mut Core<'_>, _t: &Tables| {
        let pscope = wrapped_scope_res(c, prop_term, 1)?;
        c.eval(root, &pscope)
    };
    let min_steps = min_steps_for(tables, library, limits, switches, core.steps, eval_at)?;
    let min_depth = min_depth_for(tables, library, limits, switches, eval_at)?;
    let min_nodes = min_nodes_for(tables, library, limits, switches, eval_at)?;
    Ok((core.steps, min_steps, min_depth, min_nodes, val))
}

#[test]
fn deep_shared_proj_spine_memoizes_and_matches_none_and_rejects_tamper() -> Made<()> {
    let depth = 3_200_usize;
    let fanout = 16_usize;
    let limits = Limits {
        max_depth: 32_768,
        max_steps: 2_000_000,
        ..LIMITS
    };
    let (mut tables, library, comb, struct_name, prop) = setup_base(limits)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let spine_ids = pure_proj_spine(&mut tables, struct_name, var, depth)?;
    let &tip = spine_ids.last().ok_or("tip")?;
    let tip_term = term_of(&tables, tip)?;
    let mut root = tip;
    for _ in 0..fanout {
        let a = push_node(&mut tables, ExportNode::App(f, root))?;
        root = push_node(&mut tables, ExportNode::App(a, tip))?;
    }
    let root_term = term_of(&tables, root)?;
    let (steps_all, min_all, depth_all, nodes_all, val_all) =
        measure_pure_proj_spine(&tables, &library, prop, root_term, limits, Switches::ALL)?;
    let (steps_none, min_none, depth_none, nodes_none, val_none) =
        measure_pure_proj_spine(&tables, &library, prop, root_term, limits, Switches::NONE)?;
    let mut core_all = make_core(&tables, &library, limits, Switches::ALL);
    let mut core_none = make_core(&tables, &library, limits, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, term_of(&tables, prop)?, 1)?;
    let scope_none = wrapped_scope(&mut core_none, term_of(&tables, prop)?, 1)?;
    let tip_info = core_all.heap.terms.get(tip_term);
    assert_eq!(tip_info.size(), SIZE_MAX);
    assert!(tip_info.shared());
    let eval_all = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("all: {e:?}"))?;
    let eval_none = core_none
        .eval(root_term, &scope_none)
        .map_err(|e| format!("none: {e:?}"))?;
    assert_eq!(eval_all, val_all);
    assert_eq!(eval_none, val_none);
    assert!(val_tree_eq(&core_all, eval_all, &core_none, eval_none));
    assert!(steps_all <= steps_none, "all={steps_all} none={steps_none}");
    assert!(min_all <= min_none, "min_all={min_all} min_none={min_none}");
    assert!(depth_all > 0 && depth_none > 0);
    assert!(
        depth_all <= depth_none,
        "depth_all={depth_all} depth_none={depth_none}"
    );
    assert!(nodes_all > 0 && nodes_none > 0);
    assert!(
        nodes_all <= nodes_none,
        "nodes_all={nodes_all} nodes_none={nodes_none}"
    );
    assert!(
        steps_all.saturating_mul(10) < steps_none,
        "expected >=10x step reduction: all={steps_all} none={steps_none}"
    );
    let alt_spine = {
        let mut cur = var;
        for step in 0..depth {
            let field = u32::from(step == depth.saturating_sub(1));
            cur = push_node(&mut tables, ExportNode::Proj(struct_name, field, cur))?;
        }
        cur
    };
    let mut tampered = tip;
    for step in 0..fanout {
        let a = push_node(&mut tables, ExportNode::App(f, tampered))?;
        let leaf = if step == fanout.saturating_sub(1) {
            alt_spine
        } else {
            tip
        };
        tampered = push_node(&mut tables, ExportNode::App(a, leaf))?;
    }
    let tampered_term = term_of(&tables, tampered)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 1)?;
        let good_val = core
            .eval(root_term, &scope)
            .map_err(|e| format!("good {switches:?}: {e:?}"))?;
        let bad_val = core
            .eval(tampered_term, &scope)
            .map_err(|e| format!("bad {switches:?}: {e:?}"))?;
        assert_ne!(good_val, bad_val, "tamper aliased under {switches:?}");
        assert!(
            !val_tree_eq(&core, good_val, &core, bad_val),
            "tamper matched structurally under {switches:?}"
        );
    }
    Ok(())
}

#[test]
fn shared_far_app_with_proj_spine_does_not_raise_max_nodes_cliff() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let proj_spine = pure_proj_spine(&mut tables, struct_name, v31, 6)?;
    let &proj6 = proj_spine.last().ok_or("proj6")?;
    let shared_app = push_node(&mut tables, ExportNode::App(proj6, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let _ = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let app_term = term_of(&tables, shared_app)?;
    let follow_up = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let follow_term = term_of(&tables, follow_up)?;
    let prop_term = term_of(&tables, prop)?;
    let eval_once = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        c.eval(app_term, &scope)
    };
    let eval_twice = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        let _ = c.eval(app_term, &scope)?;
        c.eval(follow_term, &scope)
    };
    let nodes_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_once)?;
    let nodes_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_once)?;
    assert!(
        nodes_all <= nodes_none,
        "single eval nodes_all={nodes_all} nodes_none={nodes_none}"
    );
    let follow_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_twice)?;
    let follow_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_twice)?;
    assert!(
        follow_all <= follow_none,
        "follow-up eval follow_all={follow_all} follow_none={follow_none}"
    );
    let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
    let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
    let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
    let info = core_all.heap.terms.get(app_term);
    assert_eq!(info.size(), 9);
    assert!(info.shared());
    assert!(info.uses_far());
    let slots_before_all = core_all.heap.size();
    let slots_before_none = core_none.heap.size();
    let val_all = core_all
        .eval(app_term, &scope_all)
        .map_err(|e| format!("all: {e:?}"))?;
    let val_none = core_none
        .eval(app_term, &scope_none)
        .map_err(|e| format!("none: {e:?}"))?;
    assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
    assert_eq!(
        core_all.heap.size().saturating_sub(slots_before_all),
        core_none.heap.size().saturating_sub(slots_before_none),
        "eval_shared_app materialized an extra heap slot under ALL"
    );
    let steps_before_hit = core_all.steps;
    let hit_val = core_all
        .eval(app_term, &scope_all)
        .map_err(|e| format!("all hit: {e:?}"))?;
    assert_eq!(hit_val, val_all);
    assert!(
        core_all.steps.saturating_sub(steps_before_hit) <= 1,
        "expected far-key memo hit on second eval"
    );
    Ok(())
}

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_proj_spines() -> Made<()> {
    use super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let mut big_inner = v0;
    for _ in 0..5 {
        let a = push_node(&mut tables, ExportNode::App(f, big_inner))?;
        big_inner = push_node(&mut tables, ExportNode::App(a, v1))?;
    }
    let big_proj9 = pure_proj_spine(&mut tables, struct_name, big_inner, 9)?;
    let big_term = term_of(&tables, *big_proj9.last().ok_or("big_proj9")?)?;
    for switches in [Switches::ALL, Switches::NONE] {
        for depth in [8_usize, 9, 10, 16] {
            let spine = pure_proj_spine(&mut tables, struct_name, v0, depth)?;
            let wanted = term_of(&tables, *spine.last().ok_or("tip")?)?;
            let mut core = make_core(&tables, &library, LIMITS, switches);
            let scope = wrapped_scope(&mut core, prop_term, 2)?;
            let local0 = core.heap.peek(&scope, 0);
            let local1 = core.heap.peek(&scope, 1);
            let mut matching = local0;
            let mut wrong_inner = local1;
            let mut wrong_name = local0;
            let mut wrong_idx = local0;
            for step in 0..depth {
                matching = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: 0,
                        value: matching,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_inner = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: 0,
                        value: wrong_inner,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_name = core
                    .heap
                    .make(Cell::Proj {
                        name: if step == 0 { other_name } else { struct_name },
                        idx: 0,
                        value: wrong_name,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_idx = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: u32::from(step == depth.saturating_sub(1)),
                        value: wrong_idx,
                    })
                    .map_err(|e| format!("{e:?}"))?;
            }
            let before = core.steps;
            expect_val_entry(&mut core, matching, wanted, &scope, FIT_SIZE)
                .map_err(|e| format!("fit depth={depth} {switches:?}: {e:?}"))?;
            assert_eq!(
                core.steps.saturating_sub(before),
                0,
                "expected 0 steps for Proj^{depth}(BVar(0)) under {switches:?}"
            );
            for (label, bad) in [
                ("inner", wrong_inner),
                ("name", wrong_name),
                ("idx", wrong_idx),
                ("short", local0),
            ] {
                assert!(
                    expect_val_entry(&mut core, bad, wanted, &scope, FIT_SIZE).is_err(),
                    "false match on {label} for Proj^{depth} under {switches:?}"
                );
            }
        }
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let big_val = core
            .eval(big_term, &scope)
            .map_err(|e| format!("big eval {switches:?}: {e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, big_val, big_term, &scope, FIT_SIZE)
            .map_err(|e| format!("big expect {switches:?}: {e:?}"))?;
        assert!(
            core.steps > before,
            "oversized inner Proj^9 should not bypass eval under {switches:?}"
        );
    }
    Ok(())
}

fn build_proj_chain(
    core: &mut Core<'_>,
    base: Val,
    struct_name: NameId,
    other_name: NameId,
    depth: usize,
    bad_name_at: Option<usize>,
    bad_idx_at: Option<usize>,
) -> Res<Val> {
    let mut cur = base;
    for step in 0..depth {
        let name = if bad_name_at == Some(step) {
            other_name
        } else {
            struct_name
        };
        let idx = u32::from(bad_idx_at == Some(step));
        cur = core.heap.make(Cell::Proj {
            name,
            idx,
            value: cur,
        })?;
    }
    Ok(cur)
}

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_astra_mixed_repro() -> Made<()> {
    use super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let p7_v0 = pure_proj_spine(&mut tables, struct_name, v0, 7)?;
    let p7_v0_id = *p7_v0.last().ok_or("p7_v0")?;
    let astra_exp = push_node(&mut tables, ExportNode::App(v1, p7_v0_id))?;
    let astra_term = term_of(&tables, astra_exp)?;

    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let local0 = core.heap.peek(&scope, 0);
        let local1 = core.heap.peek(&scope, 1);
        assert_eq!(core.heap.terms.get(astra_term).size(), 10);

        let arg_ok = build_proj_chain(&mut core, local0, struct_name, other_name, 7, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let val_ok = core
            .heap
            .apply(local1, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, val_ok, astra_term, &scope, FIT_SIZE)
            .map_err(|e| format!("astra {switches:?}: {e:?}"))?;
        assert_eq!(
            core.steps.saturating_sub(before),
            0,
            "expected 0 steps for App(BVar(1), Proj^7(BVar(0))) under {switches:?}"
        );

        let bad_head = core
            .heap
            .apply(local0, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let arg_inner = build_proj_chain(&mut core, local1, struct_name, other_name, 7, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let bad_inner = core
            .heap
            .apply(local1, &[arg_inner])
            .map_err(|e| format!("{e:?}"))?;
        let arg_idx =
            build_proj_chain(&mut core, local0, struct_name, other_name, 7, None, Some(3))
                .map_err(|e| format!("{e:?}"))?;
        let bad_idx = core
            .heap
            .apply(local1, &[arg_idx])
            .map_err(|e| format!("{e:?}"))?;
        let arg_name =
            build_proj_chain(&mut core, local0, struct_name, other_name, 7, Some(0), None)
                .map_err(|e| format!("{e:?}"))?;
        let bad_name = core
            .heap
            .apply(local1, &[arg_name])
            .map_err(|e| format!("{e:?}"))?;
        let bad_arity = core
            .heap
            .apply(local1, &[local0, arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        for (label, bad) in [
            ("head", bad_head),
            ("inner", bad_inner),
            ("idx", bad_idx),
            ("name", bad_name),
            ("arity", bad_arity),
            ("non_app", local0),
        ] {
            assert!(
                expect_val_entry(&mut core, bad, astra_term, &scope, FIT_SIZE).is_err(),
                "false match on {label} for astra reproducer under {switches:?}"
            );
        }
    }
    Ok(())
}

fn push_mixed_big_term(
    tables: &mut Tables,
    v0: ExportId,
    v1: ExportId,
    proj_v0: ExportId,
) -> Made<(ExportId, TermId)> {
    let mut big_spine = v0;
    for step in 0..5 {
        big_spine = push_node(
            tables,
            ExportNode::App(big_spine, if step % 2 == 0 { v1 } else { v0 }),
        )?;
    }
    let big_exp = push_node(tables, ExportNode::App(big_spine, proj_v0))?;
    Ok((big_exp, term_of(tables, big_exp)?))
}

fn check_lam_and_oversized_fit(
    tables: &Tables,
    library: &Library,
    prop_term: TermId,
    lam_term: TermId,
    big_term: TermId,
    switches: Switches,
) -> Made<()> {
    use super::super::constant::{FIT_SIZE, expect_val_entry};

    let mut core = make_core(tables, library, LIMITS, switches);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let local0 = core.heap.peek(&scope, 0);
    assert_eq!(core.heap.terms.get(lam_term).size(), 12);
    let lam_ok = core
        .eval(lam_term, &scope)
        .map_err(|e| format!("lam eval {switches:?}: {e:?}"))?;
    let before = core.steps;
    expect_val_entry(&mut core, lam_ok, lam_term, &scope, FIT_SIZE)
        .map_err(|e| format!("lam fit {switches:?}: {e:?}"))?;
    assert_eq!(core.steps.saturating_sub(before), 0);
    assert!(expect_val_entry(&mut core, local0, lam_term, &scope, FIT_SIZE).is_err());

    let big_val = core
        .eval(big_term, &scope)
        .map_err(|e| format!("big eval {switches:?}: {e:?}"))?;
    let before = core.steps;
    expect_val_entry(&mut core, big_val, big_term, &scope, FIT_SIZE)
        .map_err(|e| format!("big fit {switches:?}: {e:?}"))?;
    assert!(core.steps > before);
    Ok(())
}

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_deep_mixed_and_lam() -> Made<()> {
    use super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let p6_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 6)?
        .last()
        .ok_or("p6_v0")?;
    let inner_app = push_node(&mut tables, ExportNode::App(v1, p6_v0))?;
    let p5_inner = *pure_proj_spine(&mut tables, struct_name, inner_app, 5)?
        .last()
        .ok_or("p5_inner")?;
    let p8_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 8)?
        .last()
        .ok_or("p8_v0")?;
    let deep_exp = push_node(&mut tables, ExportNode::App(p5_inner, p8_v0))?;
    let deep_term = term_of(&tables, deep_exp)?;
    let p9_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 9)?
        .last()
        .ok_or("p9_v0")?;
    let lam_exp = push_node(&mut tables, ExportNode::Lam(v0, p9_v0))?;
    let lam_term = term_of(&tables, lam_exp)?;
    let p7_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 7)?
        .last()
        .ok_or("p7_v0")?;
    let (_, big_term) = push_mixed_big_term(&mut tables, v0, v1, p7_v0)?;

    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let local0 = core.heap.peek(&scope, 0);
        let local1 = core.heap.peek(&scope, 1);
        assert_eq!(core.heap.terms.get(deep_term).size(), 24);
        let inner_arg = build_proj_chain(&mut core, local0, struct_name, other_name, 6, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let inner_val = core
            .heap
            .apply(local1, &[inner_arg])
            .map_err(|e| format!("{e:?}"))?;
        let head_ok =
            build_proj_chain(&mut core, inner_val, struct_name, other_name, 5, None, None)
                .map_err(|e| format!("{e:?}"))?;
        let arg_ok = build_proj_chain(&mut core, local0, struct_name, other_name, 8, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let deep_ok = core
            .heap
            .apply(head_ok, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, deep_ok, deep_term, &scope, FIT_SIZE)
            .map_err(|e| format!("deep {switches:?}: {e:?}"))?;
        assert_eq!(core.steps.saturating_sub(before), 0);
        let bad_outer =
            build_proj_chain(&mut core, local0, struct_name, other_name, 8, None, Some(7))
                .map_err(|e| format!("{e:?}"))?;
        let bad_mid = build_proj_chain(
            &mut core,
            inner_val,
            struct_name,
            other_name,
            5,
            Some(2),
            None,
        )
        .map_err(|e| format!("{e:?}"))?;
        let bad_leaf =
            build_proj_chain(&mut core, local0, struct_name, other_name, 6, None, Some(1))
                .map_err(|e| format!("{e:?}"))?;
        let bad_inner_val = core
            .heap
            .apply(local1, &[bad_leaf])
            .map_err(|e| format!("{e:?}"))?;
        let bad_inner_head = build_proj_chain(
            &mut core,
            bad_inner_val,
            struct_name,
            other_name,
            5,
            None,
            None,
        )
        .map_err(|e| format!("{e:?}"))?;
        for (label, h, a) in [
            ("outer_idx", head_ok, bad_outer),
            ("mid_name", bad_mid, arg_ok),
            ("inner_idx", bad_inner_head, arg_ok),
        ] {
            let bad = core.heap.apply(h, &[a]).map_err(|e| format!("{e:?}"))?;
            assert!(
                expect_val_entry(&mut core, bad, deep_term, &scope, FIT_SIZE).is_err(),
                "false match on {label} under {switches:?}"
            );
        }
        check_lam_and_oversized_fit(&tables, &library, prop_term, lam_term, big_term, switches)?;
    }
    Ok(())
}

fn push_test_axiom(library: &mut Library, name: NameId, ty: TermId, arity: usize) {
    use super::super::constant::{Constant, Kind, Proof};
    use super::super::table::index;

    let place = library.constants.len();
    library.constants.push(Constant {
        params: 0,
        arity,
        ty,
        kind: Kind::Axiom,
        proof: Proof::Never,
        skip: 0,
        pmask: 0,
    });
    let slot = index(name.0);
    if library.by_name.len() <= slot {
        library.by_name.resize(slot.saturating_add(1), 0);
    }
    if let Some(entry) = library.by_name.get_mut(slot) {
        *entry = u32::try_from(place.saturating_add(1)).unwrap_or(0);
    }
}

fn make_mixed_tel_core<'a>(
    tables: &'a Tables,
    library: &'a Library,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
    switches: Switches,
) -> Made<(Core<'a>, Scope)> {
    let mut c = make_core(tables, library, LIMITS, switches);
    c.visible = library.constants.len();
    let prop_val = c
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let a0 = c.heap.local(0, prop_val).map_err(|e| format!("{e:?}"))?;
    let a1 = c.heap.local(1, prop_val).map_err(|e| format!("{e:?}"))?;
    let arg_spine = build_proj_chain(&mut c, a1, struct_name, other_name, 7, None, None)
        .map_err(|e| format!("{e:?}"))?;
    let bad_spine = build_proj_chain(&mut c, a1, struct_name, other_name, 7, None, Some(2))
        .map_err(|e| format!("{e:?}"))?;
    let ty_a2_mixed = c
        .heap
        .apply(a0, &[arg_spine])
        .map_err(|e| format!("{e:?}"))?;
    let ty_a2_small = c.heap.apply(a0, &[a1]).map_err(|e| format!("{e:?}"))?;
    let ty_a2_bad = c
        .heap
        .apply(a0, &[bad_spine])
        .map_err(|e| format!("{e:?}"))?;
    let a2_mixed = c.heap.local(2, ty_a2_mixed).map_err(|e| format!("{e:?}"))?;
    let a2_small = c.heap.local(3, ty_a2_small).map_err(|e| format!("{e:?}"))?;
    let a2_bad = c.heap.local(4, ty_a2_bad).map_err(|e| format!("{e:?}"))?;
    let mut tscope = Scope::empty();
    for local in [a0, a1, a2_mixed, a2_small, a2_bad] {
        tscope = c.heap.bind(&tscope, local).map_err(|e| format!("{e:?}"))?;
    }
    Ok((c, tscope))
}

fn ensure_param_small_fit(core: &mut Core<'_>, name: NameId, ty: TermId) -> Made<bool> {
    use super::super::constant::TelParam;

    let span = core
        .caches
        .telescopes
        .ensure(&core.heap.terms, name, ty, 3)
        .ok_or("span")?;
    Ok(core
        .caches
        .telescopes
        .param(span, 2)
        .ok_or("param2")?
        .has(TelParam::SMALL_FIT))
}

fn check_tel_app_steps(
    core: &mut Core<'_>,
    name: NameId,
    ty: TermId,
    call: TermId,
    head: TermId,
    args: &[TermId],
    scope: &Scope,
) -> Made<u64> {
    use super::super::constant::{TelCheckCtx, check_const_app_entry};

    assert!(ensure_param_small_fit(core, name, ty)?);
    let base = core.spine.len();
    for &arg in args.iter().rev() {
        core.spine.push(arg);
    }
    let before = core.steps;
    let out = check_const_app_entry(
        core,
        &TelCheckCtx {
            head,
            name,
            levels: 0,
            scope,
            want: true,
            base,
            args: core.args.len(),
        },
    )
    .map_err(|e| format!("tel {e:?}"))?
    .ok_or("missing tel")?;
    assert!(out.done);
    let tel_steps = core.steps.saturating_sub(before);
    core.spine.truncate(base);
    let _ = core
        .check(call, scope, true)
        .map_err(|e| format!("{e:?}"))?;
    Ok(tel_steps)
}

#[test]
fn expect_tel_keeps_zero_step_fit_for_mixed_app_proj_trees() -> Made<()> {
    let (mut tables, mut library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let _ = library.note_params(&[]).map_err(|e| format!("{e:?}"))?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let c_mixed_name = tables.intern_name("c_mixed").ok_or("c_mixed")?;
    let c_small_name = tables.intern_name("c_small").ok_or("c_small")?;
    let c_big_name = tables.intern_name("c_big").ok_or("c_big")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let v2 = push_node(&mut tables, ExportNode::BVar(2))?;
    let v3 = push_node(&mut tables, ExportNode::BVar(3))?;
    let v4 = push_node(&mut tables, ExportNode::BVar(4))?;
    let prop_term = term_of(&tables, prop)?;
    let proj_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 7)?
        .last()
        .ok_or("proj_v0")?;
    let astra_exp = push_node(&mut tables, ExportNode::App(v1, proj_v0))?;
    let small_exp = push_node(&mut tables, ExportNode::App(v1, v0))?;
    let (big_exp, _) = push_mixed_big_term(&mut tables, v0, v1, proj_v0)?;
    let pi_of = |tables: &mut Tables, dom: ExportId| -> Made<TermId> {
        let p2 = push_node(tables, ExportNode::Forall(dom, prop))?;
        let p1 = push_node(tables, ExportNode::Forall(prop, p2))?;
        let p0 = push_node(tables, ExportNode::Forall(prop, p1))?;
        term_of(tables, p0)
    };
    let (ty_mixed, ty_small, ty_big) = (
        pi_of(&mut tables, astra_exp)?,
        pi_of(&mut tables, small_exp)?,
        pi_of(&mut tables, big_exp)?,
    );
    let c_mixed_head = push_node(&mut tables, ExportNode::Const(c_mixed_name, empty))?;
    let c_small_head = push_node(&mut tables, ExportNode::Const(c_small_name, empty))?;
    let app_of = |tables: &mut Tables, head: ExportId, last: ExportId| -> Made<TermId> {
        let a = push_node(tables, ExportNode::App(head, v4))?;
        let b = push_node(tables, ExportNode::App(a, v3))?;
        let c = push_node(tables, ExportNode::App(b, last))?;
        term_of(tables, c)
    };
    let (t_v1, t_v2, t_v3, t_v4) = (
        term_of(&tables, v1)?,
        term_of(&tables, v2)?,
        term_of(&tables, v3)?,
        term_of(&tables, v4)?,
    );
    let (h_mixed, h_small) = (
        term_of(&tables, c_mixed_head)?,
        term_of(&tables, c_small_head)?,
    );
    let call_mixed = app_of(&mut tables, c_mixed_head, v2)?;
    let call_small = app_of(&mut tables, c_small_head, v1)?;
    let call_bad = app_of(&mut tables, c_mixed_head, v0)?;
    for (name, ty) in [
        (c_mixed_name, ty_mixed),
        (c_small_name, ty_small),
        (c_big_name, ty_big),
    ] {
        push_test_axiom(&mut library, name, ty, 0);
    }

    for switches in [Switches::ALL, Switches::NONE] {
        let (mut c_mixed, scope_mixed) = make_mixed_tel_core(
            &tables,
            &library,
            prop_term,
            struct_name,
            other_name,
            switches,
        )?;
        assert!(!ensure_param_small_fit(&mut c_mixed, c_big_name, ty_big)?);
        let steps_mixed = check_tel_app_steps(
            &mut c_mixed,
            c_mixed_name,
            ty_mixed,
            call_mixed,
            h_mixed,
            &[t_v4, t_v3, t_v2],
            &scope_mixed,
        )?;
        let (mut c_small, scope_small) = make_mixed_tel_core(
            &tables,
            &library,
            prop_term,
            struct_name,
            other_name,
            switches,
        )?;
        let steps_small = check_tel_app_steps(
            &mut c_small,
            c_small_name,
            ty_small,
            call_small,
            h_small,
            &[t_v4, t_v3, t_v1],
            &scope_small,
        )?;
        assert_eq!(steps_mixed, steps_small);
        assert!(c_mixed.check(call_bad, &scope_mixed, true).is_err());
    }
    Ok(())
}

#[test]
fn nine_node_shared_far_app_preserves_max_nodes_parity() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let a1 = push_node(&mut tables, ExportNode::App(v31, v0))?;
    let a2 = push_node(&mut tables, ExportNode::App(a1, v0))?;
    let a3 = push_node(&mut tables, ExportNode::App(a2, v0))?;
    let proj_spine = pure_proj_spine(&mut tables, struct_name, a3, 6)?;
    let &proj6 = proj_spine.last().ok_or("proj6")?;
    let outer9 = push_node(&mut tables, ExportNode::App(proj6, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let term9 = term_of(&tables, outer9)?;

    let proj1 = push_node(&mut tables, ExportNode::Proj(struct_name, 0, a2))?;
    let outer8 = push_node(&mut tables, ExportNode::App(proj1, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let term8 = term_of(&tables, outer8)?;

    let prop_term = term_of(&tables, prop)?;
    for (label, target, want_size, want_far) in
        [("nine", term9, 15_u32, true), ("eight", term8, 8_u32, true)]
    {
        let eval_once = |c: &mut Core<'_>, _t: &Tables| {
            let scope = wrapped_scope_res(c, prop_term, 32)?;
            c.eval(target, &scope)
        };
        let nodes_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_once)?;
        let nodes_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_once)?;
        assert!(
            nodes_all <= nodes_none,
            "{label}: nodes_all={nodes_all} > nodes_none={nodes_none}"
        );
        let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
        let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
        let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
        let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
        let info = core_all.heap.terms.get(target);
        assert_eq!(info.size(), want_size, "{label} size");
        assert_eq!(info.uses_far(), want_far, "{label} uses_far");
        let slots_before_all = core_all.heap.size();
        let slots_before_none = core_none.heap.size();
        let val_all = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{label} all: {e:?}"))?;
        let val_none = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{label} none: {e:?}"))?;
        assert!(
            val_tree_eq(&core_all, val_all, &core_none, val_none),
            "{label} value mismatch"
        );
        assert_eq!(
            core_all.heap.size().saturating_sub(slots_before_all),
            core_none.heap.size().saturating_sub(slots_before_none),
            "{label} allocated extra heap slot under ALL"
        );
        let steps_before = core_all.steps;
        let hit_val = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{label} hit: {e:?}"))?;
        assert_eq!(hit_val, val_all);
        if want_size > 8 {
            assert!(
                core_all.steps.saturating_sub(steps_before) <= 1,
                "{label} expected memo hit on second eval"
            );
        }
    }
    Ok(())
}

fn check_deep_far_var_proj_depth(depth: usize) -> Made<u64> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let mut p_cur = v31;
    let mut apps = Vec::with_capacity(depth);
    for _ in 0..depth {
        p_cur = push_node(&mut tables, ExportNode::Proj(struct_name, 0, p_cur))?;
        let a_i = push_node(&mut tables, ExportNode::App(p_cur, v0))?;
        apps.push(a_i);
    }
    let mut chain = f;
    for &a_i in &apps {
        chain = push_node(&mut tables, ExportNode::App(chain, a_i))?;
    }
    for &a_i in apps.iter().rev() {
        chain = push_node(&mut tables, ExportNode::App(chain, a_i))?;
    }
    let root_term = term_of(&tables, chain)?;
    let tip_term = term_of(&tables, *apps.last().ok_or("tip")?)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core_all = make_core(&tables, &library, limits, Switches::ALL);
    let mut core_none = make_core(&tables, &library, limits, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
    let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
    let tip_info = core_all.heap.terms.get(tip_term);
    assert!(tip_info.shared());
    assert!(tip_info.uses_far());
    let val_all = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("d={depth} all: {e:?}"))?;
    let steps_all = core_all.steps;
    let tip_first = core_all
        .eval(tip_term, &scope_all)
        .map_err(|e| format!("d={depth} tip first: {e:?}"))?;
    let steps_before_hit = core_all.steps;
    let hit_val = core_all
        .eval(tip_term, &scope_all)
        .map_err(|e| format!("d={depth} hit: {e:?}"))?;
    let hit_steps = core_all.steps.saturating_sub(steps_before_hit);
    assert_eq!(hit_val, tip_first);
    assert!(
        hit_steps <= 1,
        "d={depth} expected memo hit on tip, took {hit_steps} steps"
    );
    let _ = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("d={depth} repeat: {e:?}"))?;
    let val_none = core_none
        .eval(root_term, &scope_none)
        .map_err(|e| format!("d={depth} none: {e:?}"))?;
    assert!(
        val_tree_eq(&core_all, val_all, &core_none, val_none),
        "d={depth} value mismatch"
    );
    assert!(
        steps_all <= core_none.steps,
        "d={depth} steps_all={steps_all} > steps_none={}",
        core_none.steps
    );
    let tip_none = core_none
        .eval(tip_term, &scope_none)
        .map_err(|e| format!("d={depth} tip none: {e:?}"))?;
    assert!(
        val_tree_eq(&core_all, hit_val, &core_none, tip_none),
        "d={depth} tip mismatch"
    );
    let nodes_eval = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        c.eval(root_term, &scope)
    };
    let nodes_all = min_nodes_for(&tables, &library, limits, Switches::ALL, nodes_eval)?;
    let nodes_none = min_nodes_for(&tables, &library, limits, Switches::NONE, nodes_eval)?;
    assert!(
        nodes_all <= nodes_none,
        "d={depth} nodes_all={nodes_all} > nodes_none={nodes_none}"
    );
    Ok(steps_all)
}

#[test]
fn deep_far_var_proj_spine_scales_linearly_and_preserves_parity() -> Made<()> {
    let s800 = check_deep_far_var_proj_depth(800)?;
    let s1600 = check_deep_far_var_proj_depth(1600)?;
    let s3200 = check_deep_far_var_proj_depth(3200)?;
    assert!(
        s1600 < s800.saturating_mul(3) && s3200 < s1600.saturating_mul(3),
        "expected linear scaling: s800={s800} s1600={s1600} s3200={s3200}"
    );
    Ok(())
}

fn build_fits_mixed_cases(
    tables: &mut Tables,
    comb: NameId,
    struct_name: NameId,
    prop: ExportId,
) -> Made<[(&'static str, TermId); 7]> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let c_head = push_node(tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(tables, ExportNode::BVar(0))?;
    let v1 = push_node(tables, ExportNode::BVar(1))?;
    let p9_v0 = *pure_proj_spine(tables, struct_name, v0, 9)?
        .last()
        .ok_or("p9_v0")?;
    let p7_v0 = *pure_proj_spine(tables, struct_name, v0, 7)?
        .last()
        .ok_or("p7_v0")?;
    let p6_v0 = *pure_proj_spine(tables, struct_name, v0, 6)?
        .last()
        .ok_or("p6_v0")?;
    let inner_app = push_node(tables, ExportNode::App(v1, p6_v0))?;
    let p5_inner = *pure_proj_spine(tables, struct_name, inner_app, 5)?
        .last()
        .ok_or("p5_inner")?;
    let p8_v0 = *pure_proj_spine(tables, struct_name, v0, 8)?
        .last()
        .ok_or("p8_v0")?;
    let deep_mixed = push_node(tables, ExportNode::App(p5_inner, p8_v0))?;
    let lam_p9 = push_node(tables, ExportNode::Lam(v0, p9_v0))?;
    let pi_p9 = push_node(tables, ExportNode::Forall(v0, p9_v0))?;
    let (big_mixed, _) = push_mixed_big_term(tables, v0, v1, p7_v0)?;
    let closed_p9 = *pure_proj_spine(tables, struct_name, c_head, 9)?
        .last()
        .ok_or("closed_p9")?;
    let closed_app_fit = push_node(tables, ExportNode::App(closed_p9, prop))?;
    let closed_app_big = {
        let mut cur = c_head;
        for _ in 0..5 {
            cur = push_node(tables, ExportNode::App(cur, prop))?;
        }
        push_node(tables, ExportNode::Proj(struct_name, 0, cur))?
    };
    Ok([
        ("proj9", term_of(tables, p9_v0)?),
        ("deep_mixed", term_of(tables, deep_mixed)?),
        ("lam_p9", term_of(tables, lam_p9)?),
        ("pi_p9", term_of(tables, pi_p9)?),
        ("big_mixed", term_of(tables, big_mixed)?),
        ("closed_app_fit", term_of(tables, closed_app_fit)?),
        ("closed_app_big", term_of(tables, closed_app_big)?),
    ])
}

fn make_fits_mixed_actual(
    core: &mut Core<'_>,
    scope: &Scope,
    wanted: TermId,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
    kind: u8,
) -> Made<Val> {
    let local0 = core.heap.peek(scope, 0);
    let local1 = core.heap.peek(scope, 1);
    match kind {
        0 => Ok(local0),
        1 => core.eval(prop_term, scope).map_err(|e| format!("{e:?}")),
        2 => core
            .eval(wanted, scope)
            .or(Ok(local0))
            .map_err(|e: String| e),
        3 => build_proj_chain(core, local0, struct_name, other_name, 9, None, Some(3))
            .map_err(|e| format!("{e:?}")),
        _ => {
            let proj9_bad =
                build_proj_chain(core, local0, struct_name, other_name, 9, None, Some(3))
                    .map_err(|e| format!("{e:?}"))?;
            core.heap
                .apply(local1, &[proj9_bad])
                .map_err(|e| format!("{e:?}"))
        }
    }
}

fn check_fits_mixed_case(
    tables: &Tables,
    library: &Library,
    label: &str,
    wanted: TermId,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
) -> Made<()> {
    use super::super::constant::{
        FIT_SIZE, fits_mixed_entry_for_test, fits_mixed_guarded_for_test,
    };

    for fit_size in [1_u32, 3, 5, 8, FIT_SIZE] {
        for kind in 0_u8..5 {
            let mut c_guard = make_core(tables, library, LIMITS, Switches::ALL);
            let mut c_entry = make_core(tables, library, LIMITS, Switches::ALL);
            let s_guard = wrapped_scope(&mut c_guard, prop_term, 2)?;
            let s_entry = wrapped_scope(&mut c_entry, prop_term, 2)?;
            if label.starts_with("closed_") {
                let v_g = c_guard
                    .eval(wanted, &s_guard)
                    .map_err(|e| format!("{label} cache g: {e:?}"))?;
                let v_e = c_entry
                    .eval(wanted, &s_entry)
                    .map_err(|e| format!("{label} cache e: {e:?}"))?;
                assert_eq!(v_g, v_e);
            }
            let actual_g = make_fits_mixed_actual(
                &mut c_guard,
                &s_guard,
                wanted,
                prop_term,
                struct_name,
                other_name,
                kind,
            )?;
            let actual_e = make_fits_mixed_actual(
                &mut c_entry,
                &s_entry,
                wanted,
                prop_term,
                struct_name,
                other_name,
                kind,
            )?;
            assert_eq!(actual_g, actual_e, "{label} kind={kind} actual mismatch");
            let guarded =
                fits_mixed_guarded_for_test(&mut c_guard, wanted, &s_guard, actual_g, fit_size);
            let direct =
                fits_mixed_entry_for_test(&mut c_entry, wanted, &s_entry, actual_e, fit_size);
            assert_eq!(
                guarded, direct,
                "{label} fit_size={fit_size} kind={kind}: guarded={guarded:?} direct={direct:?}"
            );
        }
    }
    let tight = Limits {
        max_steps: 0,
        max_depth: 1,
        max_nodes: 8,
    };
    let mut c_tight_g = make_core(tables, library, LIMITS, Switches::ALL);
    let mut c_tight_e = make_core(tables, library, LIMITS, Switches::ALL);
    let s_g = wrapped_scope(&mut c_tight_g, prop_term, 2)?;
    let s_e = wrapped_scope(&mut c_tight_e, prop_term, 2)?;
    c_tight_g.limits = tight;
    c_tight_e.limits = tight;
    let a_g = c_tight_g.heap.peek(&s_g, 0);
    let a_e = c_tight_e.heap.peek(&s_e, 0);
    let g = fits_mixed_guarded_for_test(&mut c_tight_g, wanted, &s_g, a_g, FIT_SIZE);
    let e = fits_mixed_entry_for_test(&mut c_tight_e, wanted, &s_e, a_e, FIT_SIZE);
    assert_eq!(g, e, "{label} tight limits mismatch");
    Ok(())
}

#[test]
fn fits_mixed_guarded_matches_fits_mixed_entry_differentially() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let prop_term = term_of(&tables, prop)?;
    let cases = build_fits_mixed_cases(&mut tables, comb, struct_name, prop)?;
    for (label, wanted) in cases {
        check_fits_mixed_case(
            &tables,
            &library,
            label,
            wanted,
            prop_term,
            struct_name,
            other_name,
        )?;
    }
    Ok(())
}

fn check_app_proj_oversized_arg_visits(depth: usize) -> Made<()> {
    use super::super::constant::{
        FIT_SIZE, expect_val_entry, fits_mixed_guarded_for_test, proj_probe,
    };

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let proj_d = *pure_proj_spine(&mut tables, struct_name, v0, depth)?
        .last()
        .ok_or("proj_d")?;
    let mut oversized_x = v1;
    for _ in 0..usize::try_from(FIT_SIZE).unwrap_or(9) {
        oversized_x = push_node(&mut tables, ExportNode::App(oversized_x, v1))?;
    }
    let wanted_id = push_node(&mut tables, ExportNode::App(proj_d, oversized_x))?;
    let wanted = term_of(&tables, wanted_id)?;
    let oversized_term = term_of(&tables, oversized_x)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core = make_core(&tables, &library, limits, Switches::ALL);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let warmed = core
        .eval(wanted, &scope)
        .map_err(|e| format!("d={depth} warm: {e:?}"))?;
    let arg_val = core
        .eval(oversized_term, &scope)
        .map_err(|e| format!("d={depth} arg: {e:?}"))?;
    let local0 = core.heap.peek(&scope, 0);
    let local1 = core.heap.peek(&scope, 1);
    let mismatch_arg = core
        .heap
        .apply(local1, &[local0])
        .map_err(|e| format!("d={depth} mismatch: {e:?}"))?;
    let match_arg = core
        .heap
        .apply(local1, &[arg_val])
        .map_err(|e| format!("d={depth} match_arg: {e:?}"))?;

    for (label, actual) in [
        ("warmed", warmed),
        ("mismatch_arg", mismatch_arg),
        ("match_arg", match_arg),
    ] {
        let (guarded_res, guarded_visits) = proj_probe::with(|| {
            fits_mixed_guarded_for_test(&mut core, wanted, &scope, actual, FIT_SIZE)
        });
        assert_eq!(guarded_res, Ok(false), "d={depth} {label} guarded");
        assert_eq!(guarded_visits, 0, "d={depth} {label} guarded proj visits");
    }

    let (expect_res, expect_visits) = proj_probe::with(|| -> Res<()> {
        for _ in 0..depth {
            expect_val_entry(&mut core, warmed, wanted, &scope, FIT_SIZE)?;
        }
        Ok(())
    });
    assert_eq!(expect_res, Ok(()), "d={depth} expect_val_entry");
    assert_eq!(expect_visits, 0, "d={depth} expect_val_entry proj visits");
    Ok(())
}

fn check_app_proj_small_arg_bounded_visits(depth: usize) -> Made<()> {
    use super::super::constant::{
        FIT_PRECHECK_VISITS, FIT_SIZE, fits_mixed_guarded_for_test, proj_probe,
    };

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let proj_d = *pure_proj_spine(&mut tables, struct_name, v0, depth)?
        .last()
        .ok_or("proj_d")?;
    let wanted_id = push_node(&mut tables, ExportNode::App(proj_d, v1))?;
    let wanted = term_of(&tables, wanted_id)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core = make_core(&tables, &library, limits, Switches::ALL);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let local0 = core.heap.peek(&scope, 0);
    let local1 = core.heap.peek(&scope, 1);
    let mismatch = core
        .heap
        .apply(local1, &[local0])
        .map_err(|e| format!("d={depth} mismatch: {e:?}"))?;
    let cap = depth.saturating_mul(usize::try_from(FIT_PRECHECK_VISITS).unwrap_or(18));
    let (res, visits) = proj_probe::with(|| -> Res<bool> {
        let mut any = false;
        for _ in 0..depth {
            any |= fits_mixed_guarded_for_test(&mut core, wanted, &scope, mismatch, FIT_SIZE)?;
        }
        Ok(any)
    });
    assert_eq!(res, Ok(false), "d={depth} small_arg");
    assert!(
        visits <= cap,
        "d={depth} small_arg proj visits {visits} > {cap}"
    );
    Ok(())
}

#[test]
fn expect_val_entry_app_proj_spine_oversized_arg_does_not_scan_projections() -> Made<()> {
    for depth in [800_usize, 1600, 3200] {
        check_app_proj_oversized_arg_visits(depth)?;
        check_app_proj_small_arg_bounded_visits(depth)?;
    }
    Ok(())
}
