use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::TermId;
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
    while let Some((x, y)) = stack.pop() {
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
                left.heap.extend_args(x, &mut xs);
                right.heap.extend_args(y, &mut ys);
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
        scope = core.heap.bind(&scope, local)?;
    }
    core.eval(target, &scope)
}

#[test]
fn distinct_far_and_wide_contexts_and_roots_never_alias_in_let_or_proj() -> Made<()> {
    for is_proj in [false, true] {
        for (free_count, far_var, flip_idx) in [(1, Some(31), 0), (1, Some(64), 0), (16, None, 0)] {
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
        for (free_count, far_var) in [(1, Some(31)), (1, Some(64)), (16, None)] {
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
                        ca.caches.recall.soft_far.buf.len()
                    ),
                    (d0, a0, v0, 0)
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
            assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
            core.heap.clear();
            let err = core.eval(term, &stale_scope);
            assert_eq!(err, Err(Code::from(Fail::Invalid)));
            assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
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
        for (far, memo) in [(16_383_u32, true), (16_384, false), (20_000, false)] {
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
                let ty = core
                    .eval(prop_term, &Scope::empty())
                    .map_err(|e| format!("{e:?}"))?;
                let scope = bind_locals(&mut core, far.saturating_add(1), ty)
                    .map_err(|e| format!("{e:?}"))?;
                let (v1, v2, steps) =
                    eval_twice(&mut core, term, &scope).map_err(|e| format!("{e:?}"))?;
                assert_eq!(v1, v2);
                let held = core.caches.recall.soft_far.held();
                assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
                runs.push((v1, steps, core.heap.size(), held));
            }
            let (Some(&(va, sa, ha, held_all)), Some(&(vn, sn, hn, held_none))) =
                (runs.first(), runs.get(1))
            else {
                return Err(String::from("runs"));
            };
            assert_eq!((va, ha, held_none), (vn, hn, 0), "far={far} proj={is_proj}");
            assert!(sa <= sn, "far={far} proj={is_proj} all={sa} none={sn}");
            assert_eq!(held_all > 0, memo, "far={far} proj={is_proj}");
            if memo {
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

fn far_store(
    recall: &mut super::super::recall::Recall,
    key: &[u32],
    hash: u32,
    value: Val,
    pending: bool,
) {
    let base = recall.soft_far.buf.len();
    recall.soft_far.buf.extend_from_slice(key);
    let end = recall.soft_far.buf.len();
    super::shared::store_far(&mut recall.soft_far, (base, end), hash, value, pending);
    recall.soft_far.buf.truncate(base);
}

struct FarModel {
    keys: Vec<(Vec<u32>, u32)>,
    kept: alloc::collections::BTreeMap<usize, u32>,
    pending: alloc::collections::BTreeMap<usize, u32>,
}

impl FarModel {
    fn check(&self, recall: &super::super::recall::Recall, guarded: &[(usize, u32)]) {
        let far = &recall.soft_far;
        for (at, (key, hash)) in self.keys.iter().enumerate() {
            let got = far.find(key, *hash);
            if got == Val::NONE {
                continue;
            }
            let want = self.kept.get(&at).or_else(|| self.pending.get(&at));
            assert_eq!(Some(&got.0), want, "lossy far hit key={at}");
        }
        for &(at, value) in guarded {
            let Some((key, hash)) = self.keys.get(at) else {
                continue;
            };
            assert_eq!(
                far.find(key, *hash),
                Val(value),
                "committed far key {at} evicted"
            );
        }
        assert_eq!(far.len, far.held());
        assert!(far.slots.len() <= super::super::recall::FAR_CAP);
        assert!(far.words.len() <= super::super::recall::FAR_WORDS_CAP);
    }
}

#[test]
fn soft_far_matches_an_exact_model_across_pending_rollback_growth_and_clear() {
    use super::super::recall::{FAR_BUF_KEPT, FAR_WORDS_KEPT, Recall};

    let lens = [2_usize, 3, 34, 483, 484, 1_026, 4_096, 16_386];
    let mut keys = Vec::new();
    for id in 1_u32..=600 {
        let pick = usize::try_from(id).unwrap_or(0).wrapping_mul(7) % lens.len();
        let len = lens.get(pick).copied().unwrap_or(2);
        let len = if id % 5 == 0 { 3 } else { len };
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
    let mut model = FarModel {
        keys,
        kept: alloc::collections::BTreeMap::new(),
        pending: alloc::collections::BTreeMap::new(),
    };
    let mut recall = Recall::new();
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state >> 32).unwrap_or(0)
    };
    let total = model.keys.len();
    for round in 0_u32..6 {
        for step in 0_u32..900 {
            let at = usize::try_from(next()).unwrap_or(0) % total;
            let Some((key, hash)) = model.keys.get(at).cloned() else {
                continue;
            };
            let value = round
                .wrapping_mul(10_000)
                .wrapping_add(step)
                .wrapping_add(1);
            far_store(&mut recall, &key, hash, Val(value), false);
            let found = recall.soft_far.find(&key, hash);
            model.kept.retain(|&k, _| {
                model
                    .keys
                    .get(k)
                    .is_some_and(|(kk, kh)| recall.soft_far.find(kk, *kh) != Val::NONE)
            });
            if found != Val::NONE {
                assert_eq!(found, Val(value));
                model.kept.insert(at, value);
            }
            if step % 150 == 149 {
                let guarded: Vec<(usize, u32)> = model.kept.iter().map(|(&k, &v)| (k, v)).collect();
                model.check(&recall, &guarded);
                for inner in 0_u32..120 {
                    let at = usize::try_from(next()).unwrap_or(0) % total;
                    let Some((key, hash)) = model.keys.get(at).cloned() else {
                        continue;
                    };
                    let value = 900_000_u32.wrapping_add(inner).wrapping_add(round);
                    far_store(&mut recall, &key, hash, Val(value), true);
                    if !model.kept.contains_key(&at) {
                        model.pending.insert(at, value);
                    }
                    model.check(&recall, &guarded);
                }
                recall.forget_noted();
                model.pending.clear();
                assert_eq!(recall.soft_far.held_pending(), 0);
                assert_eq!(recall.soft_far.noted.len(), 0);
                model.check(&recall, &guarded);
            }
        }
        model.check(&recall, &[]);
        if round % 2 == 1 {
            recall.clear();
            model.kept.clear();
            assert_eq!(recall.held(), 0);
            for (key, hash) in &model.keys {
                assert_eq!(recall.soft_far.find(key, *hash), Val::NONE);
            }
            assert!(recall.soft_far.words.capacity() <= FAR_WORDS_KEPT);
            assert!(recall.soft_far.buf.capacity() <= FAR_BUF_KEPT);
        }
    }
}
