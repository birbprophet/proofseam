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
            (Cell::App { .. }, Cell::App { .. }) => {
                let (xs, ys) = (left.heap.args(x), right.heap.args(y));
                if xs.len() != ys.len() {
                    return false;
                }
                stack.push((left.heap.head(x), right.heap.head(y)));
                for (&ax, &ay) in xs.iter().zip(ys) {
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

fn run_checker_round(is_proj: bool, switches: Switches) -> Made<[ErrKind; 2]> {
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
    let ok_res = checker.admit_entry(
        &mut fx.tables,
        &Entry {
            name: fx.ok_name,
            params: &[],
            ty: fx.ok_ty,
            value: fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        ok_res.is_ok(),
        "is_proj={is_proj} switches={switches:?} err={ok_res:?}"
    );
    let bad_conv_res = checker.admit_entry(
        &mut fx.tables,
        &Entry {
            name: fx.bad_conv_name,
            params: &[],
            ty: fx.bad_conv_ty,
            value: fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    let bad_ty_res = checker.admit_entry(
        &mut fx.tables,
        &Entry {
            name: fx.bad_ty_name,
            params: &[],
            ty: fx.bad_ty,
            value: fx.lhs_lam,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        bad_conv_res.is_err(),
        "is_proj={is_proj} switches={switches:?}"
    );
    assert!(
        bad_ty_res.is_err(),
        "is_proj={is_proj} switches={switches:?}"
    );
    Ok([
        bad_conv_res.as_ref().err().map(core::mem::discriminant),
        bad_ty_res.as_ref().err().map(core::mem::discriminant),
    ])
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
