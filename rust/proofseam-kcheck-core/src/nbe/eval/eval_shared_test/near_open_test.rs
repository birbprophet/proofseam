use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::Scope;
use super::{
    VALUE_ONLY, WideSpec, bind_locals, build_let_dag, build_proj_dag, build_wide_let_dag,
    eval_twice, make_core, min_limit, push_node, setup_base, term_of, val_tree_eq,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::limits::Limits;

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
