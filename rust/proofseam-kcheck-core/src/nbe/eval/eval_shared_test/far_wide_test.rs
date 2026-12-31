use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Scope, Val};
use super::helpers_test::build_pure_wide_dag;
use super::{
    VALUE_ONLY, WideSpec, bind_locals, build_let_dag, build_proj_dag, eval_twice, make_core,
    min_limit, push_node, setup_base, term_of, val_tree_eq,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};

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
fn shared_let_and_proj_dags_memoize_past_range_512_up_to_the_far_cap() -> Made<()> {
    for is_proj in [false, true] {
        for far in [511_u32, 512, 1023, 4095, 16_383] {
            check_far_scaling_case(1, Some(far), is_proj)?;
        }
    }
    Ok(())
}
