use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::Checker;
use super::super::super::Entry;
use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::table::{pair, split};
use super::super::super::tables::Tables;
use super::{MEMO_LIMIT, build_library, check_tight_resources, make_root};
use crate::env::ReducibilityHint;
use crate::expr::ExportNode;
use crate::level::{Level, LevelId};
use crate::limits::{Limits, MAX_LEVEL_HEIGHT};
use crate::policy::AxiomPolicy;

#[test]
fn level_at_boundary_and_error_parity() -> Made<()> {
    let max_h_limits = Limits {
        max_steps: LIMITS.max_steps,
        max_depth: MAX_LEVEL_HEIGHT,
        max_nodes: LIMITS.max_nodes,
    };
    let mut tables = Tables::new(max_h_limits, max_h_limits.max_nodes);
    let u = tables.intern_name("u").ok_or("u")?;
    let v = tables.intern_name("v").ok_or("v")?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let pv = tables.push_level(Level::Param(v)).ok_or("pv")?;
    let mut deep = pu;
    for _ in 0..MAX_LEVEL_HEIGHT {
        deep = tables.push_level(Level::Succ(deep)).ok_or("deep")?;
    }
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let bad = LevelId(u32::MAX);
    let pair_max = tables.push_level(Level::Max(pu, pv)).ok_or("pair_max")?;
    let pair_guarded = tables
        .push_level(Level::IMax(pu, pv))
        .ok_or("pair_guarded")?;
    let bad_arg_succ = tables.push_level(Level::Succ(pu)).ok_or("bad_arg_succ")?;
    let param_sets = vec![vec![u, v], vec![u], Vec::new(), vec![u, u]];
    let library = build_library(&param_sets).map_err(|e| format!("{e:?}"))?;

    let cases: Vec<(usize, Vec<LevelId>, Vec<LevelId>)> = vec![
        (0, vec![one], vec![zero, pu, pv, bad, pair_max]),
        (0, vec![one, pv, one], vec![zero, pu, pv, bad, pair_max]),
        (0, vec![one, zero], vec![deep, bad, pu, pv, pair_max]),
        (
            0,
            vec![bad, zero],
            vec![pu, pv, bad_arg_succ, pair_max, pair_guarded],
        ),
        (2, Vec::new(), vec![zero, pu, bad]),
        (3, vec![one, zero], vec![pu, pv, bad_arg_succ, pair_max]),
    ];
    for (set_idx, args, levels) in cases {
        let params = param_sets.get(set_idx).ok_or("set_idx")?;
        let mut core_all = Core::new(&tables, &library, max_h_limits, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, max_h_limits, Switches::NONE, true, None);
        let (r_all, _) = make_root(&mut core_all, params, &args).map_err(|e| format!("{e:?}"))?;
        let (r_none, _) = make_root(&mut core_none, params, &args).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core_all.level_at(bad, 0), Ok(bad));
        assert_eq!(core_none.level_at(bad, 0), Ok(bad));
        let mut ref_arena = tables.levels.clone();
        for lvl in levels {
            let got_all = core_all.level_at(lvl, r_all);
            let got_none = core_none.level_at(lvl, r_none);
            assert_eq!(got_all, got_none, "set={set_idx} args={args:?} lvl={lvl:?}");
            let got_ref = ref_arena
                .subst_params(lvl, params, &args)
                .ok_or_else(|| Code::from(Fail::Nodes));
            assert_eq!(
                got_all, got_ref,
                "ref set={set_idx} args={args:?} lvl={lvl:?}"
            );
        }
    }

    let mix = tables.push_level(Level::Max(pu, pv)).ok_or("mix")?;
    let imix = tables.push_level(Level::IMax(mix, pv)).ok_or("imix")?;
    let params = param_sets.first().ok_or("params")?;
    check_tight_resources(&tables, &library, params, one, imix)
}

#[test]
fn shared_dag_memo_eviction_and_sublevel_caching() -> Made<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let u = tables.intern_name("u").ok_or("u")?;
    let v = tables.intern_name("v").ok_or("v")?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let pv = tables.push_level(Level::Param(v)).ok_or("pv")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let mut chain = vec![pu, pv];
    let mut prev_layer = vec![pu, pv, one, two];
    for layer in 0..128_usize {
        let mut cur_layer = Vec::with_capacity(4);
        for col in 0..4_usize {
            let a = *prev_layer.get(col & 3).ok_or("a")?;
            let b = *prev_layer.get(col.saturating_add(1) & 3).ok_or("b")?;
            let node = match layer.saturating_add(col) & 1 {
                0 => Level::Max(a, b),
                _ => Level::IMax(a, b),
            };
            let lvl = tables.push_level(node).ok_or("node")?;
            cur_layer.push(lvl);
            chain.push(lvl);
        }
        prev_layer = cur_layer;
    }
    let last_layer = prev_layer;
    let top_l = tables
        .push_level(Level::Max(
            *last_layer.first().ok_or("l0")?,
            *last_layer.get(1).ok_or("l1")?,
        ))
        .ok_or("top_l")?;
    let top_r = tables
        .push_level(Level::Max(
            *last_layer.get(2).ok_or("l2")?,
            *last_layer.get(3).ok_or("l3")?,
        ))
        .ok_or("top_r")?;
    let top = tables.push_level(Level::Max(top_l, top_r)).ok_or("top")?;
    chain.extend([top_l, top_r, top]);
    let library = build_library(&[vec![u, v]]).map_err(|e| format!("{e:?}"))?;
    let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
    let (r1, _) = make_root(&mut core_all, &[u, v], &[one, two]).map_err(|e| format!("{e:?}"))?;
    let (r1n, _) = make_root(&mut core_none, &[u, v], &[one, two]).map_err(|e| format!("{e:?}"))?;
    let (r2, _) = make_root(&mut core_all, &[u, v], &[two, zero]).map_err(|e| format!("{e:?}"))?;
    let (r2n, _) =
        make_root(&mut core_none, &[u, v], &[two, zero]).map_err(|e| format!("{e:?}"))?;
    let sentinel = u32::MAX.wrapping_sub(1);
    let fill = MEMO_LIMIT.saturating_sub(8);
    for idx in 1..=u32::try_from(fill).unwrap_or(u32::MAX) {
        core_all.caches.levels.set(pair(idx, sentinel), pair(0, 0));
    }
    let got_r1 = core_all.level_at(top, r1);
    let exp_r1 = core_none.level_at(top, r1n);
    assert_eq!(got_r1, exp_r1);
    for &sub in &chain {
        let entry = core_all
            .caches
            .levels
            .get(pair(sub.0, r1))
            .ok_or("sublevel missing from cache")?;
        let exp = core_none.level_at(sub, r1n).map_err(|e| format!("{e:?}"))?;
        assert_eq!(LevelId(split(entry).1), exp);
    }
    let got_r2 = core_all.level_at(top, r2);
    let exp_r2 = core_none.level_at(top, r2n);
    assert_eq!(got_r2, exp_r2);
    assert_eq!(core_all.level_at(top, r1), exp_r1);
    Ok(())
}

fn build_checker_dag(tables: &mut Tables, base: &[LevelId], layers: usize) -> Made<Vec<LevelId>> {
    let mut all_levels = Vec::with_capacity(layers.saturating_mul(4));
    let mut prev_layer = base.to_vec();
    for layer in 0..layers {
        let mut cur_layer = Vec::with_capacity(4);
        for col in 0..4_usize {
            let a = *prev_layer.get(col & 3).ok_or("a")?;
            let b = *prev_layer.get(col.saturating_add(1) & 3).ok_or("b")?;
            let node = if layer.saturating_add(col) & 1 == 0 {
                Level::Max(a, b)
            } else {
                Level::IMax(a, b)
            };
            let lvl = tables.push_level(node).ok_or("lvl")?;
            cur_layer.push(lvl);
            all_levels.push(lvl);
        }
        prev_layer = cur_layer;
    }
    Ok(all_levels)
}

#[test]
fn checker_shared_universe_dag_matches_switches_none() -> Made<()> {
    let mut outcomes = Vec::new();
    for switches in [Switches::ALL, Switches::NONE] {
        let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let u = tables.intern_name("u").ok_or("u")?;
        let v = tables.intern_name("v").ok_or("v")?;
        let poly_name = tables.intern_name("poly").ok_or("poly")?;
        let use_name = tables.intern_name("use_poly").ok_or("use_poly")?;
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
        let pv = tables.push_level(Level::Param(v)).ok_or("pv")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
        let poly_levels = build_checker_dag(&mut tables, &[pu, pv, one, two], 32)?;
        let use_levels = build_checker_dag(&mut tables, &[pv, pu, one, two], 32)?;
        let sort0 = tables.push_export(ExportNode::Sort(zero)).ok_or("s0")?;
        let bvar0 = tables.push_export(ExportNode::BVar(0)).ok_or("bv0")?;
        let mut poly_ty = tables
            .push_export(ExportNode::Forall(sort0, sort0))
            .ok_or("end_ty")?;
        let mut poly_val = tables
            .push_export(ExportNode::Lam(sort0, bvar0))
            .ok_or("end_val")?;
        for &lvl in poly_levels.iter().rev() {
            let dom = tables.push_export(ExportNode::Sort(lvl)).ok_or("dom")?;
            poly_ty = tables
                .push_export(ExportNode::Forall(dom, poly_ty))
                .ok_or("pi")?;
            poly_val = tables
                .push_export(ExportNode::Lam(dom, poly_val))
                .ok_or("lam")?;
        }
        let args = tables.intern_levels(&[pv, pu]).ok_or("args")?;
        let inst_poly = tables
            .push_export(ExportNode::Const(poly_name, args))
            .ok_or("inst")?;
        let mut use_ty = tables
            .push_export(ExportNode::Forall(sort0, sort0))
            .ok_or("end_ty2")?;
        for &lvl in use_levels.iter().rev() {
            let dom = tables.push_export(ExportNode::Sort(lvl)).ok_or("dom")?;
            use_ty = tables
                .push_export(ExportNode::Forall(dom, use_ty))
                .ok_or("pi")?;
        }
        let policy = AxiomPolicy::custom(core::iter::empty::<String>());
        let mut checker = Checker::new(&mut tables, policy, LIMITS, switches, true)
            .map_err(|e| format!("{e:?}"))?;
        let poly_entry = Entry {
            name: poly_name,
            params: &[u, v],
            ty: poly_ty,
            value: poly_val,
            hints: Some(ReducibilityHint::Regular(0)),
        };
        checker
            .admit_entry(&mut tables, &poly_entry)
            .map_err(|e| format!("{e:?}"))?;
        let use_entry = Entry {
            name: use_name,
            params: &[u, v],
            ty: use_ty,
            value: inst_poly,
            hints: Some(ReducibilityHint::Regular(0)),
        };
        let res = checker.admit_entry(&mut tables, &use_entry);
        assert!(res.is_ok(), "{res:?}");
        outcomes.push(res.is_ok());
    }
    assert_eq!(outcomes.first(), outcomes.get(1));
    Ok(())
}
