use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::Checker;
use super::super::Entry;
use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random};
use super::super::state::{Core, Switches};
use super::super::table::{pair, split};
use super::super::tables::Tables;
use crate::env::ReducibilityHint;
use crate::expr::ExportNode;
use crate::level::{Level, LevelArena, LevelId, NameId};
use crate::limits::{Limits, MAX_LEVEL_HEIGHT};
use crate::policy::AxiomPolicy;

const MEMO_LIMIT: usize = 1 << 17;

fn make_root(core: &mut Core<'_>, params: &[NameId], args: &[LevelId]) -> Res<(u32, u32)> {
    let param_id = core.library.params_id(params)?;
    let list_id = core.heap.terms.level_list(args)?;
    let root = core.root(param_id, list_id)?;
    Ok((root, list_id))
}

fn build_library(param_sets: &[Vec<NameId>]) -> Res<Library> {
    let mut library = Library::new(Vec::new());
    for names in param_sets {
        let _ = library.note_params(names)?;
    }
    Ok(library)
}

fn build_random_dag(
    rng: &mut Random,
    tables: &mut Tables,
    params: &[NameId],
    node_count: usize,
) -> Made<Vec<LevelId>> {
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let mut pool = vec![zero];
    for &name in params {
        pool.push(tables.push_level(Level::Param(name)).ok_or("param")?);
    }
    for _ in 0..node_count {
        let choice = rng.below(5);
        let next = match choice {
            0 => zero,
            1 => {
                let p = rng.pick(params)?;
                tables.push_level(Level::Param(p)).ok_or("param")?
            }
            2 => {
                let inner = rng.pick(&pool)?;
                tables.push_level(Level::Succ(inner)).unwrap_or(inner)
            }
            3 => {
                let a = rng.pick(&pool)?;
                let b = rng.pick(&pool)?;
                tables.push_level(Level::Max(a, b)).unwrap_or(a)
            }
            _ => {
                let a = rng.pick(&pool)?;
                let b = rng.pick(&pool)?;
                tables.push_level(Level::IMax(a, b)).unwrap_or(a)
            }
        };
        if !pool.contains(&next) {
            pool.push(next);
        }
    }
    Ok(pool)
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

fn intern_names(tables: &mut Tables, count: usize) -> Made<Vec<NameId>> {
    let mut names = Vec::with_capacity(count);
    for idx in 0..count {
        names.push(tables.intern_name(&format!("u{idx}")).ok_or("name")?);
    }
    Ok(names)
}

fn build_arg_sets(
    rng: &mut Random,
    tables: &mut Tables,
    pool: &[LevelId],
    param_sets: &[Vec<NameId>],
) -> Made<Vec<(usize, Vec<LevelId>)>> {
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let mut root_specs: Vec<(usize, Vec<LevelId>)> = Vec::new();
    if let Some(full) = param_sets.first() {
        let mut identity = Vec::with_capacity(full.len());
        for &p in full {
            identity.push(tables.push_level(Level::Param(p)).ok_or("param")?);
        }
        root_specs.push((0, identity));
    }
    for (set_idx, params) in param_sets.iter().enumerate() {
        for _ in 0..3 {
            let mut args = Vec::with_capacity(params.len());
            for _ in params {
                let pick = rng.pick(pool).unwrap_or(zero);
                args.push(pick);
            }
            root_specs.push((set_idx, args));
        }
    }
    Ok(root_specs)
}

fn check_single_seed(seed: u64) -> Made<()> {
    let mut rng = Random::new(seed);
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let all_names = intern_names(&mut tables, 6)?;
    let missing = tables.intern_name("missing_u").ok_or("missing")?;
    let mut dag_names = all_names.clone();
    dag_names.push(missing);
    let pool = build_random_dag(&mut rng, &mut tables, &dag_names, 64)?;
    let param_sets = vec![
        all_names.clone(),
        all_names.get(..3).unwrap_or(&[]).to_vec(),
        all_names
            .get(1..5)
            .unwrap_or(&[])
            .iter()
            .copied()
            .chain(all_names.get(1).copied())
            .collect(),
        Vec::new(),
    ];
    let library = build_library(&param_sets).map_err(|e| format!("{e:?}"))?;
    let root_specs = build_arg_sets(&mut rng, &mut tables, &pool, &param_sets)?;
    let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
    let mut ref_arena = tables.levels.clone();
    let mut roots = Vec::with_capacity(root_specs.len());
    for (set_idx, args) in &root_specs {
        let params = param_sets.get(*set_idx).ok_or("set_idx")?;
        let (r_all, _) = make_root(&mut core_all, params, args).map_err(|e| format!("{e:?}"))?;
        let (r_none, _) = make_root(&mut core_none, params, args).map_err(|e| format!("{e:?}"))?;
        assert_eq!(r_all, r_none);
        roots.push((r_all, params, args));
    }
    for (r, _, _) in &roots {
        assert_eq!(core_all.level_at(LevelId(0), 0), Ok(LevelId(0)));
        assert_eq!(core_none.level_at(LevelId(0), 0), Ok(LevelId(0)));
        let _ = r;
    }
    for &lvl in pool.iter().rev() {
        for &(root, params, args) in &roots {
            let got_all = core_all.level_at(lvl, root);
            let got_none = core_none.level_at(lvl, root);
            let got_ref = ref_arena.subst_params(lvl, params, args);
            assert_eq!(
                got_all, got_none,
                "seed={seed} root={root} lvl={lvl:?} switches mismatch"
            );
            assert_eq!(
                got_all.ok(),
                got_ref,
                "seed={seed} root={root} lvl={lvl:?} ref mismatch"
            );
            if let Ok(all_id) = got_all {
                assert!(
                    level_tree_eq(&core_all.levels, all_id, &ref_arena, got_ref.ok_or("ref")?),
                    "seed={seed} root={root} lvl={lvl:?} tree mismatch"
                );
                if root != 0 {
                    assert!(
                        core_all.caches.levels.get(pair(lvl.0, root)).is_some(),
                        "seed={seed} root={root} lvl={lvl:?} not cached"
                    );
                }
            }
        }
    }
    for &lvl in &pool {
        for &(root, params, args) in roots.iter().rev() {
            let again = core_all.level_at(lvl, root);
            let expected = core_none.level_at(lvl, root);
            assert_eq!(again, expected, "cross-root recheck seed={seed}");
            let got_ref = ref_arena.subst_params(lvl, params, args);
            assert_eq!(again.ok(), got_ref);
            if let Ok(all_id) = again {
                assert!(level_tree_eq(
                    &core_all.levels,
                    all_id,
                    &ref_arena,
                    got_ref.ok_or("ref")?
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn random_shared_level_dags_match_switches_none_and_reference() -> Made<()> {
    for seed in 1..=12_u64 {
        check_single_seed(seed)?;
    }
    Ok(())
}

fn check_tight_resources(
    tables: &Tables,
    library: &Library,
    params: &[NameId],
    one: LevelId,
    imix: LevelId,
) -> Made<()> {
    let too_few_steps = Limits {
        max_steps: 1,
        max_depth: LIMITS.max_depth,
        max_nodes: LIMITS.max_nodes,
    };
    let mut spent_all = Core::new(tables, library, too_few_steps, Switches::ALL, true, None);
    let mut spent_none = Core::new(tables, library, too_few_steps, Switches::NONE, true, None);
    let (step_root_all, _) =
        make_root(&mut spent_all, params, &[one, one]).map_err(|e| format!("{e:?}"))?;
    let (step_root_none, _) =
        make_root(&mut spent_none, params, &[one, one]).map_err(|e| format!("{e:?}"))?;
    assert_eq!(spent_all.level_at(imix, step_root_all), Err(Code::STEPS));
    assert_eq!(
        spent_all.level_at(imix, step_root_all),
        spent_none.level_at(imix, step_root_none)
    );
    assert!(
        spent_all
            .caches
            .levels
            .get(pair(imix.0, step_root_all))
            .is_none()
    );

    let tight_fuel = Limits {
        max_steps: 2,
        max_depth: LIMITS.max_depth,
        max_nodes: LIMITS.max_nodes,
    };
    let mut fuel_tables = Tables::new(tight_fuel, LIMITS.max_nodes);
    let fu = fuel_tables.intern_name("u").ok_or("fu")?;
    let fv = fuel_tables.intern_name("v").ok_or("fv")?;
    let fz = fuel_tables.push_level(Level::Zero).ok_or("fz")?;
    let fpu = fuel_tables.push_level(Level::Param(fu)).ok_or("fpu")?;
    let fpv = fuel_tables.push_level(Level::Param(fv)).ok_or("fpv")?;
    let f1 = fuel_tables.push_level(Level::Succ(fz)).ok_or("f1")?;
    let fuel_join = fuel_tables
        .push_level(Level::Max(fpu, fpv))
        .ok_or("fjoin")?;
    let fuel_target = fuel_tables
        .push_level(Level::IMax(fuel_join, fpv))
        .ok_or("ftarget")?;
    let f_lib = build_library(&[vec![fu, fv]]).map_err(|e| format!("{e:?}"))?;
    let mut fuel_all = Core::new(&fuel_tables, &f_lib, tight_fuel, Switches::ALL, true, None);
    let mut fuel_none = Core::new(&fuel_tables, &f_lib, tight_fuel, Switches::NONE, true, None);
    let (fuel_root_all, _) =
        make_root(&mut fuel_all, &[fu, fv], &[f1, fpv]).map_err(|e| format!("{e:?}"))?;
    let (fuel_root_none, _) =
        make_root(&mut fuel_none, &[fu, fv], &[f1, fpv]).map_err(|e| format!("{e:?}"))?;
    let first_all = fuel_all.level_at(fuel_target, fuel_root_all);
    let first_none = fuel_none.level_at(fuel_target, fuel_root_none);
    assert_eq!(first_all, Err(Code::from(Fail::Nodes)));
    assert_eq!(first_all, first_none);
    assert!(
        fuel_all
            .caches
            .levels
            .get(pair(fuel_target.0, fuel_root_all))
            .is_none()
    );

    let tight_nodes = Limits {
        max_steps: LIMITS.max_steps,
        max_depth: LIMITS.max_depth,
        max_nodes: 5,
    };
    let mut node_tables = Tables::new(tight_nodes, LIMITS.max_nodes);
    let nu = node_tables.intern_name("u").ok_or("nu")?;
    let nv = node_tables.intern_name("v").ok_or("nv")?;
    let nz = node_tables.push_level(Level::Zero).ok_or("nz")?;
    let npu = node_tables.push_level(Level::Param(nu)).ok_or("npu")?;
    let npv = node_tables.push_level(Level::Param(nv)).ok_or("npv")?;
    let n1 = node_tables.push_level(Level::Succ(nz)).ok_or("n1")?;
    let n_max = node_tables
        .push_level(Level::Max(npu, npv))
        .ok_or("n_max")?;
    let n_lib = build_library(&[vec![nu, nv]]).map_err(|e| format!("{e:?}"))?;
    let mut node_all = Core::new(&node_tables, &n_lib, tight_nodes, Switches::ALL, true, None);
    let mut node_none = Core::new(
        &node_tables,
        &n_lib,
        tight_nodes,
        Switches::NONE,
        true,
        None,
    );
    let (node_root_all, _) =
        make_root(&mut node_all, &[nu, nv], &[n1, npv]).map_err(|e| format!("{e:?}"))?;
    let (node_root_none, _) =
        make_root(&mut node_none, &[nu, nv], &[n1, npv]).map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        node_all.level_at(n_max, node_root_all),
        Err(Code::from(Fail::Nodes))
    );
    assert_eq!(
        node_all.level_at(n_max, node_root_all),
        node_none.level_at(n_max, node_root_none)
    );
    Ok(())
}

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
