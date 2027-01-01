mod boundary_and_memo_test;

use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random};
use super::super::state::{Core, Switches};
use super::super::table::pair;
use super::super::tables::Tables;
use crate::level::{Level, LevelArena, LevelId, NameId};
use crate::limits::Limits;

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
