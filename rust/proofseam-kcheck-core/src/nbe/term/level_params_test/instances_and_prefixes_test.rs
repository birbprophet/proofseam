use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::constant::Kind;
use super::super::super::decl::{self, Body, Header};
use super::super::super::fail::{Code, Fail};
use super::super::super::library::Library;
use super::super::super::state::{Core, Switches};
use super::super::super::table::index;
use super::super::super::tables::Tables;
use super::super::{Meta, TermId};
use super::{balanced_max, compare_walk};
use crate::expr::ExportNode;
use crate::level::{Level, LevelArena, NameId};
use crate::limits::Limits;

#[derive(Clone, Copy)]
enum Instance {
    Valid,
    Short,
    Unbound,
    Layered,
}

fn check_list(
    count: u32,
    limits: Limits,
    switches: Switches,
    instance: Instance,
) -> Result<(), Code> {
    let mut tables = Tables::new(limits, limits.max_nodes);
    let mut library = Library::new(Vec::new());
    let name = tables.intern_name("poly").ok_or(Fail::Nodes)?;
    let alias = tables.intern_name("alias").ok_or(Fail::Nodes)?;
    let mut params = Vec::new();
    let mut levels = Vec::new();
    for n in 0..count {
        let p = tables
            .intern_name(&alloc::format!("u{n}"))
            .ok_or(Fail::Nodes)?;
        params.push(p);
        levels.push(tables.push_level(Level::Param(p)).ok_or(Fail::Nodes)?);
    }
    let zero = tables.levels.zero();
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let sort = tables
        .push_export(ExportNode::Sort(one))
        .ok_or(Fail::Nodes)?;
    let ty = TermId(tables.resolve_export(sort).ok_or(Fail::Invalid)?.0);
    library.note_params(&params)?;
    let made = Core::new(&tables, &library, limits, switches, true, None)
        .draft()
        .made(&params, ty, Kind::Axiom)?;
    library.add(name, made)?;
    if matches!(instance, Instance::Layered) {
        let args = tables.intern_levels(&levels).ok_or(Fail::Nodes)?;
        tables
            .push_export(ExportNode::Const(name, args))
            .ok_or(Fail::Nodes)?;
    }
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    core.look_back(1);
    match instance {
        Instance::Valid => {}
        Instance::Short => {
            levels.pop();
        }
        Instance::Unbound => {
            params.pop();
        }
        Instance::Layered => {
            let u = *levels.first().ok_or(Fail::Invalid)?;
            core.con(name, &[u, u])?;
            core.con(name, &[u, zero])?;
            levels = vec![zero, u];
        }
    }
    let value = core.con(name, &levels)?;
    let header = Header {
        name: alias,
        params,
        ty,
    };
    decl::admit(&mut core, &header, Body::Opaque(value))
}

#[test]
fn fresh_checkers_accept_linear_payload_and_reject_invalid_instances() -> Result<(), Code> {
    for (switches, overhead) in [(Switches::ALL, 4), (Switches::NONE, 6)] {
        for count in [2_u32, 16, 256, 2048] {
            let limits = Limits {
                max_nodes: count.saturating_add(6),
                max_steps: u64::from(count).saturating_mul(3).saturating_add(overhead),
                max_depth: 2,
            };
            check_list(count, limits, switches, Instance::Valid)?;
            let smaller = Limits {
                max_nodes: limits.max_nodes.saturating_sub(1),
                ..limits
            };
            assert_eq!(
                check_list(count, smaller, switches, Instance::Valid),
                Err(Fail::Nodes.into())
            );
            let invalid = |case| check_list(count, limits, switches, case).map_err(|e| e.fail(0));
            assert!(matches!(invalid(Instance::Short), Err(Fail::Arity(..))));
            assert!(matches!(
                invalid(Instance::Unbound),
                Err(Fail::Undeclared(_))
            ));
        }
    }
    Ok(())
}

#[test]
fn layered_instances_preserve_each_budget_boundary() {
    for (switches, max_steps) in [(Switches::ALL, 10_u64), (Switches::NONE, 14)] {
        let run =
            |limits| check_list(2, limits, switches, Instance::Layered).map_err(|e| e.fail(0));
        let limits = Limits {
            max_steps,
            max_nodes: 15,
            max_depth: 2,
        };
        assert_eq!(run(limits), Ok(()), "{switches:?}");
        assert_eq!(
            run(Limits {
                max_nodes: 14,
                ..limits
            }),
            Err(Fail::Nodes)
        );
        assert_eq!(
            run(Limits {
                max_steps: max_steps.saturating_sub(1),
                ..limits
            }),
            Err(Fail::Steps)
        );
        assert_eq!(
            run(Limits {
                max_depth: 1,
                ..limits
            }),
            Err(Fail::Nodes)
        );
    }
}

#[test]
fn only_exact_source_prefixes_can_use_remaining_source_payload() -> Result<(), Code> {
    let mut arena = LevelArena::new();
    let mut levels = Vec::new();
    for i in [6, 2, 4, 1, 5, 3] {
        levels.push(arena.param(NameId(i)).ok_or(Fail::Nodes)?);
    }
    let mut base = Meta::new(128, 4096);
    let list = base.level_list(&levels)?;
    base.params_of(&arena, list)?;
    let mut fold = Meta::new(128, 4096);
    fold.level_list(&levels)?;
    let mut prefix = 0;
    for &level in &levels {
        let next = fold.level_params(&arena, level)?;
        prefix = fold.union(prefix, next)?;
    }
    base.max_payload = fold.payload;
    for caches in [true, false] {
        let mut over = Meta::over(&base, caches);
        for _ in 0..2 {
            over.max_payload = 0;
            let mut prefix = 0;
            for &level in &levels {
                let next = over.level_params(&arena, level)?;
                prefix = over.union(prefix, next)?;
                assert_eq!(over.payload, 0);
                assert!(over.prefix_payload <= fold.payload.saturating_sub(base.payload));
            }
            assert_eq!(
                over.prefix_payload,
                fold.payload.saturating_sub(base.payload)
            );
            over.forget();
            assert_eq!(over.prefix_payload, 0);
            assert_eq!(
                over.param_set(vec![NameId(4), NameId(6)]),
                Err(Fail::Nodes.into())
            );
            assert_eq!(over.prefix_payload, 0);
        }
    }
    for width in 2..levels.len() {
        let mut scratch = Meta::over(&base, true);
        let mut args = levels.get(..width).ok_or(Fail::Invalid)?.to_vec();
        args.reverse();
        args.resize(levels.len(), arena.zero());
        let list = scratch.level_list(&args)?;
        scratch.max_payload = scratch.payload;
        let id = scratch.params_of(&arena, list)?;
        let set = scratch.sets.get(id).ok_or(Fail::Invalid)?;
        assert_eq!(set.len(), width);
        assert!(fold.sets.find(set).is_some());
        assert_eq!(
            scratch.prefix_payload,
            width.saturating_mul(4).saturating_add(24)
        );
    }
    base.max_payload = base.payload.saturating_add(31);
    let mut tight = Meta::over(&base, true);
    tight.max_payload = 0;
    assert_eq!(
        tight.param_set(vec![NameId(2), NameId(6)]),
        Err(Fail::Nodes.into())
    );
    Ok(())
}

#[test]
fn distinct_overlapping_roots_keep_only_the_wide_union() -> Result<(), Code> {
    for count in [16_u32, 128, 512] {
        let mut arena = LevelArena::new();
        let mut leaves = Vec::new();
        let expected: Vec<_> = (1..=count).map(NameId).collect();
        for &name in &expected {
            leaves.push(arena.param(name).ok_or(Fail::Nodes)?);
        }
        let wide = balanced_max(&mut arena, &leaves)?;
        let mut roots = Vec::new();
        for &leaf in &leaves {
            roots.push(arena.max(wide, leaf).ok_or(Fail::Nodes)?);
        }
        assert_eq!(roots.iter().collect::<BTreeSet<_>>().len(), expected.len());
        let bytes = expected.len().saturating_mul(8).saturating_add(48);
        let empty = Meta::new(4096, bytes);
        for mut meta in [Meta::new(4096, bytes), Meta::over(&empty, false)] {
            let list = meta.level_list(&roots)?;
            let id = meta.params_of(&arena, list)?;
            assert_eq!(meta.sets.get(id), Some(expected.as_slice()));
            assert_eq!(meta.payload, bytes);
            assert_eq!(meta.sets.len(), 2);
            assert!(meta.prefixes.is_empty());
        }
    }
    Ok(())
}

#[test]
fn shared_prefixes_match_uncached_across_name_and_spill_limits() -> Result<(), Code> {
    for count in (360_u32..=365).chain([400, 511, 512, 513]) {
        let mut arena = LevelArena::with_limits(Limits {
            max_depth: crate::limits::MAX_LEVEL_HEIGHT,
            ..Limits::DEFAULT
        });
        let first = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
        let mut chain = first;
        for i in 2..=count {
            let next = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
            chain = arena.max(chain, next).ok_or(Fail::Nodes)?;
        }
        let succ = arena.succ(chain).ok_or(Fail::Nodes)?;
        let shared = arena.imax(succ, chain).ok_or(Fail::Nodes)?;
        let duplicate = arena.max(first, shared).ok_or(Fail::Nodes)?;
        let high = arena.param(NameId(u32::MAX)).ok_or(Fail::Nodes)?;
        let root = arena.max(high, duplicate).ok_or(Fail::Nodes)?;
        let zero = arena.zero();
        let empty = arena.succ(zero).ok_or(Fail::Nodes)?;
        let base = Meta::new(arena.len(), 1 << 20);
        for switches in [Switches::NONE, Switches::ALL] {
            let mut meta = Meta::over(&base, switches.has(5));
            for limit in [arena.len(), 2] {
                meta.max_nodes = limit;
                compare_walk(&mut meta, &arena, root)?;
                if count >= 362 {
                    assert_eq!(meta.level_cache.inter_stats(), (360, 65_340));
                    if switches == Switches::NONE || limit < arena.len() {
                        assert!(meta.level_cache.own_len() <= index(succ.0).min(limit));
                        assert_eq!(meta.level_cache.spill_stats(), (0, 0));
                    } else {
                        assert!(meta.level_cache.own_len() <= index(root.0).min(limit));
                        assert!(meta.level_cache.spill_stats().0 > 0);
                    }
                }
                for level in [
                    root, duplicate, shared, succ, chain, first, high, empty, zero,
                ] {
                    compare_walk(&mut meta, &arena, level)?;
                }
                meta.forget();
            }
        }
    }
    Ok(())
}

#[test]
fn wide_shared_dags_match_uncached_across_set_limits() -> Result<(), Code> {
    let mut arena = LevelArena::new();
    let mut leaves = Vec::new();
    for i in 0..4097_u32 {
        let name = NameId(u32::MAX.saturating_sub(i));
        leaves.push(arena.param(name).ok_or(Fail::Nodes)?);
    }
    for count in [2047, 2048, 2049, 4095, 4096, 4097] {
        let wide = balanced_max(&mut arena, leaves.get(..count).ok_or(Fail::Invalid)?)?;
        let next = arena.succ(wide).ok_or(Fail::Nodes)?;
        let root = arena.imax(next, wide).ok_or(Fail::Nodes)?;
        let mut meta = Meta::new(arena.len(), 1 << 20);
        compare_walk(&mut meta, &arena, root)?;
        let (sets, names) = meta.level_cache.inter_stats();
        assert_eq!(sets, count.saturating_mul(2).saturating_sub(1).min(4096));
        assert!(names <= 65_536);
        let before = meta.level_cache.own_len();
        compare_walk(&mut meta, &arena, root)?;
        assert_eq!(meta.level_cache.own_len(), before);
        assert_eq!(meta.level_cache.inter_stats(), (sets, names));
    }
    Ok(())
}
