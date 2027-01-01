use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::Meta;
use super::{OwnRef, Rng, assert_meta_parity, balanced_max, build_random_dag};
use crate::level::{LevelArena, LevelId, NameId};

mod range_model {
    use alloc::collections::BTreeSet;
    use alloc::vec::Vec;

    use super::super::super::super::source::{Binding, Records, Source};
    use super::super::super::super::table::index;
    use super::super::super::INVALID;
    use crate::expr::ExportNode;
    use crate::level::LevelArena;

    struct One(Option<(u32, u32)>, Option<Binding>);

    impl Records for One {
        fn application(&mut self, _: usize) -> Option<(u32, u32)> {
            self.0.take()
        }

        fn binding(&mut self, _: usize) -> Option<Binding> {
            self.1.take()
        }
    }

    #[test]
    fn every_term_reports_its_range_mask_and_repeated_use() {
        let levels = LevelArena::new();
        let mut state = 11_u64;
        let mut next = |bound: usize| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            u32::try_from((state >> 33) % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
        };
        let mut far = 0;
        for _ in 0..40 {
            let mut source = Source::new(u32::MAX);
            let mut model: Vec<(BTreeSet<u32>, u32, bool)> = Vec::new();
            for _ in 0..600 {
                let kind = if model.is_empty() { 0 } else { next(6) };
                let (a, b) = (next(model.len().max(1)), next(model.len().max(1)));
                let mut wide = false;
                let used = if kind < 2 {
                    let idx = match next(3) {
                        0 => next(30),
                        1 => next(8) + 28,
                        _ => next(400),
                    };
                    assert!(source.push_export(&levels, ExportNode::BVar(idx)).is_some());
                    BTreeSet::from([idx])
                } else {
                    let bound = kind >= 4;
                    let mut records = One(
                        (!bound).then_some((a, b)),
                        bound.then_some(Binding {
                            is_forall: kind == 5,
                            ty: a,
                            body: b,
                        }),
                    );
                    assert_eq!(source.append_run(1, &mut records), Some(1));
                    let mut used = BTreeSet::new();
                    for (at, under) in [(a, 0), (b, u32::from(bound))] {
                        if let Some((free, uses, deep)) = model.get_mut(index(at)) {
                            wide |= *deep;
                            *uses += 1;
                            used.extend(free.iter().filter_map(|idx| idx.checked_sub(under)));
                        }
                    }
                    used
                };
                wide |= used.last().is_some_and(|&last| last > 30);
                model.push((used, 0, wide));
            }
            for (at, (used, uses, wide)) in (0..).zip(&model) {
                let term = source.base().get(at).copied().unwrap_or(INVALID);
                let range = used.last().map_or(0, |last| last + 1);
                far += u32::from(range > 31);
                assert_eq!(source.base().range(at, &term), range);
                assert_eq!((term.closed(), term.uses_far()), (range == 0, range > 31));
                assert_eq!(term.shared(), *uses > 1);
                for idx in 0..31 {
                    let marked = term.mask >> idx & 1 != 0;
                    let known = used.contains(&idx);
                    let rounded = marked && *wide && idx < range;
                    assert!(marked == known || rounded, "{idx} {range}");
                }
            }
        }
        assert!(far > 1_000, "{far}");
    }
}

fn compare_fold(arena: &LevelArena, levels: &[LevelId]) -> Result<(), Code> {
    let mut fold = Meta::new(1 << 20, 1 << 26);
    let list = fold.level_list(levels)?;
    let mut expected = 0;
    for &level in levels {
        let next = fold.level_params(arena, level)?;
        expected = fold.union(expected, next)?;
    }
    let names = fold.sets.get(expected).ok_or(Fail::Invalid)?;
    let mut batch = Meta::new(fold.sets.len().max(fold.lists.len()), fold.payload);
    assert_eq!(batch.level_list(levels)?, list);
    let before = batch.payload;
    let id = batch.params_of(arena, list)?;
    assert_eq!(batch.sets.get(id), Some(names));
    let extra = if names.is_empty() {
        0
    } else {
        names
            .len()
            .checked_mul(4)
            .and_then(|n| n.checked_add(24))
            .ok_or(Fail::Nodes)?
    };
    let mut model = OwnRef::new(batch.max_nodes, fold.payload);
    assert_eq!(model.level_list(levels)?, list);
    assert_eq!(model.params_of(arena, list)?, id);
    assert_meta_parity(&batch, &model);
    assert!(batch.sets.len() <= fold.sets.len());
    assert!(batch.payload <= fold.payload);
    let mut reversed = levels.to_vec();
    reversed.reverse();
    let mut over = Meta::over(&batch, false);
    over.max_nodes = batch.lists.len().saturating_add(1);
    let other = over.level_list(&reversed)?;
    over.max_payload = over.payload;
    assert_eq!(over.params_of(arena, other)?, id);
    assert_eq!(over.sets.len(), batch.sets.len());
    assert_eq!(batch.params_of(arena, list)?, id);
    if extra != 0 {
        let total = before.checked_add(extra).ok_or(Fail::Nodes)?;
        let empty = Meta::new(2, total.checked_sub(1).ok_or(Fail::Nodes)?);
        let mut tight = Meta::over(&empty, true);
        let at = tight.level_list(levels)?;
        assert_eq!(tight.params_of(arena, at), Err(Fail::Nodes.into()));
        tight.max_payload = total;
        assert_eq!(tight.params_of(arena, at)?, 1);
        assert_eq!(tight.sets.get(1), Some(names));
        assert_eq!(tight.payload, total);
    }
    Ok(())
}

#[test]
fn list_permutations_and_shared_dags_match_pairwise_union() -> Result<(), Code> {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let params: Vec<_> = (1..=32).map(NameId).collect();
    let (mut arena, pool) = build_random_dag(&mut rng, 128, &params);
    let mut unique = Vec::new();
    for n in 1..=2048 {
        unique.push(arena.param(NameId(n)).ok_or(Fail::Nodes)?);
    }
    for len in [0, 1, 2, 16, 256, 2048] {
        compare_fold(&arena, unique.get(..len).ok_or(Fail::Invalid)?)?;
        for _ in 0..6 {
            let mut levels = Vec::new();
            for _ in 0..len {
                levels.push(*pool.get(rng.below(pool.len())).ok_or(Fail::Invalid)?);
            }
            compare_fold(&arena, &levels)?;
        }
    }
    let u = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    let v = arena.param(NameId(2)).ok_or(Fail::Nodes)?;
    let w = arena.param(NameId(3)).ok_or(Fail::Nodes)?;
    let uv = arena.max(u, v).ok_or(Fail::Nodes)?;
    let uvw = arena.imax(uv, w).ok_or(Fail::Nodes)?;
    let succ = arena.succ(uvw).ok_or(Fail::Nodes)?;
    let wide = balanced_max(&mut arena, &unique)?;
    compare_fold(&arena, &vec![wide; 2048])?;
    let choices = [arena.zero(), u, uv, uvw, succ];
    for a in choices {
        for b in choices {
            for c in choices {
                compare_fold(&arena, &[a, b, c])?;
            }
        }
    }
    Ok(())
}

#[test]
fn cached_set_lists_need_no_additional_set_or_payload() -> Result<(), Code> {
    let mut arena = LevelArena::new();
    let u = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    let v = arena.param(NameId(2)).ok_or(Fail::Nodes)?;
    let uv = arena.max(u, v).ok_or(Fail::Nodes)?;
    let succ = arena.succ(uv).ok_or(Fail::Nodes)?;
    let zero = arena.zero();
    let mut base = Meta::new(64, 1 << 16);
    let id = base.level_params(&arena, succ)?;
    let u_id = base.level_params(&arena, u)?;
    let v_id = base.level_params(&arena, v)?;
    assert_ne!(u_id, v_id);
    let mixed: Vec<_> = [zero, v, u, uv, u, succ, v]
        .into_iter()
        .cycle()
        .take(2048)
        .collect();
    for levels in [
        mixed,
        vec![],
        vec![zero; 256],
        vec![zero, succ],
        vec![uv, zero, succ, uv],
    ] {
        let mut over = Meta::over(&base, true);
        let list = over.level_list(&levels)?;
        over.max_nodes = base.sets.len();
        over.max_payload = over.payload;
        let expected = if levels.iter().all(|&l| l == zero) {
            0
        } else {
            id
        };
        assert_eq!(over.params_of(&arena, list)?, expected);
        assert_eq!(over.sets.len(), base.sets.len());
    }
    Ok(())
}
