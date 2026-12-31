use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use super::super::constant::Kind;
use super::super::decl::{self, Body, Header};
use super::super::fail::{Code, Fail};
use super::super::layer::Layer;
use super::super::library::Library;
use super::super::state::{Core, Switches};
use super::super::table::index;
use super::super::tables::Tables;
use super::{Meta, Node, PARAMS_MAX, TermId};
use crate::expr::ExportNode;
use crate::level::{Level, LevelArena, LevelId, NameId};
use crate::limits::Limits;

struct Rng(u64);

impl Rng {
    const fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: usize) -> usize {
        let denom = u64::try_from(bound).unwrap_or(0);
        self.next_u64()
            .checked_rem(denom)
            .and_then(|val| usize::try_from(val).ok())
            .unwrap_or(0)
    }

    fn u32_below(&mut self, bound: u32) -> u32 {
        self.next_u64()
            .checked_rem(u64::from(bound))
            .and_then(|val| u32::try_from(val).ok())
            .unwrap_or(0)
    }
}

struct OwnRef {
    lists: Layer<'static, LevelId>,
    sets: Layer<'static, NameId>,
    list_params: Vec<u32>,
    payload: usize,
    max_payload: usize,
    max_nodes: usize,
}

impl OwnRef {
    fn new(max_nodes: usize, max_payload: usize) -> Self {
        Self {
            lists: Layer::new(),
            sets: Layer::new(),
            list_params: vec![0],
            payload: 0,
            max_payload,
            max_nodes,
        }
    }

    fn charge(&mut self, bytes: usize) -> Result<(), Code> {
        let payload = self.payload.checked_add(bytes).ok_or(Fail::Nodes)?;
        if payload > self.max_payload {
            return Err(Fail::Nodes.into());
        }
        self.payload = payload;
        Ok(())
    }

    fn level_list(&mut self, levels: &[LevelId]) -> Result<u32, Code> {
        if let Some(id) = self.lists.find(levels) {
            return Ok(id);
        }
        self.charge(levels.len().saturating_mul(4).saturating_add(24))?;
        let id = super::admit(self.lists.len(), self.max_nodes)?;
        self.lists.add(id, levels.to_vec());
        Ok(id)
    }

    fn param_set(&mut self, set: Vec<NameId>) -> Result<u32, Code> {
        if let Some(id) = self.sets.find(&set) {
            return Ok(id);
        }
        self.charge(set.len().saturating_mul(4).saturating_add(24))?;
        let id = super::admit(self.sets.len(), self.max_nodes)?;
        if id > PARAMS_MAX {
            return Err(Fail::Nodes.into());
        }
        self.sets.add(id, set);
        Ok(id)
    }

    fn level_params(&mut self, arena: &LevelArena, level: LevelId) -> Result<u32, Code> {
        let mut cur = level;
        while let Some(Level::Succ(inner)) = arena.get(cur) {
            cur = inner;
        }
        match arena.get(cur) {
            Some(Level::Zero) => return Ok(0),
            Some(Level::Param(name)) => return self.param_set(vec![name]),
            _ => {}
        }
        let mut todo = vec![cur];
        let mut seen = BTreeSet::new();
        let mut set = Vec::new();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            match arena.get(at).ok_or(Fail::Invalid)? {
                Level::Zero => {}
                Level::Succ(inner) => todo.push(inner),
                Level::Max(a, b) | Level::IMax(a, b) => todo.extend([a, b]),
                Level::Param(name) => set.push(name),
            }
        }
        set.sort_unstable();
        set.dedup();
        self.param_set(set)
    }

    fn params_of(&mut self, arena: &LevelArena, list: u32) -> Result<u32, Code> {
        if let Some(&known) = self.list_params.get(index(list))
            && known != super::UNSET
        {
            return Ok(known);
        }
        let levels = self.lists.get(list).ok_or(Fail::Invalid)?.to_vec();
        let mut names = BTreeSet::new();
        for level in levels {
            let id = self.level_params(arena, level)?;
            names.extend(self.sets.get(id).ok_or(Fail::Invalid)?.iter().copied());
        }
        let params = self.param_set(names.into_iter().collect())?;
        let at = index(list);
        if self.list_params.len() <= at {
            self.list_params.resize(at.saturating_add(1), super::UNSET);
        }
        *self.list_params.get_mut(at).ok_or(Fail::Invalid)? = params;
        Ok(params)
    }
}

fn ref_collect(arena: &LevelArena, level: LevelId) -> Result<Vec<NameId>, Code> {
    let mut todo = vec![level];
    let mut seen = BTreeSet::new();
    let mut set = Vec::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        match arena.get(at).ok_or(Fail::Invalid)? {
            Level::Zero => {}
            Level::Succ(inner) => todo.push(inner),
            Level::Max(a, b) | Level::IMax(a, b) => todo.extend([a, b]),
            Level::Param(name) => set.push(name),
        }
    }
    set.sort_unstable();
    set.dedup();
    Ok(set)
}

fn assert_meta_parity(meta: &Meta<'_>, model: &OwnRef) {
    assert_eq!(meta.payload, model.payload);
    assert_eq!(meta.sets.len(), model.sets.len());
    for id_usize in 0..model.sets.len() {
        let id = u32::try_from(id_usize).unwrap_or(u32::MAX);
        assert_eq!(meta.sets.get(id), model.sets.get(id));
    }
}

fn build_random_dag(rng: &mut Rng, count: usize, params: &[NameId]) -> (LevelArena, Vec<LevelId>) {
    let mut arena = LevelArena::with_limits(Limits {
        max_nodes: 100_000,
        max_depth: 1024,
        max_steps: 100_000,
    });
    let mut pool = vec![arena.zero()];
    for _ in 0..count {
        let kind = rng.u32_below(6);
        let made = match kind {
            0 => Some(arena.zero()),
            1 => params
                .get(rng.below(params.len()))
                .and_then(|&p| arena.param(p)),
            2 => {
                let inner = pool
                    .get(rng.below(pool.len()))
                    .copied()
                    .unwrap_or_else(|| arena.zero());
                arena.succ(inner)
            }
            3 | 4 => {
                let lhs = pool
                    .get(rng.below(pool.len()))
                    .copied()
                    .unwrap_or_else(|| arena.zero());
                let rhs = pool
                    .get(rng.below(pool.len()))
                    .copied()
                    .unwrap_or_else(|| arena.zero());
                if kind == 3 {
                    arena.max(lhs, rhs)
                } else {
                    arena.imax(lhs, rhs)
                }
            }
            _ => {
                let lhs = pool.last().copied().unwrap_or_else(|| arena.zero());
                let rhs = pool
                    .get(rng.below(pool.len()))
                    .copied()
                    .unwrap_or_else(|| arena.zero());
                arena.max(lhs, rhs)
            }
        };
        if let Some(id) = made {
            pool.push(id);
        }
    }
    (arena, pool)
}

#[test]
fn randomized_shared_dags_match_reference_dfs_and_budgets() {
    for seed in 1_u64..=12 {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let param_count = 1 + rng.below(10);
        let params: Vec<NameId> = (0..param_count)
            .map(|i| NameId(u32::try_from(i).unwrap_or(0).saturating_add(1)))
            .collect();
        let (arena, pool) = build_random_dag(&mut rng, 160, &params);
        let max_nodes = 4096;
        let max_payload = 65_536;
        let mut meta = Meta::new(max_nodes, max_payload);
        let mut model = OwnRef::new(max_nodes, max_payload);
        for step in 0..240 {
            if step % 3 == 0 {
                let len = rng.below(5);
                let mut list = Vec::with_capacity(len);
                for _ in 0..len {
                    if let Some(&lvl) = pool.get(rng.below(pool.len())) {
                        list.push(lvl);
                    }
                }
                let got_list = meta.level_list(&list);
                let exp_list = model.level_list(&list);
                assert_eq!(got_list, exp_list);
                if let Ok(list_id) = got_list {
                    let got = meta.params_of(&arena, list_id);
                    let exp = model.params_of(&arena, list_id);
                    assert_eq!(got, exp);
                    if let Ok(id) = got {
                        let got_repeat = meta.params_of(&arena, list_id);
                        assert_eq!(got_repeat, Ok(id));
                        let mut expected = BTreeSet::new();
                        for &lvl in &list {
                            if let Ok(part) = ref_collect(&arena, lvl) {
                                expected.extend(part);
                            }
                        }
                        let expected_vec: Vec<NameId> = expected.into_iter().collect();
                        assert_eq!(meta.sets.get(id), Some(expected_vec.as_slice()));
                    }
                }
            } else {
                let lvl = pool
                    .get(rng.below(pool.len()))
                    .copied()
                    .unwrap_or_else(|| arena.zero());
                let got = meta.level_params(&arena, lvl);
                let exp = model.level_params(&arena, lvl);
                assert_eq!(got, exp);
                if let Ok(id) = got {
                    let got_repeat = meta.level_params(&arena, lvl);
                    assert_eq!(got_repeat, Ok(id));
                    let expected = ref_collect(&arena, lvl);
                    assert_eq!(meta.sets.get(id), expected.as_deref().ok());
                    let declared_len = rng.below(params.len().saturating_add(1));
                    let declared: Vec<NameId> = (0..declared_len)
                        .filter_map(|_| params.get(rng.below(params.len())).copied())
                        .collect();
                    let term = meta.describe(&arena, Node::Sort(lvl), |_| None);
                    assert!(term.is_ok());
                    if let Ok(measured) = term {
                        let actual_decl = meta.params_declared(&measured.term, &declared);
                        let exp_decl = expected
                            .as_ref()
                            .is_ok_and(|set| set.iter().all(|name| declared.contains(name)));
                        assert_eq!(actual_decl, exp_decl);
                    }
                }
            }
            assert_meta_parity(&meta, &model);
        }
    }
}

#[test]
fn unqueried_intermediate_dags_and_inter_overflow_match_reference() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_nodes: 100_000,
        max_depth: 1024,
        max_steps: 100_000,
    });
    let u = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    let v = arena.param(NameId(2)).ok_or(Fail::Nodes)?;
    let w = arena.param(NameId(3)).ok_or(Fail::Nodes)?;
    let mut cur = arena.max(u, v).ok_or(Fail::Nodes)?;
    for step in 0..256_u32 {
        let next = if step % 3 == 0 {
            arena.imax(cur, w)
        } else if step % 2 == 0 {
            arena.max(cur, cur)
        } else {
            arena.succ(cur)
        };
        cur = next.ok_or(Fail::Nodes)?;
    }
    let mut meta = Meta::new(8192, 1 << 20);
    let mut model = OwnRef::new(8192, 1 << 20);
    for k in 0..64_u32 {
        let p = arena
            .param(NameId(k.saturating_add(10)))
            .ok_or(Fail::Nodes)?;
        let root = arena.max(cur, p).ok_or(Fail::Nodes)?;
        assert_eq!(
            meta.level_params(&arena, root),
            model.level_params(&arena, root)
        );
        assert_meta_parity(&meta, &model);
    }
    let (inter_sets, inter_names) = meta.level_cache.inter_stats();
    assert!(
        inter_sets <= 4 && inter_names <= 16,
        "{inter_sets} {inter_names}"
    );

    let mut chain_arena = LevelArena::with_limits(Limits {
        max_nodes: 100_000,
        max_depth: 1024,
        max_steps: 100_000,
    });
    let mut chain = chain_arena.param(NameId(1000)).ok_or(Fail::Nodes)?;
    for i in 1..420_u32 {
        let p = chain_arena
            .param(NameId(1000_u32.saturating_add(i)))
            .ok_or(Fail::Nodes)?;
        chain = chain_arena.max(chain, p).ok_or(Fail::Nodes)?;
    }
    let extra = chain_arena.param(NameId(2000)).ok_or(Fail::Nodes)?;
    let root = chain_arena.max(chain, extra).ok_or(Fail::Nodes)?;
    let mut overflow_meta = Meta::new(8192, 1 << 20);
    let mut overflow_model = OwnRef::new(8192, 1 << 20);
    let got = overflow_meta.level_params(&chain_arena, root)?;
    let exp = overflow_model.level_params(&chain_arena, root)?;
    assert_eq!(got, exp);
    assert_eq!(overflow_meta.sets.len(), 2);
    assert_eq!(overflow_meta.sets.get(got).map(<[_]>::len), Some(421));
    assert_meta_parity(&overflow_meta, &overflow_model);
    let (ov_sets, ov_names) = overflow_meta.level_cache.inter_stats();
    assert!(
        ov_sets <= 4096 && ov_names <= 65_536,
        "{ov_sets} {ov_names}"
    );
    Ok(())
}

#[test]
fn tight_node_and_payload_budgets_match_reference_at_every_boundary() -> Result<(), Code> {
    let mut arena = LevelArena::new();
    let u0 = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    let u1 = arena.param(NameId(2)).ok_or(Fail::Nodes)?;
    let u2 = arena.param(NameId(3)).ok_or(Fail::Nodes)?;
    let u3 = arena.param(NameId(4)).ok_or(Fail::Nodes)?;
    let m01 = arena.max(u0, u1).ok_or(Fail::Nodes)?;
    let m23 = arena.max(u2, u3).ok_or(Fail::Nodes)?;
    let all = arena.max(m01, m23).ok_or(Fail::Nodes)?;
    let exact_bytes = 4 * 4 + 24;
    for max_nodes in 1..=4 {
        for max_payload in [exact_bytes - 1, exact_bytes, exact_bytes + 1] {
            let mut meta = Meta::new(max_nodes, max_payload);
            let mut model = OwnRef::new(max_nodes, max_payload);
            assert_eq!(
                meta.level_params(&arena, all),
                model.level_params(&arena, all)
            );
            assert_meta_parity(&meta, &model);
            let zero = arena.zero();
            assert_eq!(meta.level_params(&arena, zero), Ok(0));
            assert_eq!(
                meta.level_params(&arena, zero),
                model.level_params(&arena, zero)
            );
        }
    }
    let mut tight_chain_arena = LevelArena::with_limits(Limits {
        max_nodes: 20_000,
        max_depth: 1024,
        max_steps: 20_000,
    });
    let mut chain = tight_chain_arena.param(NameId(0)).ok_or(Fail::Nodes)?;
    for i in 1..256_u32 {
        let p = tight_chain_arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        chain = tight_chain_arena.max(chain, p).ok_or(Fail::Nodes)?;
    }
    let exact_chain_bytes = 256 * 4 + 24;
    let mut meta = Meta::new(2, exact_chain_bytes);
    let mut model = OwnRef::new(2, exact_chain_bytes);
    assert_eq!(
        meta.level_params(&tight_chain_arena, chain),
        model.level_params(&tight_chain_arena, chain)
    );
    assert_meta_parity(&meta, &model);
    let mut over_tight = Meta::new(2, exact_chain_bytes - 1);
    let mut over_tight_model = OwnRef::new(2, exact_chain_bytes - 1);
    assert_eq!(
        over_tight.level_params(&tight_chain_arena, chain),
        over_tight_model.level_params(&tight_chain_arena, chain)
    );
    assert_meta_parity(&over_tight, &over_tight_model);
    Ok(())
}

#[test]
fn stacked_meta_over_holes_forget_and_boundaries_fail_closed() -> Result<(), Code> {
    let mut base_arena = LevelArena::new();
    let p1 = base_arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    let p2 = base_arena.param(NameId(2)).ok_or(Fail::Nodes)?;
    let p3 = base_arena.param(NameId(3)).ok_or(Fail::Nodes)?;
    let unqueried_uv = base_arena.max(p1, p2).ok_or(Fail::Nodes)?;
    let base_root = base_arena.max(unqueried_uv, p3).ok_or(Fail::Nodes)?;
    let base_succ_zero = base_arena.succ(base_arena.zero()).ok_or(Fail::Nodes)?;
    let base_succ_zero = base_arena.succ(base_succ_zero).ok_or(Fail::Nodes)?;
    let hole_vw = base_arena.imax(p2, p3).ok_or(Fail::Nodes)?;
    let hole_succ = base_arena.succ(hole_vw).ok_or(Fail::Nodes)?;
    let mut base = Meta::new(4096, 65_536);
    let _ = base.level_params(&base_arena, base_root)?;
    assert_eq!(base.level_params(&base_arena, base_succ_zero)?, 0);

    for caches in [true, false] {
        let mut over = Meta::over(&base, caches);
        let mut w_arena = base_arena.clone();
        let p40 = w_arena.param(NameId(40)).ok_or(Fail::Nodes)?;
        let combined = w_arena.max(unqueried_uv, p40).ok_or(Fail::Nodes)?;
        let combined_id = over.level_params(&w_arena, combined)?;
        assert_eq!(
            over.sets.get(combined_id),
            Some(&[NameId(1), NameId(2), NameId(40)][..])
        );
        let hole_id = over.level_params(&w_arena, hole_succ)?;
        assert_eq!(over.sets.get(hole_id), Some(&[NameId(2), NameId(3)][..]));
        assert_eq!(
            over.level_params(&w_arena, LevelId(u32::MAX)),
            Err(Fail::Invalid.into())
        );
        let bad_child = LevelId(u32::try_from(w_arena.len()).unwrap_or(u32::MAX));
        assert_eq!(
            over.level_params(&w_arena, bad_child),
            Err(Fail::Invalid.into())
        );

        over.forget();
        let mut w_arena2 = base_arena.clone();
        let p99 = w_arena2.param(NameId(99)).ok_or(Fail::Nodes)?;
        assert_eq!(p99, p40);
        let reused_slot = w_arena2.max(base_arena.zero(), p99).ok_or(Fail::Nodes)?;
        assert_eq!(reused_slot, combined);
        let y_id = over.level_params(&w_arena2, reused_slot)?;
        assert_eq!(over.sets.get(y_id), Some(&[NameId(99)][..]));
        let base_again = over.level_params(&w_arena2, base_root)?;
        assert_eq!(
            over.sets.get(base_again),
            Some(&[NameId(1), NameId(2), NameId(3)][..])
        );
    }

    let mut large_arena = LevelArena::new();
    let n_lo = NameId((1 << 30) - 1);
    let n_mid = NameId(1 << 30);
    let n_hi = NameId(u32::MAX);
    let p_lo = large_arena.param(n_lo).ok_or(Fail::Nodes)?;
    let p_mid = large_arena.param(n_mid).ok_or(Fail::Nodes)?;
    let p_hi = large_arena.param(n_hi).ok_or(Fail::Nodes)?;
    let p_hi_succ = large_arena.succ(p_hi).ok_or(Fail::Nodes)?;
    let m_pair = large_arena.max(p_mid, p_hi_succ).ok_or(Fail::Nodes)?;
    let m_all = large_arena.imax(m_pair, p_lo).ok_or(Fail::Nodes)?;
    let mut meta = Meta::new(64, 4096);
    let mut model = OwnRef::new(64, 4096);
    for lvl in [p_lo, p_mid, p_hi, p_hi_succ, m_pair, m_all] {
        let got = meta.level_params(&large_arena, lvl)?;
        let exp = model.level_params(&large_arena, lvl)?;
        assert_eq!(got, exp);
        assert_eq!(meta.level_params(&large_arena, lvl)?, got);
        assert_meta_parity(&meta, &model);
    }

    let mut big_arena = LevelArena::new();
    let mut last = big_arena.zero();
    for _ in 0..128 {
        last = big_arena.succ(last).ok_or(Fail::Nodes)?;
    }
    let mut tiny_meta = Meta::new(4, 4096);
    assert_eq!(tiny_meta.level_params(&big_arena, last)?, 0);
    assert!(tiny_meta.level_cache.own_len() <= 4);
    Ok(())
}

fn balanced_max(arena: &mut LevelArena, leaves: &[LevelId]) -> Result<LevelId, Code> {
    let mut layer = leaves.to_vec();
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().div_ceil(2));
        let mut iter = layer.into_iter();
        while let Some(lhs) = iter.next() {
            if let Some(rhs) = iter.next() {
                next.push(arena.max(lhs, rhs).ok_or(Fail::Nodes)?);
            } else {
                next.push(lhs);
            }
        }
        layer = next;
    }
    layer.pop().ok_or_else(|| Fail::Invalid.into())
}

#[test]
fn fallback_deduplicates_shared_large_sets_incrementally() -> Result<(), Code> {
    const COUNT: u32 = 512;
    let mut arena = LevelArena::with_limits(Limits {
        max_nodes: 100_000,
        max_depth: 1024,
        max_steps: 100_000,
    });
    let mut base_leaves = Vec::new();
    for i in 0..COUNT {
        base_leaves.push(
            arena
                .param(NameId(i.saturating_add(1)))
                .ok_or(Fail::Nodes)?,
        );
    }
    let shared_root = balanced_max(&mut arena, &base_leaves)?;
    let mut derived = Vec::new();
    for i in 0..COUNT {
        let extra = arena
            .param(NameId(COUNT.saturating_add(i).saturating_add(1)))
            .ok_or(Fail::Nodes)?;
        derived.push(arena.max(shared_root, extra).ok_or(Fail::Nodes)?);
    }
    let forward_tree = balanced_max(&mut arena, &derived)?;
    let mut reversed = derived.clone();
    reversed.reverse();
    let reverse_tree = balanced_max(&mut arena, &reversed)?;
    let fresh_a = arena.param(NameId(10_001)).ok_or(Fail::Nodes)?;
    let fresh_b = arena.param(NameId(10_002)).ok_or(Fail::Nodes)?;
    let fresh_pair = arena.max(fresh_a, fresh_b).ok_or(Fail::Nodes)?;
    let fallback_root = arena.max(reverse_tree, fresh_pair).ok_or(Fail::Nodes)?;

    let max_nodes = 16_384;
    let max_payload = 64 * 1024 * 1024;
    let mut meta = Meta::new(max_nodes, max_payload);
    let mut model = OwnRef::new(max_nodes, max_payload);
    assert_eq!(
        meta.level_params(&arena, shared_root),
        model.level_params(&arena, shared_root)
    );
    for &lvl in &derived {
        assert_eq!(
            meta.level_params(&arena, lvl),
            model.level_params(&arena, lvl)
        );
    }
    assert_eq!(
        meta.level_params(&arena, forward_tree),
        model.level_params(&arena, forward_tree)
    );
    let got = meta.level_params(&arena, fallback_root)?;
    let exp = model.level_params(&arena, fallback_root)?;
    assert_eq!(got, exp);
    assert_eq!(meta.sets.get(got), model.sets.get(exp));
    let expected_len = usize::try_from(COUNT.saturating_mul(2).saturating_add(2)).unwrap_or(0);
    assert_eq!(meta.sets.get(got).map(<[_]>::len), Some(expected_len));
    assert_meta_parity(&meta, &model);
    let (inter_sets, inter_names) = meta.level_cache.inter_stats();
    assert!(
        inter_sets <= 4096 && inter_names <= 65_536,
        "{inter_sets} {inter_names}"
    );
    Ok(())
}

mod range_model {
    use alloc::collections::BTreeSet;
    use alloc::vec::Vec;

    use super::super::super::source::{Binding, Records, Source};
    use super::super::super::table::index;
    use super::super::INVALID;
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

fn compare_walk(meta: &mut Meta<'_>, arena: &LevelArena, root: LevelId) -> Result<(), Code> {
    let (actual, expected) = super::level_params::walk_pair(
        arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root,
    )?;
    let names = |value| match value {
        super::Resolved::Set(id) => meta.sets.get(id).map(<[_]>::to_vec).ok_or(Fail::Invalid),
        super::Resolved::One(name) => Ok(vec![name]),
        super::Resolved::Owned(set) => {
            assert_eq!(set.capacity(), set.len());
            Ok(set)
        }
    };
    let reference = names(expected)?;
    assert_eq!(names(actual)?, reference);
    assert_eq!(reference, ref_collect(arena, root)?);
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

fn assert_overlap_capacity(
    base: &Meta<'static>,
    arena: &LevelArena,
    root: LevelId,
    expected_len: usize,
    expected_inter: (usize, usize),
) -> Result<(), Code> {
    let reference = ref_collect(arena, root)?;
    assert_eq!(reference.len(), expected_len);
    for switches in [Switches::NONE, Switches::ALL] {
        for limit in [arena.len(), 2] {
            let mut walk_meta = Meta::over(base, switches.has(5));
            walk_meta.max_nodes = limit;
            let (actual, expected) = super::level_params::walk_pair(
                arena,
                &walk_meta.sets,
                &mut walk_meta.level_cache,
                walk_meta.max_nodes,
                root,
            )?;
            let (super::Resolved::Owned(actual_vec), super::Resolved::Owned(expected_vec)) =
                (actual, expected)
            else {
                return Err(Fail::Invalid.into());
            };
            assert_eq!(actual_vec, reference);
            assert_eq!(expected_vec, reference);
            assert_eq!(actual_vec.capacity(), actual_vec.len());
            assert_eq!(expected_vec.capacity(), expected_vec.len());
            assert_eq!(actual_vec.capacity(), expected_vec.capacity());
            if limit == arena.len() {
                assert_eq!(walk_meta.level_cache.inter_stats(), expected_inter);
            }

            let mut resolve_meta = Meta::over(base, switches.has(5));
            resolve_meta.max_nodes = limit;
            let resolved = super::level_params::resolve(
                arena,
                &resolve_meta.sets,
                &mut resolve_meta.level_cache,
                resolve_meta.max_nodes,
                root,
            )?;
            let super::Resolved::Owned(owned) = resolved else {
                return Err(Fail::Invalid.into());
            };
            assert_eq!(owned, reference);
            assert_eq!(owned.capacity(), expected_len);
            assert_eq!(
                owned
                    .capacity()
                    .saturating_mul(core::mem::size_of::<NameId>()),
                expected_len.saturating_mul(core::mem::size_of::<NameId>())
            );
            let id = resolve_meta.param_set(owned)?;
            assert_eq!(resolve_meta.sets.get(id), Some(reference.as_slice()));
            resolve_meta
                .level_cache
                .cache_set(arena, resolve_meta.max_nodes, root, id);

            let mut meta = Meta::over(base, switches.has(5));
            meta.max_nodes = limit;
            let meta_id = meta.level_params(arena, root)?;
            assert_eq!(meta_id, id);
            assert_eq!(meta.sets.get(meta_id), Some(reference.as_slice()));
            assert_eq!(meta.payload, resolve_meta.payload);
        }
    }
    Ok(())
}

#[test]
fn overlapping_root_unions_shrink_to_exact_capacity() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        ..Limits::DEFAULT
    });
    let mut params = Vec::new();
    for i in 1..=514_u32 {
        params.push(arena.param(NameId(i)).ok_or(Fail::Nodes)?);
    }
    let param = |idx: usize| params.get(idx).copied().ok_or(Fail::Invalid);
    let mut chain_362 = param(0)?;
    for idx in 1..362 {
        chain_362 = arena.max(chain_362, param(idx)?).ok_or(Fail::Nodes)?;
    }
    let mut chain_512 = chain_362;
    for idx in 362..512 {
        chain_512 = arena.max(chain_512, param(idx)?).ok_or(Fail::Nodes)?;
    }
    let p1 = param(0)?;
    let p2 = param(1)?;
    let p3 = param(2)?;
    let p362 = param(361)?;
    let p363 = param(362)?;
    let p364 = param(363)?;
    let p513 = param(512)?;
    let p514 = param(513)?;

    let small_left = arena.max(p1, p3).ok_or(Fail::Nodes)?;
    let small_right = arena.max(p2, p3).ok_or(Fail::Nodes)?;
    let small_overlap = arena.max(small_left, small_right).ok_or(Fail::Nodes)?;

    let astra_pair = arena.max(p362, p363).ok_or(Fail::Nodes)?;
    let astra_root = arena.max(astra_pair, chain_362).ok_or(Fail::Nodes)?;
    let astra_rev = arena.max(chain_362, astra_pair).ok_or(Fail::Nodes)?;

    let overlap_362_l = arena.max(chain_362, p363).ok_or(Fail::Nodes)?;
    let overlap_362_r = arena.max(chain_362, p364).ok_or(Fail::Nodes)?;
    let overlap_362 = arena.max(overlap_362_l, overlap_362_r).ok_or(Fail::Nodes)?;
    let overlap_362_imax = arena
        .imax(overlap_362_l, overlap_362_r)
        .ok_or(Fail::Nodes)?;

    let overlap_512_l = arena.max(chain_512, p513).ok_or(Fail::Nodes)?;
    let overlap_512_r = arena.max(chain_512, p514).ok_or(Fail::Nodes)?;
    let overlap_512 = arena.max(overlap_512_l, overlap_512_r).ok_or(Fail::Nodes)?;

    let cases = [
        (small_overlap, 3, (2, 4)),
        (astra_root, 363, (360, 65_340)),
        (astra_rev, 363, (361, 65_342)),
        (overlap_362, 364, (360, 65_340)),
        (overlap_362_imax, 364, (360, 65_340)),
        (overlap_512, 514, (360, 65_340)),
    ];
    let base = Meta::new(arena.len(), 1 << 20);
    for (root, expected_len, expected_inter) in cases {
        assert_overlap_capacity(&base, &arena, root, expected_len, expected_inter)?;
    }
    Ok(())
}

#[test]
fn multi_root_shared_spilled_dag_reuses_spill_and_respects_switches() -> Result<(), Code> {
    assert!(core::mem::size_of::<super::level_params::LevelCache<'_>>() <= 160);
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    for count in [361_u32, 363, 512] {
        let mut chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
        for i in 2..=count {
            let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
            chain = arena.max(chain, p).ok_or(Fail::Nodes)?;
        }
        let succ_chain = arena.succ(chain).ok_or(Fail::Nodes)?;
        let junction = arena.imax(succ_chain, chain).ok_or(Fail::Nodes)?;
        let mut roots = Vec::new();
        for r in 0..200_u32 {
            let extra = arena
                .param(NameId(10_000_u32.saturating_add(r)))
                .ok_or(Fail::Nodes)?;
            let parent = if r % 2 == 0 { chain } else { junction };
            roots.push(arena.max(parent, extra).ok_or(Fail::Nodes)?);
        }
        let base = Meta::new(arena.len(), 4 * 1024 * 1024);
        for switches in [Switches::ALL, Switches::NONE] {
            let mut meta = Meta::over(&base, switches.has(5));
            let first = *roots.first().ok_or(Fail::Invalid)?;
            let first_resolved = super::level_params::resolve(
                &arena,
                &meta.sets,
                &mut meta.level_cache,
                meta.max_nodes,
                first,
            )?;
            let expected_first = ref_collect(&arena, first)?;
            match first_resolved {
                super::Resolved::Owned(owned) => {
                    assert_eq!(owned, expected_first);
                    assert_eq!(owned.capacity(), owned.len());
                }
                _ => return Err(Fail::Invalid.into()),
            }
            let spill_after_first = meta.level_cache.spill_stats();
            let heap_after_first = meta.level_cache.spill_heap_bytes();
            if count <= 361 || switches == Switches::NONE {
                assert_eq!(spill_after_first, (0, 0), "{count} {switches:?}");
                assert_eq!(heap_after_first, 0, "{count} {switches:?}");
            } else {
                assert!(spill_after_first.0 > 0, "{count} {switches:?}");
                assert!(heap_after_first > 0, "{count} {switches:?}");
            }
            for &root in roots.iter().skip(1) {
                compare_walk(&mut meta, &arena, root)?;
                assert_eq!(
                    meta.level_cache.spill_stats(),
                    spill_after_first,
                    "{count} {switches:?}"
                );
            }
            let full_id = meta.level_params(&arena, first)?;
            assert_eq!(meta.sets.get(full_id), Some(expected_first.as_slice()));
            meta.forget();
            assert_eq!(meta.level_cache.spill_stats(), (0, 0));
            assert_eq!(meta.level_cache.spill_heap_bytes(), 0);
        }
    }
    Ok(())
}

#[test]
fn below_spill_inheritance_and_spill_cap_exhaustion_preserve_soundness() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    for i in 2..=512_u32 {
        let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        chain = arena.max(chain, p).ok_or(Fail::Nodes)?;
    }
    let p_a = arena.param(NameId(20_001)).ok_or(Fail::Nodes)?;
    let p_b = arena.param(NameId(20_002)).ok_or(Fail::Nodes)?;
    let p_c = arena.param(NameId(20_003)).ok_or(Fail::Nodes)?;
    let base_root = arena.max(chain, p_a).ok_or(Fail::Nodes)?;
    let mut base = Meta::new(arena.len(), 4 * 1024 * 1024);
    let base_id = base.level_params(&arena, base_root)?;
    assert_eq!(
        base.sets.get(base_id),
        Some(ref_collect(&arena, base_root)?.as_slice())
    );
    let base_spill = base.level_cache.spill_stats();
    assert!(base_spill.0 > 0);
    assert!(base.level_cache.spill_heap_bytes() > 0);

    let derived_b = arena.max(chain, p_b).ok_or(Fail::Nodes)?;
    let derived_c = arena.max(derived_b, p_c).ok_or(Fail::Nodes)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut over = Meta::over(&base, switches.has(5));
        assert_eq!(over.level_cache.spill_heap_bytes(), 0);
        for lvl in [base_root, chain, derived_b, derived_c] {
            compare_walk(&mut over, &arena, lvl)?;
        }
        assert_eq!(over.level_cache.spill_stats(), (0, 0));
        assert_eq!(over.level_cache.spill_heap_bytes(), 0);
        over.forget();
        assert_eq!(base.level_cache.spill_stats(), base_spill);
        let id = over.level_params(&arena, derived_c)?;
        assert_eq!(
            over.sets.get(id),
            Some(ref_collect(&arena, derived_c)?.as_slice())
        );
    }

    let mut fresh_meta = Meta::new(arena.len(), 4 * 1024 * 1024);
    assert!(fresh_meta.level_cache.force_spill_full_for_test());
    assert!(
        fresh_meta
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(fresh_meta.level_cache.spill_failed());
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    let cap_stats = fresh_meta.level_cache.spill_stats();
    let j1 = arena.max(chain, p_b).ok_or(Fail::Nodes)?;
    let j2 = arena.imax(j1, chain).ok_or(Fail::Nodes)?;
    let root = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    let resolved = super::level_params::resolve(
        &arena,
        &fresh_meta.sets,
        &mut fresh_meta.level_cache,
        fresh_meta.max_nodes,
        root,
    )?;
    let expected = ref_collect(&arena, root)?;
    match resolved {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert_eq!(fresh_meta.level_cache.spill_stats(), cap_stats);
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    let root_id = fresh_meta.level_params(&arena, root)?;
    assert_eq!(fresh_meta.sets.get(root_id), Some(expected.as_slice()));
    let reused_root = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    assert_eq!(fresh_meta.level_params(&arena, reused_root)?, root_id);
    assert_eq!(fresh_meta.level_cache.spill_attempts(), 1);
    Ok(())
}

fn build_adversarial_shared_dag(count: u32) -> Result<(LevelArena, LevelId, Vec<NameId>), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut base_leaves = Vec::new();
    for i in 1..=count {
        base_leaves.push(arena.param(NameId(i)).ok_or(Fail::Nodes)?);
    }
    let shared_s = balanced_max(&mut arena, &base_leaves)?;
    let mut derived = Vec::new();
    for i in 1..=count {
        let extra = arena
            .param(NameId(count.saturating_add(i)))
            .ok_or(Fail::Nodes)?;
        derived.push(arena.max(shared_s, extra).ok_or(Fail::Nodes)?);
    }
    let forward_tree = balanced_max(&mut arena, &derived)?;
    let mut reversed = derived.clone();
    reversed.reverse();
    let reverse_tree = balanced_max(&mut arena, &reversed)?;
    let root = arena.max(forward_tree, reverse_tree).ok_or(Fail::Nodes)?;
    let expected = ref_collect(&arena, root)?;
    assert_eq!(
        expected.len(),
        usize::try_from(count.saturating_mul(2)).unwrap_or(0)
    );
    Ok((arena, root, expected))
}

fn check_adversarial_none(
    base: &Meta<'static>,
    arena: &LevelArena,
    root: LevelId,
    expected: &[NameId],
    count: u32,
) -> Result<(), Code> {
    let mut none_meta = Meta::over(base, false);
    let (resolved, peak, fell_back) = super::level_params::walk_spill_measured(
        arena,
        &none_meta.sets,
        &mut none_meta.level_cache,
        none_meta.max_nodes,
        root,
    )?;
    assert!(fell_back, "{count}");
    assert!(
        peak <= super::level_params::transient_max_names(),
        "{count} {peak}"
    );
    assert_eq!(none_meta.level_cache.spill_stats(), (0, 0), "{count}");
    assert_eq!(none_meta.level_cache.spill_heap_bytes(), 0, "{count}");
    match resolved {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    let none_id = none_meta.level_params(arena, root)?;
    assert_eq!(none_meta.sets.get(none_id), Some(expected));
    assert_eq!(none_meta.level_cache.spill_heap_bytes(), 0, "{count}");

    let mut none_prod = Meta::over(base, false);
    let none_prod_id = none_prod.level_params(arena, root)?;
    assert_eq!(none_prod.sets.get(none_prod_id), Some(expected));
    assert_eq!(none_prod.level_cache.spill_stats(), (0, 0), "{count}");
    assert_eq!(none_prod.level_cache.spill_heap_bytes(), 0, "{count}");
    let (none_inter_sets, none_inter_names) = none_prod.level_cache.inter_stats();
    assert!(
        none_inter_sets > 0 && none_inter_sets <= 4096 && none_inter_names <= 65_536,
        "{count} {none_inter_sets} {none_inter_names}"
    );
    assert_eq!(none_prod.level_params(arena, root)?, none_prod_id);
    assert_eq!(none_prod.level_cache.spill_heap_bytes(), 0, "{count}");
    Ok(())
}

fn check_adversarial_exhausted(
    arena: &LevelArena,
    root: LevelId,
    expected: &[NameId],
    count: u32,
) -> Result<(), Code> {
    let mut full_meta = Meta::new(arena.len(), 64 * 1024 * 1024);
    assert!(full_meta.level_cache.force_spill_full_for_test());
    assert!(
        full_meta
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(full_meta.level_cache.spill_failed());
    assert_eq!(full_meta.level_cache.spill_attempts(), 1);
    let cap_stats = full_meta.level_cache.spill_stats();
    let (resolved_full, peak_full, fell_back_full) = super::level_params::walk_spill_measured(
        arena,
        &full_meta.sets,
        &mut full_meta.level_cache,
        full_meta.max_nodes,
        root,
    )?;
    assert!(fell_back_full, "{count}");
    assert!(
        peak_full <= super::level_params::transient_max_names(),
        "{count} {peak_full}"
    );
    assert_eq!(full_meta.level_cache.spill_stats(), cap_stats, "{count}");
    assert_eq!(full_meta.level_cache.spill_attempts(), 1, "{count}");
    match resolved_full {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, expected);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    let full_id = full_meta.level_params(arena, root)?;
    assert_eq!(full_meta.sets.get(full_id), Some(expected));
    assert_eq!(full_meta.level_cache.spill_attempts(), 1, "{count}");

    let mut full_prod = Meta::new(arena.len(), 64 * 1024 * 1024);
    assert!(full_prod.level_cache.force_spill_full_for_test());
    assert!(
        full_prod
            .level_cache
            .fill_spill_for_test(&[NameId(1)])
            .is_none()
    );
    assert!(full_prod.level_cache.spill_failed());
    assert_eq!(full_prod.level_cache.spill_attempts(), 1);
    let full_cap_stats = full_prod.level_cache.spill_stats();
    let full_prod_id = full_prod.level_params(arena, root)?;
    assert_eq!(full_prod.sets.get(full_prod_id), Some(expected));
    assert_eq!(
        full_prod.level_cache.spill_stats(),
        full_cap_stats,
        "{count}"
    );
    assert_eq!(full_prod.level_cache.spill_attempts(), 1, "{count}");
    let (full_inter_sets, full_inter_names) = full_prod.level_cache.inter_stats();
    assert!(
        full_inter_sets > 0 && full_inter_sets <= 4096 && full_inter_names <= 65_536,
        "{count} {full_inter_sets} {full_inter_names}"
    );
    assert_eq!(full_prod.level_params(arena, root)?, full_prod_id);
    assert_eq!(full_prod.level_cache.spill_attempts(), 1, "{count}");
    Ok(())
}

#[test]
fn adversarial_shared_dag_bounds_transient_owned_storage() -> Result<(), Code> {
    for count in [512_u32, 538] {
        let (arena, root, expected) = build_adversarial_shared_dag(count)?;
        let base = Meta::new(arena.len(), 64 * 1024 * 1024);
        check_adversarial_none(&base, &arena, root, &expected, count)?;
        check_adversarial_exhausted(&arena, root, &expected, count)?;
    }
    Ok(())
}

#[test]
fn spill_alloc_failure_latches_without_retry_and_falls_back_soundly() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    for i in 2..=512_u32 {
        let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        chain = arena.max(chain, p).ok_or(Fail::Nodes)?;
    }
    let p_a = arena.param(NameId(20_001)).ok_or(Fail::Nodes)?;
    let p_b = arena.param(NameId(20_002)).ok_or(Fail::Nodes)?;
    let j1 = arena.max(chain, p_a).ok_or(Fail::Nodes)?;
    let j2 = arena.imax(j1, chain).ok_or(Fail::Nodes)?;
    let root1 = arena.max(j2, j1).ok_or(Fail::Nodes)?;
    let root2 = arena.max(j2, p_b).ok_or(Fail::Nodes)?;
    let exp1 = ref_collect(&arena, root1)?;
    let exp2 = ref_collect(&arena, root2)?;

    let mut meta = Meta::new(arena.len(), 4 * 1024 * 1024);
    meta.level_cache.force_spill_alloc_fail_for_test();
    assert!(!meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r1 = super::level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root1,
    )?;
    match r1 {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp1);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert!(meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_attempts(), 1);
    assert_eq!(meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r2 = super::level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root2,
    )?;
    match r2 {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp2);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert_eq!(meta.level_cache.spill_attempts(), 1);
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let id2 = meta.level_params(&arena, root2)?;
    assert_eq!(meta.sets.get(id2), Some(exp2.as_slice()));
    assert_eq!(meta.level_cache.spill_attempts(), 1);

    meta.forget();
    assert!(!meta.level_cache.spill_failed());
    assert_eq!(meta.level_cache.spill_attempts(), 0);
    assert_eq!(meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(meta.level_cache.spill_heap_bytes(), 0);

    let r1_after = super::level_params::resolve(
        &arena,
        &meta.sets,
        &mut meta.level_cache,
        meta.max_nodes,
        root1,
    )?;
    match r1_after {
        super::Resolved::Owned(owned) => {
            assert_eq!(owned, exp1);
            assert_eq!(owned.capacity(), owned.len());
        }
        _ => return Err(Fail::Invalid.into()),
    }
    assert!(!meta.level_cache.spill_failed());
    assert!(meta.level_cache.spill_stats().0 > 0);
    assert!(meta.level_cache.spill_heap_bytes() > 0);
    Ok(())
}

#[test]
fn terms_clear_scratch_preserves_batch_level_cache_until_forget() -> Result<(), Code> {
    let mut arena = LevelArena::with_limits(Limits {
        max_depth: crate::limits::MAX_LEVEL_HEIGHT,
        max_nodes: 200_000,
        max_steps: 200_000,
    });
    let mut base_chain = arena.param(NameId(1)).ok_or(Fail::Nodes)?;
    for i in 2..=512_u32 {
        let p = arena.param(NameId(i)).ok_or(Fail::Nodes)?;
        base_chain = arena.max(base_chain, p).ok_or(Fail::Nodes)?;
    }
    let p_base = arena.param(NameId(30_001)).ok_or(Fail::Nodes)?;
    let base_root = arena.max(base_chain, p_base).ok_or(Fail::Nodes)?;

    let mut source = super::Source::new(4096);
    assert!(
        source
            .push_export(&arena, ExportNode::Sort(base_root))
            .is_some()
    );
    let base_spill = source.meta().level_cache.spill_stats();
    let base_heap = source.meta().level_cache.spill_heap_bytes();
    assert!(base_spill.0 > 0);
    assert!(base_heap > 0);

    let mut over_arena = arena.clone();
    let mut over_chain = over_arena.param(NameId(40_001)).ok_or(Fail::Nodes)?;
    for i in 2..=400_u32 {
        let p = over_arena
            .param(NameId(40_000_u32.saturating_add(i)))
            .ok_or(Fail::Nodes)?;
        over_chain = over_arena.max(over_chain, p).ok_or(Fail::Nodes)?;
    }
    let p_over = over_arena.param(NameId(50_001)).ok_or(Fail::Nodes)?;
    let over_root = over_arena.max(over_chain, p_over).ok_or(Fail::Nodes)?;

    let mut terms = super::Terms::new(&source, 4096, true, super::Spare::default());
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), 0);
    let _ = terms.make(&over_arena, Node::Sort(over_root))?;
    assert!(terms.scratch_len() > 0);
    let own_before = terms.meta.level_cache.own_len();
    let inter_before = terms.meta.level_cache.inter_stats();
    let spill_before = terms.meta.level_cache.spill_stats();
    let heap_before = terms.meta.level_cache.spill_heap_bytes();
    assert!(spill_before.0 > 0);
    assert!(heap_before > 0);

    terms.clear_scratch();
    assert_eq!(terms.scratch_len(), 0);
    assert_eq!(terms.meta.level_cache.own_len(), own_before);
    assert_eq!(terms.meta.level_cache.inter_stats(), inter_before);
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), heap_before);
    assert_eq!(source.meta().level_cache.spill_stats(), base_spill);
    assert_eq!(source.meta().level_cache.spill_heap_bytes(), base_heap);

    let rechecked = terms.meta.level_params(&over_arena, over_root)?;
    assert_eq!(
        terms.meta.sets.get(rechecked),
        Some(ref_collect(&over_arena, over_root)?.as_slice())
    );
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);

    terms.meta.level_cache.force_spill_alloc_fail_for_test();
    let p_fail = over_arena.param(NameId(50_002)).ok_or(Fail::Nodes)?;
    let fail_child = over_arena.max(over_chain, p_fail).ok_or(Fail::Nodes)?;
    let fail_succ = over_arena.succ(fail_child).ok_or(Fail::Nodes)?;
    let fail_root = over_arena.max(fail_succ, fail_child).ok_or(Fail::Nodes)?;
    let _ = terms.meta.level_params(&over_arena, fail_root)?;
    assert!(terms.meta.level_cache.spill_failed());
    assert_eq!(terms.meta.level_cache.spill_attempts(), 1);

    terms.clear_scratch();
    assert!(terms.meta.level_cache.spill_failed());
    assert_eq!(terms.meta.level_cache.spill_stats(), spill_before);

    terms.forget();
    assert_eq!(terms.meta.level_cache.own_len(), 0);
    assert_eq!(terms.meta.level_cache.inter_stats(), (0, 0));
    assert_eq!(terms.meta.level_cache.spill_stats(), (0, 0));
    assert_eq!(terms.meta.level_cache.spill_heap_bytes(), 0);
    assert!(!terms.meta.level_cache.spill_failed());
    assert_eq!(source.meta().level_cache.spill_stats(), base_spill);
    assert_eq!(source.meta().level_cache.spill_heap_bytes(), base_heap);
    Ok(())
}
