use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::layer::Layer;
use super::super::table::index;
use super::{Meta, Node, PARAMS_MAX};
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

    fn union(&mut self, a: u32, b: u32) -> Result<u32, Code> {
        if a == b || b == 0 {
            return Ok(a);
        }
        if a == 0 {
            return Ok(b);
        }
        let mut set = self.sets.get(a).ok_or(Fail::Invalid)?.to_vec();
        set.extend(self.sets.get(b).ok_or(Fail::Invalid)?);
        set.sort_unstable();
        set.dedup();
        self.param_set(set)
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
        let mut params = 0;
        for level in levels {
            let next = self.level_params(arena, level)?;
            params = self.union(params, next)?;
        }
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
