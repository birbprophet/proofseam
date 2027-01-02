mod adversarial_and_oom_test;
mod instances_and_prefixes_test;
mod range_and_fold_test;
mod reference_dfs_test;
mod spill_and_unions_test;

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::layer::Layer;
use super::super::table::index;
use super::{Meta, PARAMS_MAX};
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
        assert!(self.lists.add(id, levels.to_vec()).is_some());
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
        assert!(self.sets.add(id, set).is_some());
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
