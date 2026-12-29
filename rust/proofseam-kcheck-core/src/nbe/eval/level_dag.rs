use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::table::{Memo, pair};
use crate::level::{Level, LevelArena, LevelId, NameId};

const LEVEL_LOCAL_THRESHOLD: usize = 1 << 16;
const PARAM_MAP_THRESHOLD: usize = 16;

const HELD: usize = 16;

struct Stack<T> {
    held: [T; HELD],
    count: usize,
    rest: Vec<T>,
}

impl<T: Copy> Stack<T> {
    #[inline]
    const fn new(blank: T) -> Self {
        Self {
            held: [blank; HELD],
            count: 0,
            rest: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, value: T) -> Res<()> {
        if let Some(slot) = self.held.get_mut(self.count) {
            *slot = value;
            self.count = self.count.wrapping_add(1);
            return Ok(());
        }
        self.spill(value)
    }

    #[cold]
    #[inline(never)]
    fn spill(&mut self, value: T) -> Res<()> {
        self.spill_with(value, |rest| rest.try_reserve(1).is_ok())
    }

    fn spill_with(&mut self, value: T, reserve: impl FnOnce(&mut Vec<T>) -> bool) -> Res<()> {
        if !reserve(&mut self.rest) {
            return Err(Fail::Nodes.into());
        }
        self.rest.push(value);
        Ok(())
    }

    #[inline]
    fn pop(&mut self) -> Option<T> {
        if let Some(value) = self.rest.pop() {
            return Some(value);
        }
        let at = self.count.checked_sub(1)?;
        self.count = at;
        self.held.get(at).copied()
    }
}

#[derive(Clone, Copy)]
enum LevelStep {
    Visit(LevelId),
    Succ(LevelId),
    Max(LevelId),
    IMax(LevelId),
}

#[inline]
fn subst_param_name(
    name: NameId,
    names: &[NameId],
    args: &[LevelId],
    fallback: LevelId,
) -> LevelId {
    names
        .iter()
        .zip(args)
        .find_map(|(&param, &arg)| (param == name).then_some(arg))
        .unwrap_or(fallback)
}

fn param_map(names: &[NameId], args: &[LevelId]) -> BTreeMap<NameId, LevelId> {
    let mut bindings = BTreeMap::new();
    for (&param, &arg) in names.iter().zip(args) {
        bindings.entry(param).or_insert(arg);
    }
    bindings
}

#[inline]
fn cache_level(
    cache: &mut Memo,
    local: Option<&mut BTreeMap<LevelId, LevelId>>,
    cur: LevelId,
    root: u32,
    value: LevelId,
) {
    cache.keep(pair(cur.0, root), value.0);
    if let Some(map) = local {
        map.insert(cur, value);
    }
}

pub(super) fn subst(
    levels: &mut LevelArena,
    cache: &mut Memo,
    (level, root, enabled): (LevelId, u32, bool),
    names: &[NameId],
    args: &[LevelId],
) -> Res<LevelId> {
    if !enabled {
        return levels
            .subst_params(level, names, args)
            .ok_or_else(|| Fail::Nodes.into());
    }
    if names.len() != args.len() {
        return Err(Fail::Nodes.into());
    }
    if names.is_empty() {
        cache.keep(pair(level.0, root), level.0);
        return Ok(level);
    }
    subst_level_cached(levels, cache, level, root, names, args)
}

fn subst_level_cached(
    levels: &mut LevelArena,
    cache: &mut Memo,
    level: LevelId,
    root: u32,
    names: &[NameId],
    args: &[LevelId],
) -> Res<LevelId> {
    let key = pair(level.0, root);
    let node = levels.get(level).ok_or(Fail::Nodes)?;
    let quick = match node {
        Level::Zero => Some(level),
        Level::Param(name) => Some(subst_param_name(name, names, args, level)),
        Level::Succ(inner) => cache
            .find(pair(inner.0, root))
            .map(|entry| {
                let next = LevelId(entry);
                if next == inner {
                    Ok(level)
                } else {
                    levels.succ(next).ok_or(Fail::Nodes)
                }
            })
            .transpose()?,
        Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
            if let (Some(a_entry), Some(b_entry)) =
                (cache.find(pair(lhs.0, root)), cache.find(pair(rhs.0, root)))
            {
                let a = LevelId(a_entry);
                let b = LevelId(b_entry);
                Some(if (a, b) == (lhs, rhs) {
                    level
                } else if matches!(node, Level::Max(..)) {
                    levels.mk_max(a, b).ok_or(Fail::Nodes)?
                } else {
                    levels.mk_imax(a, b).ok_or(Fail::Nodes)?
                })
            } else {
                None
            }
        }
    };
    if let Some(value) = quick {
        cache.keep(key, value.0);
        return Ok(value);
    }
    subst_level_dag(levels, cache, level, root, names, args)
}

#[inline(never)]
fn subst_level_dag(
    levels: &mut LevelArena,
    cache: &mut Memo,
    level: LevelId,
    root: u32,
    names: &[NameId],
    args: &[LevelId],
) -> Res<LevelId> {
    let mut work = Stack::new(LevelStep::Visit(level));
    let mut values = Stack::new(level);
    work.push(LevelStep::Visit(level))?;
    let mut local: Option<BTreeMap<LevelId, LevelId>> = None;
    let mut bindings = None;
    let mut visited = 0_usize;
    while let Some(step) = work.pop() {
        match step {
            LevelStep::Visit(cur) => {
                if let Some(known) = local
                    .as_ref()
                    .and_then(|map| map.get(&cur).copied())
                    .or_else(|| cache.find(pair(cur.0, root)).map(LevelId))
                {
                    values.push(known)?;
                    continue;
                }
                visited = visited.saturating_add(1);
                if visited >= LEVEL_LOCAL_THRESHOLD && local.is_none() {
                    local = Some(BTreeMap::new());
                }
                let node = levels.get(cur).ok_or(Fail::Nodes)?;
                match node {
                    Level::Zero => {
                        cache_level(cache, local.as_mut(), cur, root, cur);
                        values.push(cur)?;
                    }
                    Level::Param(name) => {
                        let value = if names.len() <= PARAM_MAP_THRESHOLD {
                            subst_param_name(name, names, args, cur)
                        } else {
                            bindings
                                .get_or_insert_with(|| param_map(names, args))
                                .get(&name)
                                .copied()
                                .unwrap_or(cur)
                        };
                        cache_level(cache, local.as_mut(), cur, root, value);
                        values.push(value)?;
                    }
                    Level::Succ(inner) => {
                        work.push(LevelStep::Succ(cur))?;
                        work.push(LevelStep::Visit(inner))?;
                    }
                    Level::Max(lhs, rhs) => {
                        work.push(LevelStep::Max(cur))?;
                        work.push(LevelStep::Visit(lhs))?;
                        work.push(LevelStep::Visit(rhs))?;
                    }
                    Level::IMax(lhs, rhs) => {
                        work.push(LevelStep::IMax(cur))?;
                        work.push(LevelStep::Visit(lhs))?;
                        work.push(LevelStep::Visit(rhs))?;
                    }
                }
            }
            LevelStep::Succ(cur) => {
                let next = values.pop().ok_or(Fail::Invalid)?;
                let Some(Level::Succ(inner)) = levels.get(cur) else {
                    return Err(Fail::Invalid.into());
                };
                let value = if next == inner {
                    cur
                } else {
                    levels.succ(next).ok_or(Fail::Nodes)?
                };
                cache_level(cache, local.as_mut(), cur, root, value);
                values.push(value)?;
            }
            LevelStep::Max(cur) | LevelStep::IMax(cur) => {
                let is_max = matches!(step, LevelStep::Max(_));
                let a = values.pop().ok_or(Fail::Invalid)?;
                let b = values.pop().ok_or(Fail::Invalid)?;
                let (Level::Max(lhs, rhs) | Level::IMax(lhs, rhs)) =
                    levels.get(cur).ok_or(Fail::Nodes)?
                else {
                    return Err(Fail::Invalid.into());
                };
                let value = if (a, b) == (lhs, rhs) {
                    cur
                } else if is_max {
                    levels.mk_max(a, b).ok_or(Fail::Nodes)?
                } else {
                    levels.mk_imax(a, b).ok_or(Fail::Nodes)?
                };
                cache_level(cache, local.as_mut(), cur, root, value);
                values.push(value)?;
            }
        }
    }
    values.pop().ok_or_else(|| Fail::Invalid.into())
}

#[cfg(test)]
#[path = "level_dag_test.rs"]
mod level_dag_test;
