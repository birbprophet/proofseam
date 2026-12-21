use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::table::{HashMixer, InternTable, can_allocate_id};

const MAX_LEQ_DEPTH: u32 = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LevelId(pub u32);

#[derive(Clone, Debug)]
pub struct NameTable {
    names: Vec<String>,
    by_name: BTreeMap<String, NameId>,
}

impl Default for NameTable {
    fn default() -> Self {
        Self::new()
    }
}

impl NameTable {
    #[must_use]
    pub fn new() -> Self {
        let mut by_name = BTreeMap::new();
        by_name.insert(String::new(), NameId(0));
        Self {
            names: vec![String::new()],
            by_name,
        }
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.names.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: NameId) -> Option<&str> {
        let idx = usize::try_from(id.0).ok()?;
        self.names.get(idx).map(String::as_str)
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<NameId> {
        self.by_name.get(name).copied()
    }

    pub fn intern(&mut self, name: &str) -> Option<NameId> {
        if let Some(&existing) = self.by_name.get(name) {
            return Some(existing);
        }
        if !can_allocate_id(self.names.len()) {
            return None;
        }
        let raw = u32::try_from(self.names.len()).ok()?;
        let id = NameId(raw);
        let owned = name.to_string();
        self.names.push(owned.clone());
        self.by_name.insert(owned, id);
        Some(id)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Clone, Debug)]
pub struct LevelArena {
    nodes: Vec<Level>,
    intern: InternTable,
}

impl Default for LevelArena {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelArena {
    #[must_use]
    pub fn new() -> Self {
        let mut arena = Self {
            nodes: Vec::new(),
            intern: InternTable::new(),
        };
        let _ = arena.intern_node(Level::Zero);
        arena
    }

    #[must_use]
    pub const fn zero(&self) -> LevelId {
        LevelId(0)
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: LevelId) -> Option<Level> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.get(idx).copied()
    }

    pub fn succ(&mut self, inner: LevelId) -> Option<LevelId> {
        self.get(inner)?;
        self.intern_node(Level::Succ(inner))
    }

    pub fn max(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        self.get(lhs)?;
        self.get(rhs)?;
        self.intern_node(Level::Max(lhs, rhs))
    }

    pub fn imax(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        self.get(lhs)?;
        self.get(rhs)?;
        self.intern_node(Level::IMax(lhs, rhs))
    }

    pub fn param(&mut self, name: NameId) -> Option<LevelId> {
        self.intern_node(Level::Param(name))
    }

    #[must_use]
    pub fn is_nonzero(&self, id: LevelId) -> bool {
        match self.get(id) {
            Some(Level::Succ(_)) => true,
            Some(Level::Max(lhs, rhs)) => self.is_nonzero(lhs) || self.is_nonzero(rhs),
            Some(Level::IMax(_, rhs)) => self.is_nonzero(rhs),
            Some(Level::Zero | Level::Param(_)) | None => false,
        }
    }

    #[must_use]
    pub fn is_always_zero(&self, id: LevelId) -> bool {
        match self.get(id) {
            Some(Level::Zero) => true,
            Some(Level::Max(lhs, rhs)) => self.is_always_zero(lhs) && self.is_always_zero(rhs),
            Some(Level::IMax(_, rhs)) => self.is_always_zero(rhs),
            Some(Level::Succ(_) | Level::Param(_)) | None => false,
        }
    }

    pub fn mk_max(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        let a = self.normalize(lhs)?;
        let b = self.normalize(rhs)?;
        self.mk_max_normalized(a, b)
    }

    pub fn mk_imax(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        let a = self.normalize(lhs)?;
        let b = self.normalize(rhs)?;
        self.mk_imax_normalized(a, b)
    }

    pub fn normalize(&mut self, id: LevelId) -> Option<LevelId> {
        let node = self.get(id)?;
        match node {
            Level::Zero | Level::Param(_) => Some(id),
            Level::Succ(inner) => {
                let norm = self.normalize(inner)?;
                self.intern_node(Level::Succ(norm))
            }
            Level::Max(lhs, rhs) => {
                let a = self.normalize(lhs)?;
                let b = self.normalize(rhs)?;
                self.mk_max_normalized(a, b)
            }
            Level::IMax(lhs, rhs) => {
                let a = self.normalize(lhs)?;
                let b = self.normalize(rhs)?;
                self.mk_imax_normalized(a, b)
            }
        }
    }

    #[must_use]
    pub fn struct_eq(&self, lhs: LevelId, rhs: LevelId) -> bool {
        lhs == rhs
    }

    #[must_use]
    pub fn leq(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        let Some(a) = self.normalize(lhs) else {
            return false;
        };
        let Some(b) = self.normalize(rhs) else {
            return false;
        };
        self.geq_diff(b, a, 0, MAX_LEQ_DEPTH)
    }

    #[must_use]
    pub fn is_equiv(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        let Some(a) = self.normalize(lhs) else {
            return false;
        };
        let Some(b) = self.normalize(rhs) else {
            return false;
        };
        if a == b {
            return true;
        }
        self.geq_diff(a, b, 0, MAX_LEQ_DEPTH) && self.geq_diff(b, a, 0, MAX_LEQ_DEPTH)
    }

    #[must_use]
    pub fn is_zero_equiv(&mut self, id: LevelId) -> bool {
        let zero = self.zero();
        self.is_equiv(id, zero)
    }

    #[must_use]
    pub fn all_params_declared(&self, id: LevelId, declared: &[NameId]) -> bool {
        let mut stack = vec![id];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                return false;
            };
            match node {
                Level::Zero => {}
                Level::Param(name) => {
                    if !declared.contains(&name) {
                        return false;
                    }
                }
                Level::Succ(inner) => stack.push(inner),
                Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
            }
        }
        true
    }

    pub fn subst_params(
        &mut self,
        id: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> Option<LevelId> {
        if params.len() != args.len() {
            return None;
        }
        self.get(id)?;
        if params.is_empty() {
            return Some(id);
        }
        let mut memo: BTreeMap<LevelId, LevelId> = BTreeMap::new();
        let mut stack: Vec<(LevelId, bool)> = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            if memo.contains_key(&cur) {
                continue;
            }
            let node = self.get(cur)?;
            match node {
                Level::Zero => {
                    memo.insert(cur, cur);
                }
                Level::Param(name) => {
                    let mut mapped = cur;
                    for (idx, &param) in params.iter().enumerate() {
                        if param == name {
                            mapped = *args.get(idx)?;
                            break;
                        }
                    }
                    memo.insert(cur, mapped);
                }
                Level::Succ(inner) => {
                    if expanded {
                        let s_inner = *memo.get(&inner)?;
                        let res = if s_inner == inner {
                            cur
                        } else {
                            self.succ(s_inner)?
                        };
                        memo.insert(cur, res);
                    } else {
                        stack.push((cur, true));
                        if !memo.contains_key(&inner) {
                            stack.push((inner, false));
                        }
                    }
                }
                Level::Max(lhs, rhs) => {
                    if expanded {
                        let a = *memo.get(&lhs)?;
                        let b = *memo.get(&rhs)?;
                        let res = if a == lhs && b == rhs {
                            cur
                        } else {
                            self.mk_max(a, b)?
                        };
                        memo.insert(cur, res);
                    } else {
                        stack.push((cur, true));
                        if !memo.contains_key(&rhs) {
                            stack.push((rhs, false));
                        }
                        if !memo.contains_key(&lhs) {
                            stack.push((lhs, false));
                        }
                    }
                }
                Level::IMax(lhs, rhs) => {
                    if expanded {
                        let a = *memo.get(&lhs)?;
                        let b = *memo.get(&rhs)?;
                        let res = if a == lhs && b == rhs {
                            cur
                        } else {
                            self.mk_imax(a, b)?
                        };
                        memo.insert(cur, res);
                    } else {
                        stack.push((cur, true));
                        if !memo.contains_key(&rhs) {
                            stack.push((rhs, false));
                        }
                        if !memo.contains_key(&lhs) {
                            stack.push((lhs, false));
                        }
                    }
                }
            }
        }
        memo.get(&id).copied()
    }

    fn mk_max_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        if lhs == rhs {
            return Some(lhs);
        }
        if self.is_always_zero(lhs) {
            return Some(rhs);
        }
        if self.is_always_zero(rhs) {
            return Some(lhs);
        }
        if let (Some(Level::Succ(a)), Some(Level::Succ(b))) = (self.get(lhs), self.get(rhs)) {
            let inner = self.mk_max_normalized(a, b)?;
            return self.intern_node(Level::Succ(inner));
        }
        if self.geq_diff(lhs, rhs, 0, MAX_LEQ_DEPTH) {
            return Some(lhs);
        }
        if self.geq_diff(rhs, lhs, 0, MAX_LEQ_DEPTH) {
            return Some(rhs);
        }
        let (first, second) = if lhs.0 <= rhs.0 {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        self.intern_node(Level::Max(first, second))
    }

    fn mk_imax_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        if self.is_always_zero(rhs) {
            return Some(self.zero());
        }
        if self.is_nonzero(rhs) {
            return self.mk_max_normalized(lhs, rhs);
        }
        if lhs == rhs || lhs == self.zero() {
            return Some(rhs);
        }
        if let Some(Level::Succ(inner)) = self.get(lhs)
            && self.is_always_zero(inner)
        {
            return Some(rhs);
        }
        self.intern_node(Level::IMax(lhs, rhs))
    }

    fn geq_diff(&mut self, lhs: LevelId, rhs: LevelId, diff: i64, fuel: u32) -> bool {
        if lhs == rhs && diff >= 0 {
            return true;
        }
        let (Some(l_node), Some(r_node)) = (self.get(lhs), self.get(rhs)) else {
            return false;
        };
        if matches!(r_node, Level::Zero) && diff >= 0 {
            return true;
        }
        if matches!(l_node, Level::Zero) && self.is_always_zero(rhs) && diff >= 0 {
            return true;
        }
        if let Level::Succ(l_inner) = l_node {
            let Some(next_diff) = diff.checked_add(1) else {
                return false;
            };
            return self.geq_diff(l_inner, rhs, next_diff, fuel);
        }
        if let Level::Succ(r_inner) = r_node {
            let Some(next_diff) = diff.checked_sub(1) else {
                return false;
            };
            return self.geq_diff(lhs, r_inner, next_diff, fuel);
        }
        if let Level::Max(r1, r2) = r_node {
            return self.geq_diff(lhs, r1, diff, fuel) && self.geq_diff(lhs, r2, diff, fuel);
        }
        if let Level::IMax(r1, r2) = r_node {
            if self.is_always_zero(r2) {
                return diff >= 0;
            }
            if self.is_nonzero(r2) {
                return self.geq_diff(lhs, r1, diff, fuel) && self.geq_diff(lhs, r2, diff, fuel);
            }
            if let Some(Level::Param(p)) = self.get(r2)
                && fuel > 0
            {
                return self.split_param_geq(lhs, rhs, p, diff, fuel);
            }
            return self.geq_diff(lhs, r1, diff, fuel) && self.geq_diff(lhs, r2, diff, fuel);
        }
        if let Level::Max(l1, l2) = l_node {
            return self.geq_diff(l1, rhs, diff, fuel) || self.geq_diff(l2, rhs, diff, fuel);
        }
        if let Level::IMax(l1, l2) = l_node {
            if self.is_always_zero(l2) {
                return self.geq_diff(self.zero(), rhs, diff, fuel);
            }
            if self.is_nonzero(l2) {
                return self.geq_diff(l1, rhs, diff, fuel) || self.geq_diff(l2, rhs, diff, fuel);
            }
            if let Some(Level::Param(p)) = self.get(l2)
                && fuel > 0
            {
                return self.split_param_geq(lhs, rhs, p, diff, fuel);
            }
            return false;
        }
        false
    }

    fn split_param_geq(
        &mut self,
        lhs: LevelId,
        rhs: LevelId,
        param: NameId,
        diff: i64,
        fuel: u32,
    ) -> bool {
        let next_fuel = fuel.saturating_sub(1);
        let zero = self.zero();
        let Some(p_id) = self.param(param) else {
            return false;
        };
        let Some(p_succ) = self.succ(p_id) else {
            return false;
        };
        let (Some(l_zero), Some(r_zero)) = (
            self.subst_param(lhs, param, zero),
            self.subst_param(rhs, param, zero),
        ) else {
            return false;
        };
        if !self.geq_diff(l_zero, r_zero, diff, next_fuel) {
            return false;
        }
        let (Some(l_pos), Some(r_pos)) = (
            self.subst_param(lhs, param, p_succ),
            self.subst_param(rhs, param, p_succ),
        ) else {
            return false;
        };
        self.geq_diff(l_pos, r_pos, diff, next_fuel)
    }

    fn subst_param(
        &mut self,
        id: LevelId,
        target: NameId,
        replacement: LevelId,
    ) -> Option<LevelId> {
        let node = self.get(id)?;
        match node {
            Level::Zero => Some(id),
            Level::Param(name) => Some(if name == target { replacement } else { id }),
            Level::Succ(inner) => {
                let s = self.subst_param(inner, target, replacement)?;
                self.intern_node(Level::Succ(s))
            }
            Level::Max(lhs, rhs) => {
                let a = self.subst_param(lhs, target, replacement)?;
                let b = self.subst_param(rhs, target, replacement)?;
                self.mk_max_normalized(a, b)
            }
            Level::IMax(lhs, rhs) => {
                let a = self.subst_param(lhs, target, replacement)?;
                let b = self.subst_param(rhs, target, replacement)?;
                self.mk_imax_normalized(a, b)
            }
        }
    }

    fn intern_node(&mut self, node: Level) -> Option<LevelId> {
        let hash = hash_level(node);
        let nodes = &self.nodes;
        if let Some(existing) = self.intern.find(hash, |id| {
            usize::try_from(id)
                .ok()
                .and_then(|idx| nodes.get(idx))
                .copied()
                == Some(node)
        }) {
            return Some(LevelId(existing));
        }
        if !can_allocate_id(self.nodes.len()) {
            return None;
        }
        let id = u32::try_from(self.nodes.len()).ok()?;
        self.nodes.push(node);
        let nodes_ref = &self.nodes;
        if !self.intern.insert(id, hash, |existing| {
            usize::try_from(existing)
                .ok()
                .and_then(|idx| nodes_ref.get(idx))
                .copied()
                .map_or(0, hash_level)
        }) {
            self.nodes.pop();
            return None;
        }
        Some(LevelId(id))
    }
}

fn hash_level(node: Level) -> u64 {
    let mut mixer = HashMixer::new(0x004c_4556_454c_u64);
    match node {
        Level::Zero => mixer.mix_u8(0),
        Level::Succ(inner) => {
            mixer.mix_u8(1);
            mixer.mix_u32(inner.0);
        }
        Level::Max(lhs, rhs) => {
            mixer.mix_u8(2);
            mixer.mix_u32(lhs.0);
            mixer.mix_u32(rhs.0);
        }
        Level::IMax(lhs, rhs) => {
            mixer.mix_u8(3);
            mixer.mix_u32(lhs.0);
            mixer.mix_u32(rhs.0);
        }
        Level::Param(name) => {
            mixer.mix_u8(4);
            mixer.mix_u32(name.0);
        }
    }
    mixer.finish()
}

#[cfg(test)]
mod tests {
    use super::{LevelArena, NameId};

    #[test]
    fn hash_consing_deduplicates_levels() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let z = arena.zero();
        let s1 = arena.succ(z).ok_or("succ failed")?;
        let s2 = arena.succ(z).ok_or("succ failed")?;
        assert_eq!(s1, s2);
        let p0 = arena.param(NameId(0)).ok_or("param failed")?;
        let p0_dup = arena.param(NameId(0)).ok_or("param dup failed")?;
        let p1 = arena.param(NameId(1)).ok_or("param 1 failed")?;
        assert_eq!(p0, p0_dup);
        assert_ne!(p0, p1);
        let m1 = arena.mk_max(p0, p1).ok_or("mk_max failed")?;
        let m2 = arena.mk_max(p1, p0).ok_or("mk_max comm failed")?;
        assert!(arena.struct_eq(m1, m2));
        Ok(())
    }

    #[test]
    fn normalization_and_nonzero_laws() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let z = arena.zero();
        let one = arena.succ(z).ok_or("succ failed")?;
        let u = arena.param(NameId(0)).ok_or("u failed")?;
        let v = arena.param(NameId(1)).ok_or("v failed")?;
        let u_succ = arena.succ(u).ok_or("u+1 failed")?;
        let v_succ = arena.succ(v).ok_or("v+1 failed")?;

        assert!(!arena.is_nonzero(z));
        assert!(!arena.is_nonzero(u));
        assert!(arena.is_nonzero(one));
        assert!(arena.is_nonzero(u_succ));
        let max_u_one = arena.max(u, one).ok_or("max failed")?;
        let imax_u_one = arena.imax(u, one).ok_or("imax failed")?;
        let imax_one_u = arena.imax(one, u).ok_or("imax failed")?;
        assert!(arena.is_nonzero(max_u_one));
        assert!(arena.is_nonzero(imax_u_one));
        assert!(!arena.is_nonzero(imax_one_u));

        assert_eq!(arena.mk_imax(u, z), Some(z));
        assert_eq!(arena.mk_imax(z, u), Some(u));
        assert_eq!(arena.mk_imax(one, u), Some(u));
        assert_eq!(arena.mk_imax(u, u), Some(u));
        assert_eq!(arena.mk_max(u, z), Some(u));
        assert_eq!(arena.mk_max(z, u), Some(u));
        assert_eq!(arena.mk_max(u, u), Some(u));
        assert_eq!(arena.mk_max(u, u_succ), Some(u_succ));

        let imax_nonzero = arena.mk_imax(u, v_succ).ok_or("imax_nz failed")?;
        let max_uv_succ = arena.mk_max(u, v_succ).ok_or("max_uvs failed")?;
        assert_eq!(imax_nonzero, max_uv_succ);
        Ok(())
    }

    #[test]
    fn leq_and_equiv_laws() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let z = arena.zero();
        let u = arena.param(NameId(0)).ok_or("u failed")?;
        let v = arena.param(NameId(1)).ok_or("v failed")?;
        let u_succ = arena.succ(u).ok_or("u+1 failed")?;
        let max_uv = arena.max(u, v).ok_or("max failed")?;
        let max_vu = arena.max(v, u).ok_or("max failed")?;
        let imax_uv = arena.imax(u, v).ok_or("imax failed")?;
        let v_succ = arena.succ(v).ok_or("v+1 failed")?;
        let imax_u_vs = arena.imax(u, v_succ).ok_or("imax failed")?;
        let max_u_vs = arena.max(u, v_succ).ok_or("max failed")?;

        assert!(arena.leq(z, u));
        assert!(arena.leq(u, u));
        assert!(arena.leq(u, u_succ));
        assert!(!arena.leq(u_succ, u));
        assert!(arena.leq(u, max_uv));
        assert!(arena.leq(v, max_uv));
        assert!(arena.is_equiv(max_uv, max_vu));
        assert!(arena.leq(imax_uv, max_uv));
        assert!(!arena.leq(max_uv, imax_uv));
        assert!(arena.is_equiv(imax_u_vs, max_u_vs));
        assert!(!arena.leq(u, v));
        Ok(())
    }
}
