use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::limits::{DEFAULT_MAX_NODES, Limits, MAX_LEVEL_HEIGHT, payload_limit};
use crate::table::{Entry, HashMixer, InternTable, hash_words, pair_key};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LevelId(pub u32);

#[derive(Clone, Debug)]
pub struct NameTable {
    data: String,
    offsets: Vec<usize>,
    by_name: InternTable,
    max_bytes: usize,
}

impl Default for NameTable {
    fn default() -> Self {
        Self::new()
    }
}

impl NameTable {
    #[must_use]
    pub fn new() -> Self {
        Self::with_max_bytes(payload_limit(DEFAULT_MAX_NODES))
    }

    #[must_use]
    pub fn with_max_bytes(max_bytes: usize) -> Self {
        let mut table = Self {
            data: String::new(),
            offsets: vec![0],
            by_name: InternTable::new(),
            max_bytes,
        };
        let _ = table.intern("");
        table
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn get(&self, id: NameId) -> Option<&str> {
        let idx = usize::try_from(id.0).ok()?;
        let start = *self.offsets.get(idx)?;
        let end = *self.offsets.get(idx.checked_add(1)?)?;
        self.data.get(start..end)
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<NameId> {
        self.by_name
            .find(hash_name(name), |id| self.get(NameId(id)) == Some(name))
            .map(NameId)
    }

    pub fn intern(&mut self, name: &str) -> Option<NameId> {
        let hash = hash_name(name);
        let len = self.len();
        let data = &self.data;
        let offsets = &self.offsets;
        let entry = self.by_name.entry_by(len, hash, |id| {
            let Some(idx) = usize::try_from(id).ok() else {
                return false;
            };
            let Some(&start) = offsets.get(idx) else {
                return false;
            };
            let Some(&end) = idx.checked_add(1).and_then(|next| offsets.get(next)) else {
                return false;
            };
            data.get(start..end) == Some(name)
        })?;
        match entry {
            Entry::Occupied(id) => Some(NameId(id)),
            Entry::Vacant(slot) => {
                let bytes = self.data.len().checked_add(name.len())?;
                if bytes > self.max_bytes {
                    return None;
                }
                let id = u32::try_from(len).ok()?;
                self.by_name.occupy(slot, id)?;
                self.data.push_str(name);
                self.offsets.push(self.data.len());
                Some(NameId(id))
            }
        }
    }

    pub fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.intern(name)
    }
}

fn hash_name(name: &str) -> u64 {
    let mut mixer = HashMixer::new(0x4e41_4d45);
    mixer.mix_bytes(name.as_bytes());
    mixer.finish()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Clone, Copy, Debug)]
struct LevelMeta {
    height: u32,
    nonzero: bool,
    zero: bool,
    has_param: bool,
}

#[derive(Clone, Copy)]
enum LeqBound {
    Exact(u32),
    Impossible,
    Below(u32),
}

impl LeqBound {
    const fn fail_below(self, min_needed: u32) -> Option<Self> {
        match self {
            Self::Impossible => Some(Self::Impossible),
            Self::Below(limit) if min_needed >= limit => Some(Self::Below(limit)),
            Self::Exact(max_off) if max_off < min_needed => {
                Some(Self::Below(max_off.saturating_add(1)))
            }
            _ => None,
        }
    }

    fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact(left), Self::Exact(right)) => Self::Exact(left.min(right)),
            (Self::Impossible, _) | (_, Self::Impossible) => Self::Impossible,
            (Self::Below(left), Self::Below(right)) => Self::Below(left.min(right)),
            (Self::Below(limit), Self::Exact(max_off))
            | (Self::Exact(max_off), Self::Below(limit)) => {
                Self::Below(limit.min(max_off.saturating_add(1)))
            }
        }
    }
}

struct LeqMemo {
    rhs: LevelId,
    rhs_shared: bool,
    track_leaf_params: bool,
    imax_params: BTreeSet<NameId>,
    leaf_params: BTreeSet<NameId>,
    rhs_direct: BTreeMap<LevelId, u32>,
    lhs_succ: BTreeMap<LevelId, bool>,
    lhs_valid: BTreeMap<LevelId, bool>,
    positive: Vec<NameId>,
    pos_ids: BTreeMap<Vec<NameId>, u32>,
    leq: BTreeMap<(LevelId, u32), LeqBound>,
    leq_lt: BTreeMap<(LevelId, u32), u32>,
    covers_max: BTreeMap<(LevelId, Option<NameId>, u32), Option<u32>>,
}

impl LeqMemo {
    fn push_positive(&mut self, param: NameId, current_id: u32) -> Option<(u32, Option<usize>)> {
        let relevant = self.imax_params.contains(&param)
            || (self.track_leaf_params && self.leaf_params.contains(&param));
        if !relevant {
            return Some((current_id, None));
        }
        let Err(idx) = self.positive.binary_search(&param) else {
            return Some((current_id, None));
        };
        self.positive.insert(idx, param);
        if let Some(&id) = self.pos_ids.get(&self.positive) {
            return Some((id, Some(idx)));
        }
        let Some(next_id) = u32::try_from(self.pos_ids.len()).ok() else {
            self.positive.remove(idx);
            return None;
        };
        self.pos_ids.insert(self.positive.clone(), next_id);
        Some((next_id, Some(idx)))
    }
}

const UNKNOWN: LevelId = LevelId(u32::MAX);

#[derive(Clone, Debug)]
pub struct LevelArena {
    nodes: Vec<Level>,
    meta: Vec<LevelMeta>,
    normal: Vec<LevelId>,
    normal_log: Vec<LevelId>,
    intern: InternTable,
    max_nodes: u32,
    max_height: u32,
    fuel: u64,
    exhausted: bool,
}

impl Default for LevelArena {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelArena {
    #[must_use]
    pub fn new() -> Self {
        Self::with_limits(Limits::DEFAULT)
    }

    #[must_use]
    pub fn with_limits(limits: Limits) -> Self {
        let mut arena = Self {
            nodes: Vec::new(),
            meta: Vec::new(),
            normal: Vec::new(),
            normal_log: Vec::new(),
            intern: InternTable::new(),
            max_nodes: limits.max_nodes.max(1),
            max_height: limits.max_depth.min(MAX_LEVEL_HEIGHT),
            fuel: limits.max_steps,
            exhausted: false,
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

    pub(crate) const fn refuel(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.exhausted = false;
    }

    #[must_use]
    pub const fn exhausted(&self) -> bool {
        self.exhausted
    }

    const fn burn(&mut self) -> bool {
        if self.fuel == 0 {
            self.exhausted = true;
            return false;
        }
        self.fuel = self.fuel.saturating_sub(1);
        !self.exhausted
    }

    pub fn rollback(&mut self, len: usize) -> Option<()> {
        self.intern
            .rollback(&mut self.nodes, len, |&node| hash_level(node))?;
        self.meta.truncate(len);
        self.normal.truncate(len);
        for id in self.normal_log.drain(..) {
            if let Some(slot) = usize::try_from(id.0)
                .ok()
                .and_then(|idx| self.normal.get_mut(idx))
                && usize::try_from(slot.0).is_ok_and(|idx| idx >= len)
            {
                *slot = UNKNOWN;
            }
        }
        Some(())
    }

    fn get_meta(&self, id: LevelId) -> Option<LevelMeta> {
        self.meta.get(usize::try_from(id.0).ok()?).copied()
    }

    #[must_use]
    pub fn is_nonzero(&self, id: LevelId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.nonzero)
    }

    #[must_use]
    pub fn is_always_zero(&self, id: LevelId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.zero)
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
        let idx = usize::try_from(id.0).ok()?;
        let known = *self.normal.get(idx)?;
        if known != UNKNOWN {
            return Some(known);
        }
        if !self.burn() {
            return None;
        }
        let normal = self.normalize_node(id)?;
        *self.normal.get_mut(idx)? = normal;
        self.normal_log.push(id);
        Some(normal)
    }

    fn normalize_node(&mut self, id: LevelId) -> Option<LevelId> {
        match self.get(id)? {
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
        let (Some(a), Some(b)) = (self.normalize(lhs), self.normalize(rhs)) else {
            self.exhausted = true;
            return false;
        };
        self.leq_normalized(a, b)
    }

    #[must_use]
    pub fn is_equiv(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        if lhs == rhs {
            return true;
        }
        let (Some(a), Some(b)) = (self.normalize(lhs), self.normalize(rhs)) else {
            self.exhausted = true;
            return false;
        };
        if a == b {
            return true;
        }
        self.leq_normalized(b, a) && self.leq_normalized(a, b)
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
        if params.is_empty() || !self.get_meta(id)?.has_param {
            return Some(id);
        }
        let mut memo: BTreeMap<LevelId, LevelId> = BTreeMap::new();
        let mut stack = vec![id];
        while let Some(&cur) = stack.last() {
            let value = match self.get(cur)? {
                Level::Zero => cur,
                Level::Param(name) => params
                    .iter()
                    .zip(args)
                    .find_map(|(&param, &arg)| (param == name).then_some(arg))
                    .unwrap_or(cur),
                Level::Succ(inner) => {
                    let Some(&next) = memo.get(&inner) else {
                        stack.push(inner);
                        continue;
                    };
                    self.succ(next)?
                }
                Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                    let (Some(&a), Some(&b)) = (memo.get(&lhs), memo.get(&rhs)) else {
                        stack.extend([lhs, rhs]);
                        continue;
                    };
                    if (a, b) == (lhs, rhs) {
                        cur
                    } else if matches!(self.get(cur), Some(Level::Max(..))) {
                        self.mk_max(a, b)?
                    } else {
                        self.mk_imax(a, b)?
                    }
                }
            };
            memo.insert(cur, value);
            stack.pop();
        }
        memo.get(&id).copied()
    }

    fn mk_max_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        if !self.burn() {
            return None;
        }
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
        if self.leq_normalized(rhs, lhs) {
            return Some(lhs);
        }
        if self.leq_normalized(lhs, rhs) {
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
        if !self.burn() {
            return None;
        }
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
        match self.get(rhs)? {
            Level::Max(b, c) => {
                let ab = self.mk_imax_normalized(lhs, b)?;
                let ac = self.mk_imax_normalized(lhs, c)?;
                self.mk_max_normalized(ab, ac)
            }
            Level::IMax(b, c) => {
                let ab = self.mk_max_normalized(lhs, b)?;
                self.mk_imax_normalized(ab, c)
            }
            Level::Param(_) => self.intern_node(Level::IMax(lhs, rhs)),
            Level::Zero | Level::Succ(_) => None,
        }
    }

    fn leq_normalized(&mut self, mut lhs: LevelId, mut rhs: LevelId) -> bool {
        let mut offset = 0_u32;
        loop {
            if !self.burn() {
                return false;
            }
            if lhs == rhs && offset == 0 {
                return true;
            }
            match (self.get(lhs), self.get(rhs)) {
                (Some(Level::Zero), _) if offset == 0 => return self.burn(),
                (_, Some(Level::Zero)) if offset > 0 => return false,
                (Some(Level::Param(left_p)), Some(Level::Param(right_p))) => {
                    return left_p == right_p && offset == 0;
                }
                (Some(Level::Succ(inner)), _) => {
                    let Some(next) = offset.checked_add(1) else {
                        return false;
                    };
                    lhs = inner;
                    offset = next;
                }
                (_, Some(Level::Succ(inner))) if offset > 0 && offset < u32::MAX => {
                    rhs = inner;
                    offset = offset.saturating_sub(1);
                }
                (Some(Level::Param(_)), Some(Level::Succ(inner))) if offset == 0 => {
                    rhs = inner;
                }
                (Some(Level::Param(_)), Some(Level::Zero)) | (None, _) | (_, None) => return false,
                _ => break,
            }
        }
        let Some(mut memo) = self.build_leq_memo(lhs, rhs, offset) else {
            return false;
        };
        self.leq_offset(lhs, offset, 0, &mut memo)
    }

    fn build_leq_memo(
        &mut self,
        lhs: LevelId,
        rhs: LevelId,
        initial_offset: u32,
    ) -> Option<LeqMemo> {
        let mut rhs_shared = false;
        let mut imax_params = BTreeSet::new();
        let mut leaf_params = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut stack = vec![rhs];
        while let Some(cur) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if !visited.insert(cur) {
                if matches!(
                    self.get(cur),
                    Some(Level::Succ(_) | Level::Max(..) | Level::IMax(..))
                ) {
                    rhs_shared = true;
                }
                continue;
            }
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    leaf_params.insert(param);
                }
                Some(Level::Succ(inner)) => {
                    stack.push(inner);
                }
                Some(Level::Max(left, right)) => {
                    stack.push(left);
                    stack.push(right);
                }
                Some(Level::IMax(body, guard)) => {
                    if let Some(Level::Param(param)) = self.get(guard) {
                        imax_params.insert(param);
                        stack.push(body);
                        stack.push(guard);
                    }
                }
                Some(Level::Zero) | None => {}
            }
        }
        let mut rhs_direct = BTreeMap::new();
        let mut pending = BTreeMap::new();
        pending.insert(rhs, 0_u32);
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            rhs_direct.insert(cur, off);
            match self.get(cur) {
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1) {
                        let slot = pending.entry(inner).or_insert(next);
                        if next > *slot {
                            *slot = next;
                        }
                    }
                }
                Some(Level::Max(left, right)) => {
                    for child in [left, right] {
                        let slot = pending.entry(child).or_insert(off);
                        if off > *slot {
                            *slot = off;
                        }
                    }
                }
                _ => {}
            }
        }
        let mut pos_ids = BTreeMap::new();
        pos_ids.insert(Vec::new(), 0_u32);
        let mut memo = LeqMemo {
            rhs,
            rhs_shared,
            track_leaf_params: initial_offset > 0,
            imax_params,
            leaf_params,
            rhs_direct,
            lhs_succ: BTreeMap::new(),
            lhs_valid: BTreeMap::new(),
            positive: Vec::new(),
            pos_ids,
            leq: BTreeMap::new(),
            leq_lt: BTreeMap::new(),
            covers_max: BTreeMap::new(),
        };
        if !memo.track_leaf_params {
            memo.track_leaf_params = self.lhs_has_succ(lhs, &mut memo)?;
        }
        Some(memo)
    }

    fn lhs_has_succ(&mut self, id: LevelId, memo: &mut LeqMemo) -> Option<bool> {
        if let Some(&has) = memo.lhs_succ.get(&id) {
            return Some(has);
        }
        let mut stack = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if memo.lhs_succ.contains_key(&cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                memo.lhs_succ.insert(cur, false);
                continue;
            };
            match node {
                Level::Zero | Level::Param(_) => {
                    memo.lhs_succ.insert(cur, false);
                }
                Level::Succ(_) => {
                    memo.lhs_succ.insert(cur, true);
                }
                Level::Max(left, right) | Level::IMax(left, right) => {
                    if expanded {
                        let has = memo.lhs_succ.get(&left).copied().unwrap_or(false)
                            || memo.lhs_succ.get(&right).copied().unwrap_or(false);
                        memo.lhs_succ.insert(cur, has);
                    } else {
                        stack.push((cur, true));
                        stack.push((left, false));
                        stack.push((right, false));
                    }
                }
            }
        }
        Some(memo.lhs_succ.get(&id).copied().unwrap_or(false))
    }

    fn lhs_is_well_formed(&mut self, id: LevelId, memo: &mut LeqMemo) -> Option<bool> {
        if let Some(&ok) = memo.lhs_valid.get(&id) {
            return Some(ok);
        }
        let mut stack = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if memo.lhs_valid.contains_key(&cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                memo.lhs_valid.insert(cur, false);
                continue;
            };
            match node {
                Level::Zero | Level::Param(_) => {
                    memo.lhs_valid.insert(cur, true);
                }
                Level::Succ(inner) => {
                    if expanded {
                        let ok = memo.lhs_valid.get(&inner).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((inner, false));
                    }
                }
                Level::Max(left, right) => {
                    if expanded {
                        let ok = memo.lhs_valid.get(&left).copied().unwrap_or(false)
                            && memo.lhs_valid.get(&right).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((left, false));
                        stack.push((right, false));
                    }
                }
                Level::IMax(body, guard) => {
                    if !matches!(self.get(guard), Some(Level::Param(_))) {
                        memo.lhs_valid.insert(cur, false);
                        continue;
                    }
                    if expanded {
                        let ok = memo.lhs_valid.get(&body).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((body, false));
                    }
                }
            }
        }
        Some(memo.lhs_valid.get(&id).copied().unwrap_or(false))
    }

    fn leq_offset(&mut self, lhs: LevelId, offset: u32, pos_id: u32, memo: &mut LeqMemo) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == memo.rhs && offset == 0 {
            return true;
        }
        if offset > 0 && !memo.track_leaf_params {
            let Some(mut full_memo) = self.build_leq_memo(lhs, memo.rhs, offset) else {
                return false;
            };
            full_memo.positive.clone_from(&memo.positive);
            full_memo.pos_ids.clear();
            full_memo.pos_ids.insert(full_memo.positive.clone(), 0_u32);
            return self.leq_offset(lhs, offset, 0, &mut full_memo);
        }
        if memo
            .rhs_direct
            .get(&lhs)
            .is_some_and(|&r_off| offset <= r_off)
            && self
                .get_meta(lhs)
                .and_then(|meta| offset.checked_add(meta.height))
                .is_some()
        {
            let Some(well_formed) = self.lhs_is_well_formed(lhs, memo) else {
                return false;
            };
            if well_formed {
                return true;
            }
        }
        matches!(
            self.leq_max_offset(lhs, pos_id, offset, memo),
            Some(LeqBound::Exact(max_off)) if offset <= max_off
        )
    }

    fn leq_max_offset(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        min_needed: u32,
        memo: &mut LeqMemo,
    ) -> Option<LeqBound> {
        if !self.burn() {
            return None;
        }
        if lhs == memo.rhs {
            return Some(LeqBound::Exact(0));
        }
        let key = (lhs, pos_id);
        if let Some(&cached) = memo.leq.get(&key) {
            return Some(cached);
        }
        if let Some(&lt) = memo.leq_lt.get(&key)
            && min_needed >= lt
        {
            return Some(LeqBound::Below(lt));
        }
        let out = match self.get(lhs) {
            Some(Level::Zero) => {
                if memo.track_leaf_params {
                    self.covers_max_offset(memo.rhs, None, pos_id, memo)
                        .map(LeqBound::Exact)
                } else {
                    Some(LeqBound::Exact(0))
                }
            }
            Some(Level::Param(param)) => self.covers_param_bound(param, pos_id, memo),
            Some(Level::Succ(inner)) => {
                let Some(inner_min) = min_needed.checked_add(1) else {
                    return Some(LeqBound::Below(u32::MAX));
                };
                self.leq_max_offset(inner, pos_id, inner_min, memo)
                    .map(|bound| match bound {
                        LeqBound::Exact(m) => m
                            .checked_sub(1)
                            .map_or(LeqBound::Impossible, LeqBound::Exact),
                        LeqBound::Impossible => LeqBound::Impossible,
                        LeqBound::Below(k) => k
                            .checked_sub(1)
                            .map_or(LeqBound::Impossible, LeqBound::Below),
                    })
            }
            Some(Level::Max(left, right)) => {
                let first = self.leq_max_offset(left, pos_id, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    Some(early)
                } else {
                    let second = self.leq_max_offset(right, pos_id, min_needed, memo)?;
                    Some(first.combine(second))
                }
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return Some(LeqBound::Impossible);
                };
                let first = self.leq_max_offset(guard, pos_id, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    Some(early)
                } else {
                    let Some((next_pos_id, inserted)) = memo.push_positive(param, pos_id) else {
                        self.exhausted = true;
                        return None;
                    };
                    let second = self.leq_max_offset(body, next_pos_id, min_needed, memo);
                    if let Some(idx) = inserted {
                        memo.positive.remove(idx);
                    }
                    Some(first.combine(second?))
                }
            }
            None => Some(LeqBound::Impossible),
        };
        if !self.exhausted
            && let Some(bound) = out
        {
            match bound {
                LeqBound::Exact(_) | LeqBound::Impossible => {
                    memo.leq.insert(key, bound);
                }
                LeqBound::Below(k) => {
                    let slot = memo.leq_lt.entry(key).or_insert(k);
                    if k < *slot {
                        *slot = k;
                    }
                }
            }
        }
        out
    }

    fn covers_param_bound(
        &mut self,
        param: NameId,
        pos_id: u32,
        memo: &mut LeqMemo,
    ) -> Option<LeqBound> {
        if !memo.track_leaf_params {
            return if memo.rhs_shared {
                let target = self.covers_max_offset(memo.rhs, Some(param), pos_id, memo);
                if self.exhausted {
                    return None;
                }
                Some(if target.is_some() {
                    LeqBound::Exact(0)
                } else {
                    LeqBound::Impossible
                })
            } else {
                let ok = self.covers(memo.rhs, Some(param), 0, &memo.positive);
                if self.exhausted {
                    return None;
                }
                Some(if ok {
                    LeqBound::Exact(0)
                } else {
                    LeqBound::Impossible
                })
            };
        }
        let base = self.covers_max_offset(memo.rhs, None, pos_id, memo)?;
        let target = self.covers_max_offset(memo.rhs, Some(param), pos_id, memo);
        if self.exhausted {
            return None;
        }
        Some(target.map_or(LeqBound::Impossible, |target_off| {
            LeqBound::Exact(base.min(target_off))
        }))
    }

    fn covers_max_offset(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        pos_id: u32,
        memo: &mut LeqMemo,
    ) -> Option<u32> {
        if !self.burn() {
            return None;
        }
        let key = (rhs, unbounded, pos_id);
        if let Some(&cached) = memo.covers_max.get(&key) {
            return cached;
        }
        let out = match self.get(rhs) {
            Some(Level::Param(p)) => unbounded.map_or_else(
                || Some(u32::from(memo.positive.binary_search(&p).is_ok())),
                |target| (p == target).then_some(0),
            ),
            Some(Level::Succ(inner)) => self
                .covers_max_offset(inner, unbounded, pos_id, memo)
                .map(|d| d.saturating_add(1)),
            Some(Level::Max(left, right)) => {
                let da = self.covers_max_offset(left, unbounded, pos_id, memo);
                if self.exhausted {
                    return None;
                }
                let db = self.covers_max_offset(right, unbounded, pos_id, memo);
                if self.exhausted {
                    return None;
                }
                match (da, db) {
                    (Some(first), Some(second)) => Some(first.max(second)),
                    (first, None) => first,
                    (None, second) => second,
                }
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return unbounded.is_none().then_some(0);
                };
                if unbounded != Some(param) && memo.positive.binary_search(&param).is_err() {
                    unbounded.is_none().then_some(0)
                } else {
                    let da = self.covers_max_offset(body, unbounded, pos_id, memo);
                    if self.exhausted {
                        return None;
                    }
                    let db = unbounded.map_or_else(
                        || Some(u32::from(memo.positive.binary_search(&param).is_ok())),
                        |target| (param == target).then_some(0),
                    );
                    match (da, db) {
                        (Some(first), Some(second)) => Some(first.max(second)),
                        (first, None) => first,
                        (None, second) => second,
                    }
                }
            }
            Some(Level::Zero) | None => unbounded.is_none().then_some(0),
        };
        if !self.exhausted {
            memo.covers_max.insert(key, out);
        }
        out
    }

    fn covers(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        offset: u32,
        positive: &[NameId],
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if unbounded.is_none() && offset == 0 {
            return true;
        }
        match self.get(rhs) {
            Some(Level::Param(p)) => unbounded.map_or_else(
                || offset == 1 && positive.contains(&p),
                |target| p == target && offset == 0,
            ),
            Some(Level::Succ(inner)) => {
                self.covers(inner, unbounded, offset.saturating_sub(1), positive)
            }
            Some(Level::Max(a, b)) => {
                self.covers(a, unbounded, offset, positive)
                    || self.covers(b, unbounded, offset, positive)
            }
            Some(Level::IMax(a, b)) => {
                let Some(Level::Param(p)) = self.get(b) else {
                    return false;
                };
                (unbounded == Some(p) || positive.contains(&p))
                    && (self.covers(a, unbounded, offset, positive)
                        || self.covers(b, unbounded, offset, positive))
            }
            Some(Level::Zero) | None => false,
        }
    }

    fn intern_node(&mut self, node: Level) -> Option<LevelId> {
        match self.intern.entry(&self.nodes, &node, |&v| hash_level(v))? {
            Entry::Occupied(id) => Some(LevelId(id)),
            Entry::Vacant(slot) => {
                let meta = self.node_meta(node)?;
                if meta.height > self.max_height
                    || self.nodes.len() >= usize::try_from(self.max_nodes).ok()?
                {
                    return None;
                }
                let id = self.intern.insert(slot, &mut self.nodes, node)?;
                self.meta.push(meta);
                self.normal.push(UNKNOWN);
                Some(LevelId(id))
            }
        }
    }

    fn node_meta(&self, node: Level) -> Option<LevelMeta> {
        Some(match node {
            Level::Zero => LevelMeta {
                height: 0,
                nonzero: false,
                zero: true,
                has_param: false,
            },
            Level::Param(_) => LevelMeta {
                height: 0,
                nonzero: false,
                zero: false,
                has_param: true,
            },
            Level::Succ(inner) => {
                let inner = self.get_meta(inner)?;
                LevelMeta {
                    height: inner.height.checked_add(1)?,
                    nonzero: true,
                    zero: false,
                    has_param: inner.has_param,
                }
            }
            Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                let imax = matches!(node, Level::IMax(..));
                let lhs = self.get_meta(lhs)?;
                let rhs = self.get_meta(rhs)?;
                LevelMeta {
                    height: lhs.height.max(rhs.height).checked_add(1)?,
                    nonzero: rhs.nonzero || (!imax && lhs.nonzero),
                    zero: rhs.zero && (imax || lhs.zero),
                    has_param: lhs.has_param || rhs.has_param,
                }
            }
        })
    }
}

fn hash_level(node: Level) -> u64 {
    let (tag, a, b) = match node {
        Level::Zero => (0, 0, 0),
        Level::Succ(inner) => (1, inner.0, 0),
        Level::Max(lhs, rhs) => (2, lhs.0, rhs.0),
        Level::IMax(lhs, rhs) => (3, lhs.0, rhs.0),
        Level::Param(name) => (4, name.0, 0),
    };
    hash_words(pair_key(a, b), tag)
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::vec::Vec;

    use super::{Level, LevelArena, LevelId, NameId};
    use crate::limits::Limits;

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Term {
        Zero,
        Param(u32),
        Succ(Box<Self>),
        Max(Box<Self>, Box<Self>),
        IMax(Box<Self>, Box<Self>),
    }
    use Term::{Param, Zero};

    fn succ(x: &Term) -> Term {
        Term::Succ(Box::new(x.clone()))
    }

    fn max(x: &Term, y: &Term) -> Term {
        Term::Max(Box::new(x.clone()), Box::new(y.clone()))
    }

    fn imax(x: &Term, y: &Term) -> Term {
        Term::IMax(Box::new(x.clone()), Box::new(y.clone()))
    }

    impl Term {
        fn build(&self, arena: &mut LevelArena) -> Option<LevelId> {
            match self {
                Self::Zero => Some(arena.zero()),
                Self::Param(p) => arena.param(NameId(*p)),
                Self::Succ(x) => {
                    let x = x.build(arena)?;
                    arena.succ(x)
                }
                Self::Max(x, y) => {
                    let (x, y) = (x.build(arena)?, y.build(arena)?);
                    arena.max(x, y)
                }
                Self::IMax(x, y) => {
                    let (x, y) = (x.build(arena)?, y.build(arena)?);
                    arena.imax(x, y)
                }
            }
        }

        fn at(&self, params: [u32; 3]) -> u32 {
            match self {
                Self::Zero => 0,
                Self::Param(p) => params
                    .into_iter()
                    .zip(0..)
                    .fold(0, |found, (value, id)| if id == *p { value } else { found }),
                Self::Succ(x) => x.at(params).saturating_add(1),
                Self::Max(x, y) => x.at(params).max(y.at(params)),
                Self::IMax(x, y) => match y.at(params) {
                    0 => 0,
                    y => x.at(params).max(y),
                },
            }
        }

        fn settled(&self) -> bool {
            match self {
                Self::Zero | Self::Param(_) => true,
                Self::Succ(x) => x.settled(),
                Self::Max(..) | Self::IMax(..) => false,
            }
        }

        fn values(&self) -> Vec<u32> {
            let side = 0..7_u32;
            let pairs = side.clone().flat_map(|u| side.clone().map(move |v| (u, v)));
            pairs
                .flat_map(|(u, v)| side.clone().map(move |w| [u, v, w]))
                .map(|params| self.at(params))
                .collect()
        }

        fn height(&self) -> u32 {
            match self {
                Self::Zero | Self::Param(_) => 0,
                Self::Succ(x) => x.height().saturating_add(1),
                Self::Max(x, y) | Self::IMax(x, y) => x.height().max(y.height()).saturating_add(1),
            }
        }
    }

    fn read(arena: &LevelArena, id: LevelId) -> Option<Term> {
        let node = |id| read(arena, id);
        Some(match arena.get(id)? {
            Level::Zero => Zero,
            Level::Param(p) => Param(p.0),
            Level::Succ(x) => succ(&node(x)?),
            Level::Max(x, y) => max(&node(x)?, &node(y)?),
            Level::IMax(x, y) => imax(&node(x)?, &node(y)?),
        })
    }

    fn tallest_while_normalizing(term: &Term) -> Option<(Term, u32)> {
        let mut arena = LevelArena::new();
        let id = term.build(&mut arena)?;
        let normal = arena.normalize(id)?;
        let nodes = (0..u32::try_from(arena.len()).ok()?).map(|n| read(&arena, LevelId(n)));
        let heights = nodes.map(|term| term.map(|term| term.height()));
        let tallest = heights.collect::<Option<Vec<_>>>()?.into_iter().max()?;
        Some((read(&arena, normal)?, tallest))
    }

    struct Draw(u32);

    impl Draw {
        const fn below(&mut self, bound: u32) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 17;
            self.0 ^= self.0 << 5;
            match self.0.checked_rem(bound) {
                Some(value) => value,
                None => 0,
            }
        }

        fn term(&mut self, depth: u32) -> Term {
            let next = depth.saturating_sub(1);
            match self.below(if depth == 0 { 4 } else { 10 }) {
                0 => Zero,
                p @ 1..=3 => Param(p.saturating_sub(1)),
                4 | 5 => succ(&self.term(next)),
                6 | 7 => max(&self.term(next), &self.term(next)),
                _ => imax(&self.term(next), &self.term(next)),
            }
        }
    }

    fn known() -> Vec<(Term, Term, bool, bool)> {
        let (u, v, w) = (Param(0), Param(1), Param(2));
        let (one, su, sv) = (succ(&Zero), succ(&u), succ(&v));
        let (inner, right) = (imax(&su, &v), imax(&su, &w));
        let nested = imax(&su, &inner);
        let (sort, reduced) = (max(&one, &nested), max(&one, &inner));
        let distributed = imax(&su, &max(&v, &w));
        let split = max(&inner, &right);
        let guarded = imax(&inner, &w);
        let lifted = imax(&sv, &v);
        let joined = max(&one, &lifted);
        [
            (&Zero, &u, true, false),
            (&one, &su, true, false),
            (&u, &u, true, true),
            (&u, &su, true, false),
            (&u, &v, false, false),
            (&u, &max(&u, &v), true, false),
            (&v, &max(&u, &v), true, false),
            (&max(&u, &v), &max(&v, &u), true, true),
            (&imax(&u, &v), &max(&u, &v), true, false),
            (&imax(&u, &sv), &max(&u, &sv), true, true),
            (&max(&u, &one), &imax(&u, &one), true, true),
            (&imax(&one, &u), &u, true, true),
            (&sort, &reduced, true, true),
            (&su, &sort, false, false),
            (&sort, &nested, false, true),
            (&v, &nested, true, false),
            (&distributed, &split, true, true),
            (&distributed, &inner, false, true),
            (&guarded, &split, true, false),
            (&right, &guarded, false, false),
            (&sv, &joined, true, true),
            (&sv, &lifted, false, true),
        ]
        .map(|(x, y, below, above)| (x.clone(), y.clone(), below, above))
        .into()
    }

    #[test]
    fn levels_agree_with_their_values() -> Result<(), &'static str> {
        let mut draw = Draw(0x6c76_6c31);
        let mut arena = LevelArena::new();
        let known = known();
        let mut terms: Vec<Term> = known
            .iter()
            .flat_map(|(x, y, ..)| [x.clone(), y.clone()])
            .collect();
        for (x, y, below, above) in known {
            let (left, right) = (x.build(&mut arena), y.build(&mut arena));
            let (left, right) = (left.ok_or("left")?, right.ok_or("right")?);
            assert_eq!(arena.leq(left, right), below, "{x:?} <= {y:?}");
            assert_eq!(arena.leq(right, left), above, "{y:?} <= {x:?}");
        }
        terms.extend((0..128).map(|_| draw.term(3)));
        let one = arena.succ(arena.zero()).ok_or("one")?;
        let mut pairs = 0_u32;
        for x in &terms {
            let id = x.build(&mut arena).ok_or("build")?;
            let values = x.values();
            let normal = arena.normalize(id).ok_or("normalize")?;
            assert_eq!(arena.normalize(normal), Some(normal), "{x:?}");
            assert!(normal == id || !x.settled(), "{x:?}");
            let zero = arena.zero();
            assert_eq!(arena.is_nonzero(id), !values.contains(&0), "{x:?}");
            assert_eq!(arena.is_always_zero(id), values.iter().all(|&n| n == 0));
            let next = arena.succ(id).ok_or("succ")?;
            let raised = arena.normalize(next);
            assert_eq!(arena.mk_imax(id, zero), Some(zero), "{x:?}");
            for (lhs, rhs) in [(zero, id), (one, id), (id, id)] {
                assert_eq!(arena.mk_imax(lhs, rhs), Some(normal), "{x:?}");
            }
            for (lhs, rhs) in [(id, zero), (zero, id), (id, id)] {
                assert_eq!(arena.mk_max(lhs, rhs), Some(normal), "{x:?}");
            }
            assert_eq!(arena.mk_max(id, next), raised, "{x:?}");
            for y in &terms {
                let other = y.build(&mut arena).ok_or("build")?;
                assert_eq!(id == other, x == y, "{x:?} {y:?}");
                assert_eq!(arena.struct_eq(id, other), x == y, "{x:?} {y:?}");
                let others = y.values();
                let below = values.iter().zip(&others).all(|(a, b)| a <= b);
                assert_eq!(arena.leq(id, other), below, "{x:?} <= {y:?}");
                assert_eq!(arena.is_equiv(id, other), values == others);
                let raw = arena.max(id, other).ok_or("raw max")?;
                assert_eq!(arena.normalize(raw), arena.mk_max(id, other));
                let raw = arena.imax(id, other).ok_or("raw imax")?;
                assert_eq!(arena.normalize(raw), arena.mk_imax(id, other));
                let above = arena.succ(other).ok_or("succ")?;
                for (lhs, rhs) in [
                    (arena.mk_max(id, other), arena.mk_max(other, id)),
                    (arena.mk_max(id, above), arena.mk_imax(id, above)),
                ] {
                    let (lhs, rhs) = (lhs.ok_or("lhs")?, rhs.ok_or("rhs")?);
                    assert!(arena.is_equiv(lhs, rhs), "{x:?} {y:?}");
                    if matches!((x, y), (Param(_), Param(_))) {
                        assert_eq!(lhs, rhs, "{x:?} {y:?}");
                        assert!(arena.struct_eq(lhs, rhs), "{x:?} {y:?}");
                    }
                }
                pairs = pairs.saturating_add(1);
            }
        }
        assert_eq!(pairs, 172 * 172);
        Ok(())
    }

    #[test]
    fn limits_and_rollback_fail_closed() -> Result<(), &'static str> {
        let mut draw = Draw(0x6c69_6d74);
        let (mut unbuilt, mut refused, mut kept) = (0_u32, 0_u32, 0_u32);
        let lifted = imax(&succ(&Param(0)), &max(&Param(1), &Param(2)));
        let lifted = succ(&succ(&succ(&lifted)));
        for round in 0..256 {
            let (max_depth, max_nodes) = match round {
                0 => (8, 64),
                1 => (5, 64),
                _ => (draw.below(9), 1024),
            };
            let mut arena = LevelArena::with_limits(Limits {
                max_steps: if round == 0 { 64 } else { 1 << 20 },
                max_depth,
                max_nodes,
            });
            let u = Param(1).build(&mut arena).ok_or("u")?;
            let early = imax(&Param(1), &succ(&Param(2))).build(&mut arena);
            assert_eq!(early.is_some(), max_depth >= 2);
            let mark = arena.len();
            for _ in 0..2 {
                let tower = (0..max_depth).fold(Zero, |x, _| succ(&x));
                let top = tower.build(&mut arena).ok_or("tower")?;
                assert_eq!(arena.succ(top), None);
                assert_eq!(arena.imax(top, u), None);
                let term = match round {
                    0 => imax(&Param(1), &Param(1)),
                    1 => lifted.clone(),
                    _ => draw.term(5),
                };
                let built = term.build(&mut arena);
                assert_eq!(built.is_some(), term.height() <= max_depth, "{term:?}");
                if let Some(id) = built {
                    let (roomy, tallest) = tallest_while_normalizing(&term).ok_or("roomy")?;
                    let normal = arena.normalize(id);
                    assert_eq!(normal.is_some(), tallest <= max_depth, "{term:?}");
                    if round == 0 {
                        assert_eq!(normal, Some(u));
                    }
                    if let Some(normal) = normal {
                        assert!(arena.is_equiv(id, normal), "{term:?}");
                        let normal = read(&arena, normal).ok_or("normal")?;
                        assert_eq!(normal.values(), term.values(), "{term:?}");
                        assert_eq!(normal.height(), roomy.height(), "{term:?}");
                        assert!(round != 0 || normal == Param(1), "{normal:?}");
                        kept = kept.saturating_add(1);
                    } else {
                        refused = refused.saturating_add(1);
                    }
                    assert!(round != 1 || normal.is_none());
                } else {
                    unbuilt = unbuilt.saturating_add(1);
                }
                if let Some(id) = early {
                    let normal = arena.normalize(id).ok_or("early")?;
                    assert!(usize::try_from(normal.0).is_ok_and(|id| id >= mark));
                }
                arena.rollback(mark).ok_or("rollback")?;
                assert_eq!(arena.len(), mark);
                assert_eq!(arena.normalize(u), Some(u));
                if let Some(id) = early {
                    let normal = arena.normalize(id).ok_or("early")?;
                    assert!(arena.get(normal).is_some(), "stale normal form");
                    arena.rollback(mark).ok_or("rollback")?;
                }
            }
            assert!(!arena.exhausted());
            arena.refuel(0);
            let other = if max_depth == 0 {
                Param(2)
            } else {
                succ(&Zero)
            };
            let other = other.build(&mut arena).ok_or("other")?;
            assert!(!arena.is_equiv(other, u));
            assert!(arena.exhausted());
            let full = usize::try_from(max_nodes).map_err(|_| "nodes")?;
            while arena.len() < full {
                let id = u32::try_from(arena.len()).map_err(|_| "id")?;
                arena.param(NameId(id.saturating_add(9))).ok_or("room")?;
            }
            assert_eq!(arena.param(NameId(0)), None);
            assert_eq!(arena.param(NameId(1)), Some(u));
        }
        assert!(unbuilt > 0 && refused > 0 && kept > 0);
        Ok(())
    }

    #[test]
    fn level_order_matches_concrete_valuations() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let u = arena.param(NameId(1)).ok_or("u")?;
        let v = arena.param(NameId(2)).ok_or("v")?;
        let mut terms = alloc::vec![arena.zero(), u, v];
        for _ in 0..2 {
            let old = terms.clone();
            for &x in &old {
                terms.push(arena.succ(x).ok_or("succ")?);
                for &y in &old {
                    terms.push(arena.max(x, y).ok_or("max")?);
                    terms.push(arena.imax(x, y).ok_or("imax")?);
                }
            }
            terms.sort_unstable();
            terms.dedup();
        }
        let mut values = alloc::vec![alloc::vec![]; terms.len()];
        for x in 0_u32..=4 {
            for y in 0_u32..=4 {
                let mut valuation = alloc::collections::BTreeMap::<_, u32>::new();
                for (&term, row) in terms.iter().zip(&mut values) {
                    let get = |id| valuation.get(&id).copied().ok_or("missing level");
                    let value = match arena.get(term).ok_or("node")? {
                        super::Level::Zero => 0,
                        super::Level::Param(p) => {
                            if p == NameId(1) {
                                x
                            } else {
                                y
                            }
                        }
                        super::Level::Succ(b) => get(b)?.saturating_add(1),
                        super::Level::Max(b, c) => get(b)?.max(get(c)?),
                        super::Level::IMax(b, c) => {
                            if get(c)? == 0 {
                                0
                            } else {
                                get(b)?.max(get(c)?)
                            }
                        }
                    };
                    valuation.insert(term, value);
                    row.push(value);
                }
            }
        }
        let normalized = terms
            .iter()
            .map(|&t| arena.normalize(t).ok_or("normalize"))
            .collect::<Result<alloc::vec::Vec<_>, _>>()?;
        for (&lhs, xs) in normalized.iter().zip(&values) {
            for (&rhs, ys) in normalized.iter().zip(&values) {
                assert_eq!(
                    arena.leq_normalized(lhs, rhs),
                    xs.iter().zip(ys).all(|(x, y)| x <= y),
                    "{lhs:?} <= {rhs:?}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn name_table_arena_matches_reference_model_and_enforces_byte_limits() {
        let pieces = [
            "",
            "a",
            "Nat.add",
            "0",
            "18446744073709551615",
            "αβγ",
            "π😀中文",
            "x\\.y\\\\z",
            "Foo.Bar.Baz.0",
        ];
        for cap in [0_usize, 1, 7, 32, 128, 4_096] {
            let mut table = super::NameTable::with_max_bytes(cap);
            let mut names = alloc::vec![alloc::string::String::new()];
            let mut index = alloc::collections::BTreeMap::new();
            index.insert(alloc::string::String::new(), NameId(0));
            let mut used = 0_usize;
            let mut state = 0x517c_c1b7_2722_0a95_u64.wrapping_add(u64::try_from(cap).unwrap_or(0));
            for step in 0..300_usize {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let a = pieces
                    .get(usize::try_from(state).unwrap_or(0) % pieces.len())
                    .copied()
                    .unwrap_or("");
                let b = pieces
                    .get(usize::try_from(state.wrapping_shr(8)).unwrap_or(0) % pieces.len())
                    .copied()
                    .unwrap_or("");
                let candidate = if step % 3 == 0 {
                    alloc::string::String::from(a)
                } else {
                    alloc::format!("{a}.{b}.{step}")
                };
                let got = table.intern(&candidate);
                if let Some(&existing) = index.get(&candidate) {
                    assert_eq!(got, Some(existing), "cap={cap} step={step}");
                } else if used.checked_add(candidate.len()).is_some_and(|n| n <= cap) {
                    let expected = NameId(u32::try_from(names.len()).unwrap_or(u32::MAX));
                    assert_eq!(got, Some(expected), "cap={cap} step={step}");
                    used = used.saturating_add(candidate.len());
                    index.insert(candidate.clone(), expected);
                    names.push(candidate);
                } else {
                    assert_eq!(got, None, "cap={cap} step={step}");
                }
                assert_eq!(table.len(), names.len());
                assert!(!table.is_empty());
            }
            for (at, expected) in names.iter().enumerate() {
                let id = NameId(u32::try_from(at).unwrap_or(u32::MAX));
                assert_eq!(table.get(id), Some(expected.as_str()));
                assert_eq!(table.lookup(expected), Some(id));
            }
            let end = u32::try_from(names.len()).unwrap_or(u32::MAX);
            assert_eq!(table.get(NameId(end)), None);
            assert_eq!(table.get(NameId(end.saturating_add(1))), None);
            assert_eq!(table.get(NameId(u32::MAX)), None);
        }
    }

    fn ref_leq_offset(
        arena: &mut LevelArena,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
        positive: &mut Vec<NameId>,
    ) -> bool {
        if !arena.burn() {
            return false;
        }
        if lhs == rhs && offset == 0 {
            return true;
        }
        match arena.get(lhs) {
            Some(Level::Zero) => arena.covers(rhs, None, offset, positive),
            Some(Level::Param(p)) => {
                arena.covers(rhs, None, offset, positive)
                    && arena.covers(rhs, Some(p), offset, positive)
            }
            Some(Level::Succ(inner)) => offset
                .checked_add(1)
                .is_some_and(|next| ref_leq_offset(arena, inner, next, rhs, positive)),
            Some(Level::Max(a, b)) => {
                ref_leq_offset(arena, a, offset, rhs, positive)
                    && ref_leq_offset(arena, b, offset, rhs, positive)
            }
            Some(Level::IMax(a, b)) => {
                let Some(Level::Param(p)) = arena.get(b) else {
                    return false;
                };
                if !ref_leq_offset(arena, b, offset, rhs, positive) {
                    return false;
                }
                positive.push(p);
                let ok = ref_leq_offset(arena, a, offset, rhs, positive);
                positive.pop();
                ok
            }
            None => false,
        }
    }

    #[test]
    fn memoized_leq_matches_reference_procedure_and_fuel_boundaries() -> Result<(), &'static str> {
        let mut draw = Draw(0x4d45_4d4f);
        let mut arena = LevelArena::new();
        let mut raw_nodes = Vec::new();
        let mut norm_nodes = Vec::new();
        let zero = arena.zero();
        let lvl_u = arena.param(NameId(0)).ok_or("u")?;
        let lvl_v = arena.param(NameId(1)).ok_or("v")?;
        let lvl_w = arena.param(NameId(2)).ok_or("w")?;
        let bad_imax_z = arena.imax(lvl_u, zero).ok_or("bad_imax_z")?;
        let one = arena.succ(zero).ok_or("one")?;
        let bad_imax_1 = arena.imax(lvl_u, one).ok_or("bad_imax_1")?;
        let uv_join = arena.max(lvl_u, lvl_v).ok_or("m")?;
        let bad_imax_m = arena.imax(lvl_u, uv_join).ok_or("bad_imax_m")?;
        let guarded_uv = arena.imax(lvl_u, lvl_v).ok_or("uv")?;
        let dup_imax = arena.imax(guarded_uv, lvl_v).ok_or("dup_imax")?;
        let sd = arena.succ(dup_imax).ok_or("sd")?;
        let im_v = arena.imax(sd, lvl_v).ok_or("im")?;
        let im_u = arena.imax(sd, lvl_u).ok_or("im2")?;
        let succ_dup = arena.max(im_v, im_u).ok_or("succ_dup")?;
        raw_nodes.extend([
            zero, lvl_u, lvl_v, lvl_w, one, bad_imax_z, bad_imax_1, bad_imax_m, dup_imax, succ_dup,
        ]);
        for _ in 0..96 {
            let term = draw.term(4);
            let id = term.build(&mut arena).ok_or("build")?;
            raw_nodes.push(id);
            let norm = arena.normalize(id).ok_or("normalize")?;
            norm_nodes.push(norm);
        }
        let mut dag_a = lvl_u;
        let mut dag_b = lvl_v;
        for step in 0..8_u32 {
            let first_p = arena.param(NameId(step % 3)).ok_or("p")?;
            let second_p = arena
                .param(NameId((step.saturating_add(1)) % 3))
                .ok_or("q")?;
            let lifted = arena.succ(dag_a).ok_or("s")?;
            let branch_a = arena.imax(lifted, first_p).ok_or("x")?;
            let branch_b = arena.imax(dag_a, second_p).ok_or("y")?;
            dag_a = arena.max(branch_a, branch_b).ok_or("dag_a")?;
            let step_b = arena.imax(dag_b, first_p).ok_or("z")?;
            dag_b = arena.max(dag_b, step_b).ok_or("dag_b")?;
            raw_nodes.push(dag_a);
            raw_nodes.push(dag_b);
        }
        let mut checked = 0_u32;
        for &lhs in &raw_nodes {
            for &rhs in &raw_nodes {
                arena.refuel(1 << 20);
                let expected = ref_leq_offset(&mut arena, lhs, 0, rhs, &mut Vec::new());
                assert!(!arena.exhausted(), "reference exhausted");
                arena.refuel(1 << 20);
                let actual = arena.leq_normalized(lhs, rhs);
                assert!(!arena.exhausted(), "memoized exhausted");
                assert_eq!(actual, expected, "{lhs:?} <= {rhs:?}");
                checked = checked.saturating_add(1);
            }
        }
        for &lhs in &norm_nodes {
            for &rhs in &norm_nodes {
                arena.refuel(1 << 20);
                let expected = ref_leq_offset(&mut arena, lhs, 0, rhs, &mut Vec::new());
                assert!(!arena.exhausted());
                arena.refuel(1 << 20);
                let actual = arena.leq_normalized(lhs, rhs);
                assert!(!arena.exhausted());
                assert_eq!(actual, expected, "norm {lhs:?} <= {rhs:?}");
            }
        }
        assert!(checked > 10_000);
        let lhs_bad = arena.imax(lvl_u, bad_imax_z).ok_or("lhs_bad")?;
        let rhs_bad = arena.succ(lhs_bad).ok_or("rhs_bad")?;
        arena.refuel(1 << 20);
        assert!(!ref_leq_offset(
            &mut arena,
            lhs_bad,
            0,
            rhs_bad,
            &mut Vec::new()
        ));
        arena.refuel(1 << 20);
        assert!(!arena.leq_normalized(lhs_bad, rhs_bad));
        let su = arena.succ(lvl_u).ok_or("su")?;
        arena.refuel(1 << 20);
        let mut memo = arena.build_leq_memo(lvl_u, su, 0).ok_or("memo")?;
        arena.refuel(1 << 20);
        assert!(!arena.leq_offset(lvl_u, u32::MAX, 0, &mut memo));
        let succ_u = arena.succ(lvl_u).ok_or("su2")?;
        arena.refuel(1 << 20);
        let mut memo_ovf = arena.build_leq_memo(succ_u, succ_u, 0).ok_or("memo_ovf")?;
        arena.refuel(1 << 20);
        assert!(!arena.leq_offset(succ_u, u32::MAX, 0, &mut memo_ovf));
        Ok(())
    }

    #[test]
    fn shared_80_level_dags_decide_accurately_with_bounded_fuel() -> Result<(), &'static str> {
        let depth = 80_u32;
        let tight_limits = Limits {
            max_steps: 2_000_000,
            max_depth: 512,
            max_nodes: 1 << 16,
        };
        let mut first_arena = LevelArena::with_limits(tight_limits);
        let first_u = first_arena.param(NameId(1)).ok_or("u")?;
        let first_v = first_arena.param(NameId(2)).ok_or("v")?;
        let first_z = first_arena.param(NameId(3)).ok_or("z")?;
        let mut dag_one = first_u;
        for _ in 0..depth {
            let lifted = first_arena.succ(dag_one).ok_or("s")?;
            let guarded = first_arena.imax(lifted, first_v).ok_or("im")?;
            dag_one = first_arena.max(dag_one, guarded).ok_or("d1")?;
        }
        let sd1 = first_arena.succ(dag_one).ok_or("sd1")?;
        let wd1 = first_arena.max(first_z, dag_one).ok_or("wd1")?;
        assert!(first_arena.leq(dag_one, dag_one) && !first_arena.exhausted());
        assert!(first_arena.leq(dag_one, sd1) && !first_arena.exhausted());
        assert!(first_arena.leq(dag_one, wd1) && !first_arena.exhausted());
        assert!(!first_arena.leq(sd1, dag_one) && !first_arena.exhausted());
        assert!(!first_arena.leq(first_z, dag_one) && !first_arena.exhausted());
        assert!(first_arena.normalize(dag_one).is_some() && !first_arena.exhausted());

        let mut second_arena = LevelArena::with_limits(tight_limits);
        let bu = second_arena.param(NameId(1)).ok_or("bu")?;
        let bv = second_arena.param(NameId(2)).ok_or("bv")?;
        let bz = second_arena.param(NameId(3)).ok_or("bz")?;
        let mut bd = bu;
        let mut bd_succ = second_arena.succ(bu).ok_or("bsu")?;
        for _ in 0..depth {
            let left = second_arena.imax(bd, bu).ok_or("bx")?;
            let right = second_arena.imax(bd, bv).ok_or("by")?;
            bd = second_arena.max(left, right).ok_or("bd")?;
            let left_succ = second_arena.imax(bd_succ, bu).ok_or("bx2")?;
            let right_succ = second_arena.imax(bd_succ, bv).ok_or("by2")?;
            bd_succ = second_arena.max(left_succ, right_succ).ok_or("bd_succ")?;
        }
        assert!(second_arena.leq(bd, bd_succ) && !second_arena.exhausted());
        assert!(!second_arena.leq(bd_succ, bd) && !second_arena.exhausted());
        assert!(!second_arena.leq(bz, bd) && !second_arena.exhausted());

        let mut third_arena = LevelArena::with_limits(tight_limits);
        let cu = third_arena.param(NameId(1)).ok_or("cu")?;
        let cw = third_arena.param(NameId(2)).ok_or("cw")?;
        let mut cd = cu;
        let mut all_params = cu;
        let mut missing_params = cu;
        for step in 0..depth {
            let first_p = third_arena
                .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("p")?;
            let second_p = third_arena
                .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("q")?;
            let left = third_arena.imax(cd, first_p).ok_or("cx")?;
            let right = third_arena.imax(cd, second_p).ok_or("cy")?;
            cd = third_arena.max(left, right).ok_or("cd")?;
            let joined = third_arena.max(all_params, first_p).ok_or("r1")?;
            all_params = third_arena.max(joined, second_p).ok_or("all")?;
            if step > 0 {
                let partial = third_arena.max(missing_params, first_p).ok_or("m1")?;
                missing_params = third_arena.max(partial, second_p).ok_or("missing")?;
            }
        }
        let scd = third_arena.succ(cd).ok_or("scd")?;
        let wcd = third_arena.max(cw, cd).ok_or("wcd")?;
        assert!(third_arena.leq(cd, scd) && !third_arena.exhausted());
        assert!(third_arena.leq(cd, wcd) && !third_arena.exhausted());
        assert!(third_arena.leq(cd, all_params) && !third_arena.exhausted());
        assert!(!third_arena.leq(cd, missing_params) && !third_arena.exhausted());
        assert!(!third_arena.leq(scd, cd) && !third_arena.exhausted());
        assert!(!third_arena.leq(cw, cd) && !third_arena.exhausted());
        Ok(())
    }

    #[test]
    fn fuel_exhaustion_and_rollback_never_poison_level_memo() -> Result<(), &'static str> {
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: 0,
            max_depth: 512,
            max_nodes: 1 << 12,
        });
        let eu = arena.param(NameId(1)).ok_or("eu")?;
        let ev = arena.param(NameId(2)).ok_or("ev")?;
        let em = arena.max(eu, ev).ok_or("em")?;
        assert!(!arena.leq(eu, em) && arena.exhausted());
        arena.refuel(1);
        assert!(!arena.leq(eu, em) && arena.exhausted());
        arena.refuel(100);
        assert!(arena.leq(eu, em) && !arena.exhausted());
        let mark = arena.len();
        let ex = arena.imax(em, eu).ok_or("ex")?;
        assert!(arena.leq(ex, em) && !arena.exhausted());
        arena.rollback(mark).ok_or("rollback")?;
        let ey = arena.max(ev, eu).ok_or("ey")?;
        assert!(arena.leq(ey, em) && !arena.exhausted());

        let mut fuel_arena = LevelArena::with_limits(Limits {
            max_steps: 100,
            max_depth: 512,
            max_nodes: 1 << 12,
        });
        let fu = fuel_arena.param(NameId(1)).ok_or("fu")?;
        let fv = fuel_arena.param(NameId(2)).ok_or("fv")?;
        let fw = fuel_arena.param(NameId(3)).ok_or("fw")?;
        let fm1 = fuel_arena.max(fu, fv).ok_or("fm1")?;
        let fm2 = fuel_arena.max(fu, fw).ok_or("fm2")?;
        let f_rhs = fuel_arena.max(fm1, fm2).ok_or("f_rhs")?;
        let mut f_memo = fuel_arena.build_leq_memo(fw, f_rhs, 0).ok_or("f_memo")?;
        fuel_arena.refuel(2);
        assert!(
            fuel_arena
                .covers_max_offset(f_rhs, Some(NameId(3)), 0, &mut f_memo)
                .is_none()
        );
        assert!(fuel_arena.exhausted());
        fuel_arena.refuel(100);
        assert_eq!(
            fuel_arena.covers_max_offset(f_rhs, Some(NameId(3)), 0, &mut f_memo),
            Some(0)
        );
        assert!(!fuel_arena.exhausted());
        let f_lhs = fuel_arena.max(fw, fu).ok_or("f_lhs")?;
        let mut f_leq_memo = fuel_arena
            .build_leq_memo(f_lhs, f_rhs, 0)
            .ok_or("f_leq_memo")?;
        fuel_arena.refuel(2);
        assert!(!fuel_arena.leq_offset(f_lhs, 0, 0, &mut f_leq_memo));
        assert!(fuel_arena.exhausted());
        fuel_arena.refuel(100);
        assert!(fuel_arena.leq_offset(f_lhs, 0, 0, &mut f_leq_memo));
        assert!(!fuel_arena.exhausted());
        Ok(())
    }

    #[test]
    fn nonzero_offset_and_malformed_imax_equality_match_reference() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let param_p = arena.param(NameId(1)).ok_or("p")?;
        let param_q = arena.param(NameId(2)).ok_or("q")?;
        let succ_p = arena.succ(param_p).ok_or("sp")?;
        let imax_sp_p = arena.imax(succ_p, param_p).ok_or("im1")?;
        let imax_sp_q = arena.imax(succ_p, param_q).ok_or("im2")?;
        let guarded_rhs = arena.max(imax_sp_p, imax_sp_q).ok_or("rhs")?;
        for offset in 0..=3_u32 {
            arena.refuel(1 << 16);
            let expected =
                ref_leq_offset(&mut arena, param_p, offset, guarded_rhs, &mut Vec::new());
            arena.refuel(1 << 16);
            let mut memo_exact = arena
                .build_leq_memo(param_p, guarded_rhs, offset)
                .ok_or("memo_exact")?;
            let actual_exact = arena.leq_offset(param_p, offset, 0, &mut memo_exact);
            assert_eq!(actual_exact, expected, "exact offset={offset}");
            assert!(!arena.exhausted());
            arena.refuel(1 << 16);
            let mut memo_zero = arena
                .build_leq_memo(param_p, guarded_rhs, 0)
                .ok_or("memo_zero")?;
            let actual_zero = arena.leq_offset(param_p, offset, 0, &mut memo_zero);
            assert_eq!(actual_zero, expected, "zero-init offset={offset}");
            assert!(!arena.exhausted());
        }
        arena.refuel(1 << 16);
        assert!(!arena.leq(succ_p, guarded_rhs));

        let zero = arena.zero();
        let bad = arena.imax(param_p, zero).ok_or("bad")?;
        let max_bad_zero = arena.max(bad, zero).ok_or("mbz")?;
        arena.refuel(1 << 16);
        let expected_bad = ref_leq_offset(&mut arena, max_bad_zero, 0, bad, &mut Vec::new());
        assert!(expected_bad);
        arena.refuel(1 << 16);
        assert!(arena.leq_normalized(max_bad_zero, bad));
        assert!(!arena.exhausted());
        let succ_bad = arena.succ(bad).ok_or("sbad")?;
        let lifted_bad_join = arena.max(succ_bad, zero).ok_or("msbz")?;
        arena.refuel(1 << 16);
        assert!(!ref_leq_offset(
            &mut arena,
            lifted_bad_join,
            0,
            bad,
            &mut Vec::new()
        ));
        arena.refuel(1 << 16);
        assert!(!arena.leq_normalized(lifted_bad_join, bad));
        assert!(!arena.exhausted());

        let mut draw = Draw(0x0f5e_7f02);
        let mut nodes = alloc::vec![param_p, param_q, succ_p, guarded_rhs, bad, max_bad_zero];
        for _ in 0..24 {
            let term = draw.term(3);
            nodes.push(term.build(&mut arena).ok_or("build")?);
        }
        for &lhs in &nodes {
            for &rhs in &nodes {
                for offset in 0..=2_u32 {
                    arena.refuel(1 << 16);
                    let expected = ref_leq_offset(&mut arena, lhs, offset, rhs, &mut Vec::new());
                    assert!(!arena.exhausted());
                    arena.refuel(1 << 16);
                    let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("fuzz_memo")?;
                    let actual = arena.leq_offset(lhs, offset, 0, &mut memo);
                    assert!(!arena.exhausted());
                    assert_eq!(actual, expected, "{lhs:?} +{offset} <= {rhs:?}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn balanced_max_tree_exhausts_fuel_during_prepass() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let mut layer = Vec::new();
        for index in 0..64_u32 {
            layer.push(
                arena
                    .param(NameId(index.saturating_add(1)))
                    .ok_or("param")?,
            );
        }
        let target = *layer.first().ok_or("target")?;
        while layer.len() > 1 {
            let mut next = Vec::new();
            let mut iter = layer.into_iter();
            while let Some(left) = iter.next() {
                if let Some(right) = iter.next() {
                    next.push(arena.max(left, right).ok_or("join")?);
                } else {
                    next.push(left);
                }
            }
            layer = next;
        }
        let root = *layer.first().ok_or("root")?;
        arena.refuel(1);
        assert!(!arena.leq_normalized(target, root));
        assert!(arena.exhausted());
        arena.refuel(5);
        assert!(!arena.leq_normalized(target, root));
        assert!(arena.exhausted());
        arena.refuel(1 << 16);
        assert!(arena.leq_normalized(target, root));
        assert!(!arena.exhausted());

        let mut wide_lhs = target;
        for index in 1..32_u32 {
            let extra = arena
                .param(NameId(index.saturating_add(1)))
                .ok_or("extra")?;
            wide_lhs = arena.max(wide_lhs, extra).ok_or("wide")?;
        }
        let mut memo = {
            arena.refuel(1 << 16);
            arena.build_leq_memo(wide_lhs, root, 0).ok_or("wide_memo")?
        };
        arena.refuel(2);
        assert!(arena.lhs_is_well_formed(wide_lhs, &mut memo).is_none());
        assert!(arena.exhausted());
        Ok(())
    }
}
