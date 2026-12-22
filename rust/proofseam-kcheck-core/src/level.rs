use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::limits::{DEFAULT_MAX_NODES, Limits, MAX_LEVEL_HEIGHT, payload_limit};
use crate::table::{Entry, HashMixer, InternTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LevelId(pub u32);

pub(crate) const KIND_BOOL_TRUE: u8 = 1 << 4;
pub(crate) const KIND_BOOL_FALSE: u8 = 1 << 5;
pub(crate) const KIND_NAT_ZERO: u8 = 1 << 6;
pub(crate) const KIND_STRING_OF_LIST: u8 = 1 << 7;

const fn name_kind(name: &str) -> u8 {
    let mut kind = match name.as_bytes() {
        b"Nat.succ" => 1,
        b"Nat.add" => 2,
        b"Nat.sub" => 3,
        b"Nat.mul" => 4,
        b"Nat.beq" => 5,
        b"Nat.ble" => 6,
        b"Nat.div" => 7,
        b"Nat.modCore" => 8,
        b"Nat.mod" => 9,
        _ => 0,
    };
    if let b"Bool.true" = name.as_bytes() {
        kind |= KIND_BOOL_TRUE;
    }
    if let b"Bool.false" = name.as_bytes() {
        kind |= KIND_BOOL_FALSE;
    }
    if let b"Nat.zero" = name.as_bytes() {
        kind |= KIND_NAT_ZERO;
    }
    if let b"String.ofList" = name.as_bytes() {
        kind |= KIND_STRING_OF_LIST;
    }
    kind
}

#[derive(Clone, Debug)]
pub struct NameTable {
    names: Vec<String>,
    kinds: Vec<u8>,
    decls: Vec<Option<u32>>,
    by_name: InternTable,
    bytes: usize,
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
            names: Vec::new(),
            kinds: Vec::new(),
            decls: Vec::new(),
            by_name: InternTable::new(),
            bytes: 0,
            max_bytes,
        };
        let _ = table.intern("");
        table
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
    #[inline(always)]
    pub fn get(&self, id: NameId) -> Option<&str> {
        let idx = usize::try_from(id.0).ok()?;
        self.names.get(idx).map(String::as_str)
    }

    #[inline(always)]
    pub(crate) fn kind(&self, id: NameId) -> u8 {
        usize::try_from(id.0)
            .ok()
            .and_then(|idx| self.kinds.get(idx).copied())
            .unwrap_or(0)
    }

    #[inline(always)]
    pub(crate) fn is_bool_true(&self, id: NameId) -> bool {
        self.kind(id) & KIND_BOOL_TRUE != 0
    }

    #[inline(always)]
    pub(crate) fn is_nat_zero(&self, id: NameId) -> bool {
        self.kind(id) & KIND_NAT_ZERO != 0
    }

    #[inline(always)]
    pub(crate) fn is_string_of_list(&self, id: NameId) -> bool {
        self.kind(id) & KIND_STRING_OF_LIST != 0
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<NameId> {
        self.by_name
            .find(hash_name(name), |id| self.get(NameId(id)) == Some(name))
            .map(NameId)
    }

    pub fn intern(&mut self, name: &str) -> Option<NameId> {
        self.intern_name(Cow::Borrowed(name))
    }

    #[inline]
    pub(crate) fn decl_index(&self, id: NameId) -> Option<u32> {
        self.decls.get(usize::try_from(id.0).ok()?).copied().flatten()
    }

    pub(crate) fn set_decl_index(&mut self, id: NameId, index: u32) {
        let Ok(idx) = usize::try_from(id.0) else {
            return;
        };
        if let Some(slot) = self.decls.get_mut(idx) {
            *slot = Some(index);
        }
    }

    pub fn intern_name(&mut self, name: Cow<'_, str>) -> Option<NameId> {
        match self.by_name.entry(&self.names, name.as_ref(), hash_name)? {
            Entry::Occupied(id) => Some(NameId(id)),
            Entry::Vacant(slot) => {
                let bytes = self.bytes.checked_add(name.len())?;
                if bytes > self.max_bytes {
                    return None;
                }
                self.bytes = bytes;
                self.kinds.push(name_kind(name.as_ref()));
                let id = self
                    .by_name
                    .insert(slot, &mut self.names, name.into_owned())?;
                self.decls.push(None);
                Some(NameId(id))
            }
        }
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
    marks: Vec<u32>,
    vals: Vec<LevelId>,
    epoch: u32,
    stack: Vec<LevelId>,
    scope_base: u32,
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
            marks: Vec::new(),
            vals: Vec::new(),
            epoch: 0,
            stack: Vec::new(),
            scope_base: 0,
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
    #[inline(always)]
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

    pub(crate) fn set_scope_base(&mut self, base: usize) {
        self.scope_base = u32::try_from(base).unwrap_or(u32::MAX);
    }

    #[must_use]
    pub(crate) const fn scope_base(&self) -> u32 {
        self.scope_base
    }

    pub(crate) const fn refuel(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.exhausted = false;
    }

    #[must_use]
    pub const fn exhausted(&self) -> bool {
        self.exhausted
    }

    #[inline]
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

    #[inline(always)]
    fn get_meta(&self, id: LevelId) -> Option<LevelMeta> {
        self.meta.get(usize::try_from(id.0).ok()?).copied()
    }

    #[must_use]
    #[inline(always)]
    pub fn is_nonzero(&self, id: LevelId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.nonzero)
    }

    #[must_use]
    #[inline(always)]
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

    fn subst_fast(
        &mut self,
        id: LevelId,
        params: &[NameId],
        args: &[LevelId],
        budget: &mut u32,
    ) -> Option<LevelId> {
        *budget = budget.checked_sub(1)?;
        match self.get(id)? {
            Level::Zero => Some(id),
            Level::Param(name) => Some(
                params
                    .iter()
                    .zip(args)
                    .find_map(|(&param, &arg)| (param == name).then_some(arg))
                    .unwrap_or(id),
            ),
            Level::Succ(inner) => {
                let next = self.subst_fast(inner, params, args, budget)?;
                self.succ(next)
            }
            Level::Max(lhs, rhs) => {
                let b = self.subst_fast(rhs, params, args, budget)?;
                let a = self.subst_fast(lhs, params, args, budget)?;
                if (a, b) == (lhs, rhs) {
                    Some(id)
                } else {
                    self.mk_max(a, b)
                }
            }
            Level::IMax(lhs, rhs) => {
                let b = self.subst_fast(rhs, params, args, budget)?;
                let a = self.subst_fast(lhs, params, args, budget)?;
                if (a, b) == (lhs, rhs) {
                    Some(id)
                } else {
                    self.mk_imax(a, b)
                }
            }
        }
    }

    fn next_epoch(&mut self) -> u32 {
        let epoch = self.epoch.wrapping_add(1);
        if epoch == 0 {
            self.marks.fill(0);
            self.vals.fill(LevelId(0));
            self.epoch = 1;
        } else {
            self.epoch = epoch;
        }
        self.epoch
    }

    fn memo_get(&self, id: LevelId, epoch: u32) -> Option<LevelId> {
        let idx = usize::try_from(id.0).ok()?;
        if self.marks.get(idx).copied() == Some(epoch) {
            self.vals.get(idx).copied()
        } else {
            None
        }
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
        if params.is_empty() {
            return Some(id);
        }
        match self.get(id)? {
            Level::Zero => return Some(id),
            Level::Param(name) => {
                return Some(
                    params
                        .iter()
                        .zip(args)
                        .find_map(|(&param, &arg)| (param == name).then_some(arg))
                        .unwrap_or(id),
                );
            }
            _ => {}
        }
        if !self.get_meta(id)?.has_param {
            return Some(id);
        }
        let mut budget = 64_u32;
        if let Some(value) = self.subst_fast(id, params, args, &mut budget) {
            return Some(value);
        }
        let epoch = self.next_epoch();
        let len = self.nodes.len();
        self.marks.resize(len, 0);
        self.vals.resize(len, LevelId(0));
        self.stack.clear();
        self.stack.push(id);
        while let Some(&cur) = self.stack.last() {
            let cur_idx = usize::try_from(cur.0).ok()?;
            let value = match self.get(cur)? {
                Level::Zero => cur,
                Level::Param(name) => params
                    .iter()
                    .zip(args)
                    .find_map(|(&param, &arg)| (param == name).then_some(arg))
                    .unwrap_or(cur),
                Level::Succ(inner) => {
                    let Some(next) = self.memo_get(inner, epoch) else {
                        self.stack.push(inner);
                        continue;
                    };
                    self.succ(next)?
                }
                Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                    let (Some(a), Some(b)) =
                        (self.memo_get(lhs, epoch), self.memo_get(rhs, epoch))
                    else {
                        self.stack.push(lhs);
                        self.stack.push(rhs);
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
            *self.marks.get_mut(cur_idx)? = epoch;
            *self.vals.get_mut(cur_idx)? = value;
            self.stack.pop();
        }
        self.memo_get(id, epoch)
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

    fn leq_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        self.leq_offset(lhs, 0, rhs, &mut Vec::new())
    }

    fn leq_offset(
        &mut self,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
        positive: &mut Vec<NameId>,
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == rhs && offset == 0 {
            return true;
        }
        match self.get(lhs) {
            Some(Level::Zero) => self.covers(rhs, None, offset, positive),
            Some(Level::Param(p)) => {
                self.covers(rhs, None, offset, positive)
                    && self.covers(rhs, Some(p), offset, positive)
            }
            Some(Level::Succ(inner)) => offset
                .checked_add(1)
                .is_some_and(|next| self.leq_offset(inner, next, rhs, positive)),
            Some(Level::Max(a, b)) => {
                self.leq_offset(a, offset, rhs, positive)
                    && self.leq_offset(b, offset, rhs, positive)
            }
            Some(Level::IMax(a, b)) => {
                let Some(Level::Param(p)) = self.get(b) else {
                    return false;
                };
                if !self.leq_offset(b, offset, rhs, positive) {
                    return false;
                }
                positive.push(p);
                let ok = self.leq_offset(a, offset, rhs, positive);
                positive.pop();
                ok
            }
            None => false,
        }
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
    use crate::limits::Limits;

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

    #[test]
    fn nested_imax_and_constructor_elimination() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let u = arena.param(NameId(1)).ok_or("u")?;
        let v = arena.param(NameId(2)).ok_or("v")?;
        let w = arena.param(NameId(3)).ok_or("w")?;
        let one = arena.succ(arena.zero()).ok_or("one")?;
        let su = arena.succ(u).ok_or("succ")?;
        let inner = arena.imax(su, v).ok_or("inner")?;
        let nested = arena.imax(su, inner).ok_or("nested")?;
        let sort = arena.max(one, nested).ok_or("sort")?;
        let reduced = arena.max(one, inner).ok_or("reduced")?;
        assert!(arena.is_equiv(sort, reduced));
        assert!(!arena.leq(su, sort));
        assert!(!arena.leq(sort, nested));
        assert!(arena.leq(v, nested));
        let vw = arena.max(v, w).ok_or("max")?;
        let distributed = arena.imax(su, vw).ok_or("distributed")?;
        let right = arena.imax(su, w).ok_or("right")?;
        let split = arena.max(inner, right).ok_or("split")?;
        assert!(arena.is_equiv(distributed, split));
        assert!(!arena.leq(distributed, inner));
        let guarded = arena.imax(inner, w).ok_or("guarded")?;
        assert!(arena.leq(guarded, split));
        assert!(!arena.leq(right, guarded));
        let sv = arena.succ(v).ok_or("succ")?;
        let lifted = arena.imax(sv, v).ok_or("lifted")?;
        let joined = arena.max(one, lifted).ok_or("joined")?;
        assert!(arena.is_equiv(sv, joined));
        assert!(!arena.leq(sv, lifted));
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
    fn limits_and_rollback_fail_closed() -> Result<(), &'static str> {
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: 64,
            max_depth: 8,
            max_nodes: 64,
        });
        let u = arena.param(NameId(1)).ok_or("u")?;
        let mark = arena.len();
        for _ in 0..2 {
            let mut top = arena.zero();
            for _ in 0..8 {
                top = arena.succ(top).ok_or("succ")?;
            }
            assert_eq!(arena.succ(top), None);
            let mixed = arena.imax(top, u);
            assert_eq!(mixed, None);
            let small = arena.imax(u, u).ok_or("imax")?;
            assert_eq!(arena.normalize(small), Some(u));
            arena.rollback(mark).ok_or("rollback")?;
            assert_eq!(arena.len(), mark);
            assert_eq!(arena.normalize(u), Some(u));
        }
        assert!(!arena.exhausted());
        arena.refuel(0);
        let one = arena.succ(arena.zero()).ok_or("one")?;
        assert!(!arena.is_equiv(one, u));
        assert!(arena.exhausted());
        Ok(())
    }
}
