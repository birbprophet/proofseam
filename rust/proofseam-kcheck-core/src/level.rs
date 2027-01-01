use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::limits::{DEFAULT_MAX_NODES, Limits, MAX_LEVEL_HEIGHT, payload_limit};
use crate::table::{Entry, InternTable, hash_words, pair_key};

mod leq;
mod max_only;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LevelId(pub u32);

const NAME_EMPTY: u64 = u64::MAX;
const NAME_TAG_BITS: u64 = 0xffff_ffff_0000_0000;
const NAME_INIT_SLOTS: usize = 64;
const NAME_SMALL_SLOTS: usize = 1024;
const NAME_SPREAD: u64 = 0x9e37_79b1_85eb_ca87;
const NAME_SETTLE: u64 = 0x94d0_49bb_1331_11eb;
const NAME_SEED: u64 = 0x4e41_4d45_5f53_4545;

#[derive(Clone, Debug)]
pub struct NameTable {
    data: String,
    offsets: Vec<usize>,
    slots: Vec<u64>,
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
            slots: Vec::new(),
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
        let mask = self.slots.len().checked_sub(1)?;
        let tag = hash_name(name) & NAME_TAG_BITS;
        let bytes = name.as_bytes();
        let data = self.data.as_bytes();
        let mut index = name_home(tag, mask);
        for _ in 0..self.slots.len() {
            let found = *self.slots.get(index)?;
            if found == NAME_EMPTY {
                return None;
            }
            if found & NAME_TAG_BITS == tag {
                let id = name_id_of(found);
                if self.matches_bytes(id, data, bytes) {
                    return Some(NameId(id));
                }
            }
            index = index.wrapping_add(1) & mask;
        }
        None
    }

    pub fn intern(&mut self, name: &str) -> Option<NameId> {
        let tag = hash_name(name) & NAME_TAG_BITS;
        let name_bytes = name.as_bytes();
        let len = self.len();
        let vacant = if let Some(mask) = self.slots.len().checked_sub(1) {
            let mut index = name_home(tag, mask);
            let data = self.data.as_bytes();
            let mut found_vacant = None;
            for _ in 0..self.slots.len() {
                let found = *self.slots.get(index)?;
                if found == NAME_EMPTY {
                    found_vacant = Some(index);
                    break;
                }
                if found & NAME_TAG_BITS == tag {
                    let id = name_id_of(found);
                    if self.matches_bytes(id, data, name_bytes) {
                        return Some(NameId(id));
                    }
                }
                index = index.wrapping_add(1) & mask;
            }
            Some(found_vacant?)
        } else {
            None
        };
        let bytes = self.data.len().checked_add(name_bytes.len())?;
        if bytes > self.max_bytes {
            return None;
        }
        let id = u32::try_from(len).ok()?;
        if id == u32::MAX {
            return None;
        }
        let slot = if let Some(existing) = vacant
            && len.saturating_mul(3) < self.slots.len().saturating_mul(2)
        {
            existing
        } else {
            self.grow_slots()?;
            self.find_vacant_slot(tag)?
        };
        *self.slots.get_mut(slot)? = tag | u64::from(id);
        self.data.push_str(name);
        self.offsets.push(self.data.len());
        Some(NameId(id))
    }

    pub fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.intern(name)
    }

    fn matches_bytes(&self, id: u32, data: &[u8], name: &[u8]) -> bool {
        let Some(idx) = usize::try_from(id).ok() else {
            return false;
        };
        let Some(&start) = self.offsets.get(idx) else {
            return false;
        };
        let Some(&end) = idx.checked_add(1).and_then(|next| self.offsets.get(next)) else {
            return false;
        };
        data.get(start..end) == Some(name)
    }

    fn find_vacant_slot(&self, tag: u64) -> Option<usize> {
        let mask = self.slots.len().checked_sub(1)?;
        let mut index = name_home(tag, mask);
        for _ in 0..self.slots.len() {
            let found = *self.slots.get(index)?;
            if found == NAME_EMPTY {
                return Some(index);
            }
            index = index.wrapping_add(1) & mask;
        }
        None
    }

    fn grow_slots(&mut self) -> Option<()> {
        let factor = if self.slots.len() < NAME_SMALL_SLOTS {
            4
        } else {
            2
        };
        let size = self.slots.len().checked_mul(factor)?.max(NAME_INIT_SLOTS);
        let old = core::mem::replace(&mut self.slots, vec![NAME_EMPTY; size]);
        let mask = size.checked_sub(1)?;
        for entry in old {
            if entry != NAME_EMPTY {
                let mut index = name_home(entry & NAME_TAG_BITS, mask);
                loop {
                    let slot = self.slots.get_mut(index)?;
                    if *slot == NAME_EMPTY {
                        *slot = entry;
                        break;
                    }
                    index = index.wrapping_add(1) & mask;
                }
            }
        }
        Some(())
    }
}

fn name_home(tag: u64, mask: usize) -> usize {
    usize::try_from(tag.wrapping_shr(32)).unwrap_or(usize::MAX) & mask
}

fn name_id_of(entry: u64) -> u32 {
    u32::try_from(entry & !NAME_TAG_BITS).unwrap_or(u32::MAX)
}

fn fold_mix(lhs: u64, rhs: u64) -> u64 {
    let product = u128::from(lhs).wrapping_mul(u128::from(rhs));
    let low = u64::try_from(product & u128::from(u64::MAX)).unwrap_or(0);
    let high = u64::try_from(product.wrapping_shr(64)).unwrap_or(0);
    low ^ high
}

fn hash_name(name: &str) -> u64 {
    let bytes = name.as_bytes();
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    let mut seed = NAME_SEED ^ len_u64.wrapping_mul(NAME_SPREAD);
    if let (Some(first), Some(last)) = (bytes.first_chunk::<8>(), bytes.last_chunk::<8>()) {
        let mut body = bytes;
        while let Some((w0, rest1)) = body.split_first_chunk::<8>()
            && let Some((w1, rest2)) = rest1.split_first_chunk::<8>()
        {
            seed = fold_mix(
                u64::from_le_bytes(*w0) ^ seed,
                u64::from_le_bytes(*w1) ^ NAME_SETTLE,
            ) ^ NAME_SPREAD;
            body = rest2;
        }
        if let Some(mid) = body.first_chunk::<8>() {
            return fold_mix(
                u64::from_le_bytes(*mid) ^ seed,
                u64::from_le_bytes(*last) ^ NAME_SETTLE,
            );
        }
        return fold_mix(
            u64::from_le_bytes(*first) ^ seed,
            u64::from_le_bytes(*last) ^ NAME_SETTLE,
        );
    }
    if let (Some(first), Some(last)) = (bytes.first_chunk::<4>(), bytes.last_chunk::<4>()) {
        return fold_mix(
            u64::from(u32::from_le_bytes(*first)) ^ seed,
            u64::from(u32::from_le_bytes(*last)) ^ NAME_SETTLE,
        );
    }
    let small = match bytes {
        [a] => u64::from(*a),
        [a, b] => u64::from(u16::from_le_bytes([*a, *b])),
        [a, b, c] => u64::from(u16::from_le_bytes([*a, *b])) | u64::from(*c).wrapping_shl(16),
        _ => 0_u64,
    };
    fold_mix(small ^ seed, len_u64 ^ NAME_SETTLE)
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
    imax_flag: u8,
}

type MaxOnlyRhs = (u32, usize, Option<BTreeMap<NameId, u32>>);

#[derive(Clone, Copy)]
enum LeqBound {
    Exact(u32),
    AtLeast(u32),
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
            (Self::AtLeast(left), Self::AtLeast(right)) => Self::AtLeast(left.min(right)),
            (Self::AtLeast(floor), Self::Exact(exact))
            | (Self::Exact(exact), Self::AtLeast(floor)) => {
                if floor >= exact {
                    Self::Exact(exact)
                } else {
                    Self::AtLeast(floor)
                }
            }
            (Self::Impossible, _) | (_, Self::Impossible) => Self::Impossible,
            (Self::Below(left), Self::Below(right)) => Self::Below(left.min(right)),
            (Self::Below(limit), Self::Exact(max_off))
            | (Self::Exact(max_off), Self::Below(limit)) => {
                Self::Below(limit.min(max_off.saturating_add(1)))
            }
            (Self::Below(limit), Self::AtLeast(_)) | (Self::AtLeast(_), Self::Below(limit)) => {
                Self::Below(limit)
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PosDep {
    None,
    One(NameId),
    Many(Vec<NameId>),
}

impl PosDep {
    fn union(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::None, rhs) => rhs.clone(),
            (lhs, Self::None) => lhs.clone(),
            (Self::One(a), Self::One(b)) => match a.cmp(b) {
                core::cmp::Ordering::Equal => Self::One(*a),
                core::cmp::Ordering::Less => Self::Many(vec![*a, *b]),
                core::cmp::Ordering::Greater => Self::Many(vec![*b, *a]),
            },
            (Self::One(a), Self::Many(bs)) | (Self::Many(bs), Self::One(a)) => {
                let mut merged = bs.clone();
                if let Err(idx) = merged.binary_search(a) {
                    merged.insert(idx, *a);
                }
                Self::Many(merged)
            }
            (Self::Many(a), Self::Many(b)) => {
                let mut merged = a.clone();
                for param in b {
                    if let Err(idx) = merged.binary_search(param) {
                        merged.insert(idx, *param);
                    }
                }
                Self::Many(merged)
            }
        }
    }

    fn without(&self, param: NameId) -> Self {
        match self {
            Self::None => Self::None,
            Self::One(p) => {
                if *p == param {
                    Self::None
                } else {
                    Self::One(*p)
                }
            }
            Self::Many(ps) => {
                let mut next = Vec::with_capacity(ps.len());
                for &p in ps {
                    if p != param {
                        next.push(p);
                    }
                }
                match next.as_slice() {
                    [] => Self::None,
                    [only] => Self::One(*only),
                    _ => Self::Many(next),
                }
            }
        }
    }

    fn is_subset_of(&self, active: &[NameId]) -> bool {
        match self {
            Self::None => true,
            Self::One(p) => active.binary_search(p).is_ok(),
            Self::Many(ps) => ps.iter().all(|p| active.binary_search(p).is_ok()),
        }
    }

    fn min_depth(&self, depths: &BTreeMap<NameId, usize>) -> usize {
        match self {
            Self::None => usize::MAX,
            Self::One(p) => depths.get(p).copied().unwrap_or(0),
            Self::Many(ps) => ps
                .iter()
                .map(|p| depths.get(p).copied().unwrap_or(0))
                .min()
                .unwrap_or(usize::MAX),
        }
    }
}

fn pick_better_cover(
    first: (Option<u32>, PosDep),
    second: (Option<u32>, PosDep),
    depths: &BTreeMap<NameId, usize>,
) -> (Option<u32>, PosDep) {
    match (first.0, second.0) {
        (Some(a), Some(b)) => match a.cmp(&b) {
            core::cmp::Ordering::Greater => first,
            core::cmp::Ordering::Less => second,
            core::cmp::Ordering::Equal => {
                if second.1.min_depth(depths) > first.1.min_depth(depths) {
                    second
                } else {
                    first
                }
            }
        },
        (Some(_), None) => first,
        (None, Some(_)) => second,
        (None, None) => (None, PosDep::None),
    }
}

type CoverCache = BTreeMap<(LevelId, Option<NameId>, u32), (Option<u32>, PosDep)>;

const MAX_POS_IDS: usize = 4096;

struct LeqMemo {
    rhs: LevelId,
    rhs_shared: bool,
    track_leaf_params: bool,
    imax_params: BTreeSet<NameId>,
    guarded_leaf_params: BTreeSet<NameId>,
    leaf_boosts: BTreeMap<NameId, u32>,
    rhs_direct: BTreeMap<LevelId, u32>,
    lhs_succ: BTreeMap<LevelId, bool>,
    lhs_valid: BTreeMap<LevelId, bool>,
    positive: Vec<NameId>,
    positive_depth: BTreeMap<NameId, usize>,
    pos_ids: BTreeMap<Vec<NameId>, u32>,
    leq: BTreeMap<(LevelId, u32, u32), (LeqBound, PosDep)>,
    leq_lt: BTreeMap<(LevelId, u32, u32), u32>,
    leq_uncond: BTreeMap<(LevelId, u32), u32>,
    leq_witness: BTreeMap<(LevelId, u32), (PosDep, u32)>,
    covers_max: CoverCache,
}

impl LeqMemo {
    fn push_positive(
        &mut self,
        param: NameId,
        current_id: u32,
        current_boost: u32,
    ) -> Option<(u32, u32, Option<usize>)> {
        if self.track_leaf_params
            && let Some(&boost) = self.leaf_boosts.get(&param)
        {
            return Some((current_id, current_boost.max(boost), None));
        }
        let relevant = self.imax_params.contains(&param)
            || (self.track_leaf_params && self.guarded_leaf_params.contains(&param));
        if !relevant {
            return Some((current_id, current_boost, None));
        }
        let Err(idx) = self.positive.binary_search(&param) else {
            return Some((current_id, current_boost, None));
        };
        self.positive.insert(idx, param);
        if let Some(&id) = self.pos_ids.get(&self.positive) {
            let depth = self.positive_depth.len();
            self.positive_depth.insert(param, depth);
            return Some((id, current_boost, Some(idx)));
        }
        if self.pos_ids.len() >= MAX_POS_IDS {
            self.positive.remove(idx);
            return None;
        }
        let Some(next_id) = u32::try_from(self.pos_ids.len()).ok() else {
            self.positive.remove(idx);
            return None;
        };
        self.pos_ids.insert(self.positive.clone(), next_id);
        let depth = self.positive_depth.len();
        self.positive_depth.insert(param, depth);
        Some((next_id, current_boost, Some(idx)))
    }

    fn record_uncond(&mut self, lhs: LevelId, leaf_boost: u32, floor: u32) {
        let slot = self.leq_uncond.entry((lhs, leaf_boost)).or_insert(floor);
        if floor > *slot {
            *slot = floor;
        }
    }

    fn record_witness(&mut self, lhs: LevelId, leaf_boost: u32, dep: &PosDep, floor: u32) {
        if *dep == PosDep::None {
            self.record_uncond(lhs, leaf_boost, floor);
            return;
        }
        let key = (lhs, leaf_boost);
        if let Some((existing_dep, existing_floor)) = self.leq_witness.get(&key)
            && *existing_floor >= floor
            && existing_dep.min_depth(&self.positive_depth) >= dep.min_depth(&self.positive_depth)
        {
            return;
        }
        self.leq_witness.insert(key, (dep.clone(), floor));
    }

    fn record_leq(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        leaf_boost: u32,
        bound: LeqBound,
        dep: &PosDep,
    ) {
        let key = (lhs, pos_id, leaf_boost);
        match bound {
            LeqBound::Exact(floor) => {
                self.record_witness(lhs, leaf_boost, dep, floor);
                self.leq.insert(key, (bound, dep.clone()));
            }
            LeqBound::AtLeast(floor) => {
                self.record_witness(lhs, leaf_boost, dep, floor);
            }
            LeqBound::Impossible => {
                self.leq.insert(key, (bound, PosDep::None));
            }
            LeqBound::Below(k) => {
                let slot = self.leq_lt.entry(key).or_insert(k);
                if k < *slot {
                    *slot = k;
                }
            }
        }
    }
}

const UNKNOWN: LevelId = LevelId(u32::MAX);
const FAST_IMAX_HEIGHT: u32 = 2;
const FAST_POSITIVE_CAP: usize = 4;
const FAST_MAX_PARAMS: usize = 64;
const FAST_MAX_STACK: usize = 64;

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
        if self.exhausted {
            return None;
        }
        if self.leq_normalized(lhs, rhs) {
            return Some(rhs);
        }
        if self.exhausted {
            return None;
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
                if self.leq_normalized(lhs, rhs) {
                    return Some(rhs);
                }
                if self.exhausted {
                    return None;
                }
                let mut imax_memo = BTreeMap::new();
                let mut max_memo = BTreeMap::new();
                let ab = self.mk_imax_normalized_memo(lhs, b, &mut imax_memo, &mut max_memo)?;
                let ac = self.mk_imax_normalized_memo(lhs, c, &mut imax_memo, &mut max_memo)?;
                self.mk_max_normalized_memo(ab, ac, &mut max_memo)
            }
            Level::IMax(b, c) => {
                let ab = self.mk_max_normalized(lhs, b)?;
                self.mk_imax_normalized(ab, c)
            }
            Level::Param(_) => self.intern_node(Level::IMax(lhs, rhs)),
            Level::Zero | Level::Succ(_) => None,
        }
    }

    fn mk_imax_normalized_memo(
        &mut self,
        lhs: LevelId,
        rhs: LevelId,
        imax_memo: &mut BTreeMap<(LevelId, LevelId), LevelId>,
        max_memo: &mut BTreeMap<(LevelId, LevelId), LevelId>,
    ) -> Option<LevelId> {
        if !self.burn() {
            return None;
        }
        let rhs_meta = self.get_meta(rhs)?;
        if rhs_meta.zero {
            return Some(self.zero());
        }
        if rhs_meta.nonzero {
            return self.mk_max_normalized_memo(lhs, rhs, max_memo);
        }
        if lhs == rhs || lhs == self.zero() {
            return Some(rhs);
        }
        if let Some(Level::Succ(inner)) = self.get(lhs)
            && self.is_always_zero(inner)
        {
            return Some(rhs);
        }
        let key = (lhs, rhs);
        if let Some(&cached) = imax_memo.get(&key) {
            return Some(cached);
        }
        let out = match self.get(rhs)? {
            Level::Max(b, c) => {
                let ab = self.mk_imax_normalized_memo(lhs, b, imax_memo, max_memo)?;
                let ac = self.mk_imax_normalized_memo(lhs, c, imax_memo, max_memo)?;
                self.mk_max_normalized_memo(ab, ac, max_memo)?
            }
            Level::IMax(b, c) => {
                let ab = self.mk_max_normalized_memo(lhs, b, max_memo)?;
                self.mk_imax_normalized_memo(ab, c, imax_memo, max_memo)?
            }
            Level::Param(_) => self.intern_node(Level::IMax(lhs, rhs))?,
            Level::Zero | Level::Succ(_) => return None,
        };
        if !self.exhausted {
            imax_memo.insert(key, out);
        }
        Some(out)
    }

    fn mk_max_normalized_memo(
        &mut self,
        lhs: LevelId,
        rhs: LevelId,
        max_memo: &mut BTreeMap<(LevelId, LevelId), LevelId>,
    ) -> Option<LevelId> {
        let key = if lhs.0 <= rhs.0 {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        if let Some(&cached) = max_memo.get(&key) {
            if !self.burn() {
                return None;
            }
            return Some(cached);
        }
        let out = self.mk_max_normalized(lhs, rhs)?;
        if !self.exhausted {
            max_memo.insert(key, out);
        }
        Some(out)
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
                imax_flag: 0,
            },
            Level::Param(_) => LevelMeta {
                height: 0,
                nonzero: false,
                zero: false,
                has_param: true,
                imax_flag: 0,
            },
            Level::Succ(inner) => {
                let inner = self.get_meta(inner)?;
                LevelMeta {
                    height: inner.height.checked_add(1)?,
                    nonzero: true,
                    zero: false,
                    has_param: inner.has_param,
                    imax_flag: inner.imax_flag,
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
                    imax_flag: match (imax, lhs.imax_flag, rhs.imax_flag) {
                        (false, 0, 0) => 0,
                        _ => 1,
                    },
                }
            }
        })
    }
}

fn push_max_pending(
    pending: &mut [(LevelId, u32); FAST_MAX_STACK],
    len: &mut usize,
    id: LevelId,
    off: u32,
) -> bool {
    let Some(slice) = pending.get_mut(..*len) else {
        return false;
    };
    for entry in slice {
        if entry.0 == id {
            if off > entry.1 {
                entry.1 = off;
            }
            return true;
        }
    }
    let Some(slot) = pending.get_mut(*len) else {
        return false;
    };
    let Some(next) = len.checked_add(1) else {
        return false;
    };
    *slot = (id, off);
    *len = next;
    true
}

fn pop_max_pending(
    pending: &mut [(LevelId, u32); FAST_MAX_STACK],
    len: &mut usize,
) -> Option<(LevelId, u32)> {
    if *len == 0 {
        return None;
    }
    let slice = pending.get(..*len)?;
    let mut best_idx = 0_usize;
    let mut best = *slice.first()?;
    for (idx, &item) in slice.iter().enumerate().skip(1) {
        if item.0 > best.0 {
            best_idx = idx;
            best = item;
        }
    }
    let last_idx = len.saturating_sub(1);
    let last = *pending.get(last_idx)?;
    *pending.get_mut(best_idx)? = last;
    *len = last_idx;
    Some(best)
}

fn upsert_param_sup(
    param_sups: &mut [(NameId, u32); FAST_MAX_PARAMS],
    len: &mut usize,
    param: NameId,
    off: u32,
) -> bool {
    let Some(slice) = param_sups.get_mut(..*len) else {
        return false;
    };
    for entry in slice {
        if entry.0 == param {
            if off > entry.1 {
                entry.1 = off;
            }
            return true;
        }
    }
    let Some(slot) = param_sups.get_mut(*len) else {
        return false;
    };
    let Some(next) = len.checked_add(1) else {
        return false;
    };
    *slot = (param, off);
    *len = next;
    true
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
mod tests;
