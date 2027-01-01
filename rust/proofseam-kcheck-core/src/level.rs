use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::limits::{DEFAULT_MAX_NODES, Limits, MAX_LEVEL_HEIGHT, payload_limit};
use crate::table::{Entry, InternTable, hash_words, pair_key};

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
        if let (Some(lhs_meta), Some(rhs_meta)) = (self.get_meta(lhs), self.get_meta(rhs)) {
            if lhs_meta.imax_flag == 0 && rhs_meta.imax_flag == 0 {
                return self.leq_max_only(lhs, offset, rhs);
            }
            if lhs_meta.height <= FAST_IMAX_HEIGHT && rhs_meta.height <= FAST_IMAX_HEIGHT {
                let mut positive = [NameId(0); FAST_POSITIVE_CAP];
                let mut pos_len = 0_usize;
                return self.leq_offset_fast(lhs, offset, rhs, &mut positive, &mut pos_len);
            }
        }
        let Some(mut memo) = self.build_leq_memo(lhs, rhs, offset) else {
            return false;
        };
        self.leq_offset(lhs, offset, 0, &mut memo)
    }

    fn leq_max_only(&mut self, lhs: LevelId, initial_offset: u32, rhs: LevelId) -> bool {
        let mut param_sups = [(NameId(0), 0_u32); FAST_MAX_PARAMS];
        let mut stack = [(LevelId(0), 0_u32); FAST_MAX_STACK];
        let Some((const_sup, sup_len, spilled_sups)) =
            self.collect_max_only_rhs(rhs, &mut param_sups, &mut stack)
        else {
            return false;
        };
        if let Some(map_sups) = spilled_sups {
            self.check_max_only_lhs_map(lhs, initial_offset, const_sup, &map_sups)
        } else {
            let Some(sups) = param_sups.get(..sup_len) else {
                return false;
            };
            self.check_max_only_lhs(lhs, initial_offset, const_sup, sups, &mut stack)
        }
    }

    fn collect_max_only_rhs(
        &mut self,
        rhs: LevelId,
        param_sups: &mut [(NameId, u32); FAST_MAX_PARAMS],
        stack: &mut [(LevelId, u32); FAST_MAX_STACK],
    ) -> Option<MaxOnlyRhs> {
        let mut const_sup = 0_u32;
        let mut sup_len = 0_usize;
        let mut plen = 1_usize;
        *stack.get_mut(0)? = (rhs, 0_u32);
        while let Some((cur, off)) = pop_max_pending(stack, &mut plen) {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                    if !upsert_param_sup(param_sups, &mut sup_len, param, off) {
                        let mut spilled_pending = BTreeMap::new();
                        for &(id, p_off) in stack.get(..plen)? {
                            let slot = spilled_pending.entry(id).or_insert(p_off);
                            if p_off > *slot {
                                *slot = p_off;
                            }
                        }
                        let mut spilled_sups = BTreeMap::new();
                        for &(known, p_off) in param_sups.get(..sup_len)? {
                            spilled_sups.insert(known, p_off);
                        }
                        let slot = spilled_sups.entry(param).or_insert(off);
                        if off > *slot {
                            *slot = off;
                        }
                        let total_const = self.finish_max_only_rhs_map(
                            const_sup,
                            &mut spilled_pending,
                            &mut spilled_sups,
                        )?;
                        return Some((total_const, 0, Some(spilled_sups)));
                    }
                }
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1)
                        && !push_max_pending(stack, &mut plen, inner, next)
                    {
                        return self.spill_max_only_rhs(
                            const_sup,
                            param_sups.get(..sup_len)?,
                            stack.get(..plen)?,
                            Some((inner, next)),
                            None,
                        );
                    }
                }
                Some(Level::Max(left, right)) => {
                    let pushed_left = push_max_pending(stack, &mut plen, left, off);
                    let pushed_right =
                        pushed_left && push_max_pending(stack, &mut plen, right, off);
                    if !pushed_right {
                        return self.spill_max_only_rhs(
                            const_sup,
                            param_sups.get(..sup_len)?,
                            stack.get(..plen)?,
                            if pushed_left {
                                Some((right, off))
                            } else {
                                Some((left, off))
                            },
                            if pushed_left {
                                None
                            } else {
                                Some((right, off))
                            },
                        );
                    }
                }
                Some(Level::IMax(..)) | None => return None,
            }
        }
        Some((const_sup, sup_len, None))
    }

    fn spill_max_only_rhs(
        &mut self,
        const_sup: u32,
        param_sups: &[(NameId, u32)],
        pending: &[(LevelId, u32)],
        extra_first: Option<(LevelId, u32)>,
        extra_second: Option<(LevelId, u32)>,
    ) -> Option<MaxOnlyRhs> {
        let mut spilled_pending = BTreeMap::new();
        for &(id, p_off) in pending {
            let slot = spilled_pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        for (id, p_off) in [extra_first, extra_second].into_iter().flatten() {
            let slot = spilled_pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        let mut spilled_sups = BTreeMap::new();
        for &(known, p_off) in param_sups {
            spilled_sups.insert(known, p_off);
        }
        let total_const =
            self.finish_max_only_rhs_map(const_sup, &mut spilled_pending, &mut spilled_sups)?;
        Some((total_const, 0, Some(spilled_sups)))
    }

    fn finish_max_only_rhs_map(
        &mut self,
        mut const_sup: u32,
        pending: &mut BTreeMap<LevelId, u32>,
        param_sups: &mut BTreeMap<NameId, u32>,
    ) -> Option<u32> {
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                    let slot = param_sups.entry(param).or_insert(off);
                    if off > *slot {
                        *slot = off;
                    }
                }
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
                Some(Level::IMax(..)) | None => return None,
            }
        }
        Some(const_sup)
    }

    fn check_max_only_lhs(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        const_sup: u32,
        param_sups: &[(NameId, u32)],
        stack: &mut [(LevelId, u32); FAST_MAX_STACK],
    ) -> bool {
        let mut plen = 1_usize;
        let Some(first) = stack.get_mut(0) else {
            return false;
        };
        *first = (lhs, initial_offset);
        while let Some((cur, off)) = pop_max_pending(stack, &mut plen) {
            if !self.burn() {
                return false;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        return false;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        return false;
                    }
                    let mut rhs_off = None;
                    for &(known, sup_off) in param_sups {
                        if known == param {
                            rhs_off = Some(sup_off);
                            break;
                        }
                    }
                    if rhs_off.is_none_or(|max_off| off > max_off) {
                        return false;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let Some(next) = off.checked_add(1) else {
                        return false;
                    };
                    if !push_max_pending(stack, &mut plen, inner, next) {
                        let Some(rest) = stack.get(..plen) else {
                            return false;
                        };
                        return self.spill_max_only_lhs(
                            const_sup,
                            param_sups,
                            None,
                            rest,
                            (inner, next),
                            None,
                        );
                    }
                }
                Some(Level::Max(left, right)) => {
                    let pushed_left = push_max_pending(stack, &mut plen, left, off);
                    let pushed_right =
                        pushed_left && push_max_pending(stack, &mut plen, right, off);
                    if !pushed_right {
                        let Some(rest) = stack.get(..plen) else {
                            return false;
                        };
                        return self.spill_max_only_lhs(
                            const_sup,
                            param_sups,
                            None,
                            rest,
                            if pushed_left {
                                (right, off)
                            } else {
                                (left, off)
                            },
                            if pushed_left {
                                None
                            } else {
                                Some((right, off))
                            },
                        );
                    }
                }
                Some(Level::IMax(..)) | None => return false,
            }
        }
        true
    }

    fn check_max_only_lhs_map(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        const_sup: u32,
        param_sups: &BTreeMap<NameId, u32>,
    ) -> bool {
        self.spill_max_only_lhs(
            const_sup,
            &[],
            Some(param_sups),
            &[],
            (lhs, initial_offset),
            None,
        )
    }

    fn spill_max_only_lhs(
        &mut self,
        const_sup: u32,
        slice_sups: &[(NameId, u32)],
        map_sups: Option<&BTreeMap<NameId, u32>>,
        rest: &[(LevelId, u32)],
        extra_first: (LevelId, u32),
        extra_second: Option<(LevelId, u32)>,
    ) -> bool {
        let mut pending = BTreeMap::new();
        for &(id, p_off) in rest {
            let slot = pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        for (id, p_off) in [Some(extra_first), extra_second].into_iter().flatten() {
            let slot = pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return false;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        return false;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        return false;
                    }
                    let rhs_off = map_sups.map_or_else(
                        || {
                            slice_sups
                                .iter()
                                .find_map(|&(known, sup_off)| (known == param).then_some(sup_off))
                        },
                        |map| map.get(&param).copied(),
                    );
                    if rhs_off.is_none_or(|max_off| off > max_off) {
                        return false;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let Some(next) = off.checked_add(1) else {
                        return false;
                    };
                    let slot = pending.entry(inner).or_insert(next);
                    if next > *slot {
                        *slot = next;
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
                Some(Level::IMax(..)) | None => return false,
            }
        }
        true
    }

    fn leq_offset_fast(
        &mut self,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
        positive: &mut [NameId; FAST_POSITIVE_CAP],
        pos_len: &mut usize,
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == rhs && offset == 0 {
            return true;
        }
        match self.get(lhs) {
            Some(Level::Zero) => {
                if offset == 0 {
                    return self.burn();
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                self.covers_fast(rhs, None, offset, active)
            }
            Some(Level::Param(param)) => {
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                if offset > 0 {
                    if !self.covers_fast(rhs, None, offset, active) {
                        return false;
                    }
                } else if !self.burn() {
                    return false;
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                self.covers_fast(rhs, Some(param), offset, active)
            }
            Some(Level::Succ(inner)) => offset
                .checked_add(1)
                .is_some_and(|next| self.leq_offset_fast(inner, next, rhs, positive, pos_len)),
            Some(Level::Max(left, right)) => {
                self.leq_offset_fast(left, offset, rhs, positive, pos_len)
                    && self.leq_offset_fast(right, offset, rhs, positive, pos_len)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return false;
                };
                if !self.leq_offset_fast(guard, offset, rhs, positive, pos_len) {
                    return false;
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                let already = active.contains(&param);
                let pushed = if already {
                    false
                } else {
                    let Some(slot) = positive.get_mut(*pos_len) else {
                        return false;
                    };
                    let Some(next) = pos_len.checked_add(1) else {
                        return false;
                    };
                    *slot = param;
                    *pos_len = next;
                    true
                };
                let ok = self.leq_offset_fast(body, offset, rhs, positive, pos_len);
                if pushed {
                    *pos_len = pos_len.saturating_sub(1);
                }
                ok
            }
            None => false,
        }
    }

    fn covers_fast(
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
            Some(Level::Param(param)) => unbounded.map_or_else(
                || offset == 1 && positive.contains(&param),
                |target| param == target && offset == 0,
            ),
            Some(Level::Succ(inner)) => {
                self.covers_fast(inner, unbounded, offset.saturating_sub(1), positive)
            }
            Some(Level::Max(left, right)) => {
                self.covers_fast(left, unbounded, offset, positive)
                    || self.covers_fast(right, unbounded, offset, positive)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return false;
                };
                if unbounded != Some(param) && !positive.contains(&param) {
                    return false;
                }
                self.covers_fast(body, unbounded, offset, positive)
                    || self.covers_fast(guard, unbounded, offset, positive)
            }
            Some(Level::Zero) | None => false,
        }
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
        let mut unguarded_depth = BTreeMap::new();
        let mut pending = BTreeMap::new();
        pending.insert(rhs, 0_u32);
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            rhs_direct.insert(cur, off);
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    let slot = unguarded_depth.entry(param).or_insert(off);
                    *slot = (*slot).max(off);
                }
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1) {
                        let slot = pending.entry(inner).or_insert(next);
                        *slot = (*slot).max(next);
                    }
                }
                Some(Level::Max(left, right)) => {
                    for child in [left, right] {
                        let slot = pending.entry(child).or_insert(off);
                        *slot = (*slot).max(off);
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
            guarded_leaf_params: BTreeSet::new(),
            leaf_boosts: BTreeMap::new(),
            rhs_direct,
            lhs_succ: BTreeMap::new(),
            lhs_valid: BTreeMap::new(),
            positive: Vec::new(),
            positive_depth: BTreeMap::new(),
            pos_ids,
            leq: BTreeMap::new(),
            leq_lt: BTreeMap::new(),
            leq_uncond: BTreeMap::new(),
            leq_witness: BTreeMap::new(),
            covers_max: BTreeMap::new(),
        };
        if !memo.track_leaf_params {
            memo.track_leaf_params = self.lhs_has_succ(lhs, &mut memo)?;
        }
        if memo.track_leaf_params {
            self.classify_leaf_params(rhs, leaf_params, &unguarded_depth, &mut memo)?;
        }
        Some(memo)
    }

    fn classify_leaf_params(
        &mut self,
        rhs: LevelId,
        leaf_params: BTreeSet<NameId>,
        unguarded_depth: &BTreeMap<NameId, u32>,
        memo: &mut LeqMemo,
    ) -> Option<()> {
        if !leaf_params.iter().any(|p| !memo.imax_params.contains(p)) {
            return Some(());
        }
        let any_depth = self.collect_leaf_max_depths(rhs)?;
        for param in leaf_params {
            if memo.imax_params.contains(&param) {
                continue;
            }
            match (unguarded_depth.get(&param), any_depth.get(&param)) {
                (Some(&direct_d), Some(&max_d)) if direct_d == max_d => {
                    memo.leaf_boosts.insert(param, direct_d.saturating_add(1));
                }
                (None, None) => {}
                _ => {
                    memo.guarded_leaf_params.insert(param);
                }
            }
        }
        Some(())
    }

    fn collect_leaf_max_depths(&mut self, rhs: LevelId) -> Option<BTreeMap<NameId, u32>> {
        let mut depths = BTreeMap::new();
        let mut pending = BTreeMap::new();
        pending.insert(rhs, 0_u32);
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    let slot = depths.entry(param).or_insert(off);
                    if off > *slot {
                        *slot = off;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let next = off.saturating_add(1);
                    let slot = pending.entry(inner).or_insert(next);
                    if next > *slot {
                        *slot = next;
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
                Some(Level::IMax(body, guard)) => {
                    if matches!(self.get(guard), Some(Level::Param(_))) {
                        for child in [body, guard] {
                            let slot = pending.entry(child).or_insert(off);
                            if off > *slot {
                                *slot = off;
                            }
                        }
                    }
                }
                Some(Level::Zero) | None => {}
            }
        }
        Some(depths)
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
            full_memo.positive_depth.clone_from(&memo.positive_depth);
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
            self.leq_max_offset(lhs, pos_id, 0, offset, memo),
            Some((LeqBound::Exact(max_off) | LeqBound::AtLeast(max_off), _)) if offset <= max_off
        )
    }

    fn leq_max_offset(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        leaf_boost: u32,
        min_needed: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        if !self.burn() {
            return None;
        }
        if lhs == memo.rhs {
            return Some((LeqBound::Exact(0), PosDep::None));
        }
        let key = (lhs, pos_id, leaf_boost);
        if let Some((cached_bound, cached_dep)) = memo.leq.get(&key) {
            return Some((*cached_bound, cached_dep.clone()));
        }
        if let Some(&floor) = memo.leq_uncond.get(&(lhs, leaf_boost))
            && min_needed <= floor
        {
            return Some((LeqBound::AtLeast(floor), PosDep::None));
        }
        if let Some((wit_dep, floor)) = memo.leq_witness.get(&(lhs, leaf_boost))
            && min_needed <= *floor
            && wit_dep.is_subset_of(&memo.positive)
        {
            return Some((LeqBound::AtLeast(*floor), wit_dep.clone()));
        }
        if let Some(&lt) = memo.leq_lt.get(&key)
            && min_needed >= lt
        {
            return Some((LeqBound::Below(lt), PosDep::None));
        }
        if let Some(&r_off) = memo.rhs_direct.get(&lhs)
            && min_needed <= r_off
            && self
                .get_meta(lhs)
                .and_then(|meta| r_off.checked_add(meta.height))
                .is_some()
        {
            let well_formed = self.lhs_is_well_formed(lhs, memo)?;
            if well_formed {
                memo.record_uncond(lhs, leaf_boost, r_off);
                return Some((LeqBound::AtLeast(r_off), PosDep::None));
            }
        }
        let (bound, dep) = self.eval_leq_max_offset(lhs, pos_id, leaf_boost, min_needed, memo)?;
        if !self.exhausted {
            memo.record_leq(lhs, pos_id, leaf_boost, bound, &dep);
        }
        Some((bound, dep))
    }

    fn eval_leq_max_offset(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        leaf_boost: u32,
        min_needed: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        match self.get(lhs) {
            Some(Level::Zero) => {
                if memo.track_leaf_params {
                    let (base_opt, base_dep) =
                        self.covers_max_offset_dep(memo.rhs, None, pos_id, memo)?;
                    let base = base_opt?;
                    Some(if leaf_boost >= base {
                        (LeqBound::Exact(leaf_boost), PosDep::None)
                    } else {
                        (LeqBound::Exact(base), base_dep)
                    })
                } else {
                    Some((LeqBound::Exact(0), PosDep::None))
                }
            }
            Some(Level::Param(param)) => self.covers_param_bound(param, pos_id, leaf_boost, memo),
            Some(Level::Succ(inner)) => {
                let Some(inner_min) = min_needed.checked_add(1) else {
                    return Some((LeqBound::Below(u32::MAX), PosDep::None));
                };
                let (inner_bound, inner_dep) =
                    self.leq_max_offset(inner, pos_id, leaf_boost, inner_min, memo)?;
                let shifted = match inner_bound {
                    LeqBound::Exact(m) => m
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::Exact),
                    LeqBound::AtLeast(m) => m
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::AtLeast),
                    LeqBound::Impossible => LeqBound::Impossible,
                    LeqBound::Below(k) => k
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::Below),
                };
                Some((shifted, inner_dep))
            }
            Some(Level::Max(left, right)) => {
                let (first, first_dep) =
                    self.leq_max_offset(left, pos_id, leaf_boost, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    return Some((early, PosDep::None));
                }
                let (second, second_dep) =
                    self.leq_max_offset(right, pos_id, leaf_boost, min_needed, memo)?;
                let combined = first.combine(second);
                let dep = if matches!(combined, LeqBound::Exact(_) | LeqBound::AtLeast(_)) {
                    first_dep.union(&second_dep)
                } else {
                    PosDep::None
                };
                Some((combined, dep))
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return Some((LeqBound::Impossible, PosDep::None));
                };
                let (first, first_dep) =
                    self.leq_max_offset(guard, pos_id, leaf_boost, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    return Some((early, PosDep::None));
                }
                let Some((next_pos_id, next_boost, inserted)) =
                    memo.push_positive(param, pos_id, leaf_boost)
                else {
                    self.exhausted = true;
                    return None;
                };
                let second = self.leq_max_offset(body, next_pos_id, next_boost, min_needed, memo);
                if let Some(idx) = inserted {
                    memo.positive.remove(idx);
                    memo.positive_depth.remove(&param);
                }
                let (second_bound, second_dep) = second?;
                let combined = first.combine(second_bound);
                let dep = if matches!(combined, LeqBound::Exact(_) | LeqBound::AtLeast(_)) {
                    let body_dep = if inserted.is_some() {
                        second_dep.without(param)
                    } else {
                        second_dep
                    };
                    first_dep.union(&body_dep)
                } else {
                    PosDep::None
                };
                Some((combined, dep))
            }
            None => Some((LeqBound::Impossible, PosDep::None)),
        }
    }

    fn covers_param_bound(
        &mut self,
        param: NameId,
        pos_id: u32,
        leaf_boost: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        if !memo.track_leaf_params {
            return if memo.rhs_shared || !memo.positive.is_empty() {
                let (target, target_dep) =
                    self.covers_max_offset_dep(memo.rhs, Some(param), pos_id, memo)?;
                Some(if target.is_some() {
                    (LeqBound::Exact(0), target_dep)
                } else {
                    (LeqBound::Impossible, PosDep::None)
                })
            } else {
                let ok = self.covers(memo.rhs, Some(param), 0, &memo.positive);
                if self.exhausted {
                    return None;
                }
                Some(if ok {
                    (LeqBound::Exact(0), PosDep::None)
                } else {
                    (LeqBound::Impossible, PosDep::None)
                })
            };
        }
        let (base_opt, base_dep) = self.covers_max_offset_dep(memo.rhs, None, pos_id, memo)?;
        let base = base_opt?;
        let (target_opt, target_dep) =
            self.covers_max_offset_dep(memo.rhs, Some(param), pos_id, memo)?;
        Some(
            target_opt.map_or((LeqBound::Impossible, PosDep::None), |target_off| {
                if leaf_boost >= base {
                    (LeqBound::Exact(leaf_boost.min(target_off)), target_dep)
                } else {
                    (
                        LeqBound::Exact(base.min(target_off)),
                        base_dep.union(&target_dep),
                    )
                }
            }),
        )
    }

    fn covers_max_offset_dep(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        pos_id: u32,
        memo: &mut LeqMemo,
    ) -> Option<(Option<u32>, PosDep)> {
        if !self.burn() {
            return None;
        }
        let key = (rhs, unbounded, pos_id);
        if let Some(cached) = memo.covers_max.get(&key) {
            return Some(cached.clone());
        }
        let out = match self.get(rhs) {
            Some(Level::Param(p)) => unbounded.map_or_else(
                || {
                    if memo.positive.binary_search(&p).is_ok() {
                        (Some(1), PosDep::One(p))
                    } else {
                        (Some(0), PosDep::None)
                    }
                },
                |target| {
                    if p == target {
                        (Some(0), PosDep::None)
                    } else {
                        (None, PosDep::None)
                    }
                },
            ),
            Some(Level::Succ(inner)) => {
                let (d_opt, dep) = self.covers_max_offset_dep(inner, unbounded, pos_id, memo)?;
                (d_opt.map(|d| d.saturating_add(1)), dep)
            }
            Some(Level::Max(left, right)) => {
                let first = self.covers_max_offset_dep(left, unbounded, pos_id, memo)?;
                let second = self.covers_max_offset_dep(right, unbounded, pos_id, memo)?;
                pick_better_cover(first, second, &memo.positive_depth)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return Some((unbounded.is_none().then_some(0), PosDep::None));
                };
                let is_target = unbounded == Some(param);
                if !is_target && memo.positive.binary_search(&param).is_err() {
                    (unbounded.is_none().then_some(0), PosDep::None)
                } else {
                    let (body_off, body_dep) =
                        self.covers_max_offset_dep(body, unbounded, pos_id, memo)?;
                    let first = match body_off {
                        Some(d) if is_target => (Some(d), body_dep),
                        Some(d) => (Some(d), body_dep.union(&PosDep::One(param))),
                        None => (None, PosDep::None),
                    };
                    let second = unbounded.map_or_else(
                        || {
                            if memo.positive.binary_search(&param).is_ok() {
                                (Some(1), PosDep::One(param))
                            } else {
                                (Some(0), PosDep::None)
                            }
                        },
                        |target| {
                            if param == target {
                                (Some(0), PosDep::None)
                            } else {
                                (None, PosDep::None)
                            }
                        },
                    );
                    pick_better_cover(first, second, &memo.positive_depth)
                }
            }
            Some(Level::Zero) | None => (unbounded.is_none().then_some(0), PosDep::None),
        };
        if !self.exhausted {
            memo.covers_max.insert(key, out.clone());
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
