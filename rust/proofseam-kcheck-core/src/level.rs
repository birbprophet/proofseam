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
                .covers_max_offset_dep(f_rhs, Some(NameId(3)), 0, &mut f_memo)
                .is_none()
        );
        assert!(fuel_arena.exhausted());
        fuel_arena.refuel(100);
        assert_eq!(
            fuel_arena
                .covers_max_offset_dep(f_rhs, Some(NameId(3)), 0, &mut f_memo)
                .and_then(|(off, _)| off),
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

    fn assert_fast_matches_offset(
        arena: &mut LevelArena,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
    ) -> Result<(), &'static str> {
        arena.refuel(1 << 18);
        let expected = ref_leq_offset(arena, lhs, offset, rhs, &mut Vec::new());
        assert!(!arena.exhausted(), "ref exhausted");
        arena.refuel(1 << 18);
        let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("memo")?;
        let memo_actual = arena.leq_offset(lhs, offset, 0, &mut memo);
        assert!(!arena.exhausted(), "memo exhausted");
        assert_eq!(memo_actual, expected, "memo {lhs:?} +{offset} <= {rhs:?}");
        arena.refuel(1 << 18);
        let mut positive = [NameId(0); super::FAST_POSITIVE_CAP];
        let mut pos_len = 0_usize;
        if arena
            .get_meta(lhs)
            .is_some_and(|m| m.height <= super::FAST_IMAX_HEIGHT)
            && arena
                .get_meta(rhs)
                .is_some_and(|m| m.height <= super::FAST_IMAX_HEIGHT)
        {
            let fast_actual = arena.leq_offset_fast(lhs, offset, rhs, &mut positive, &mut pos_len);
            assert!(!arena.exhausted(), "fast exhausted");
            assert_eq!(fast_actual, expected, "fast {lhs:?} +{offset} <= {rhs:?}");
            assert_eq!(pos_len, 0, "positive stack leaked");
        }
        if offset == 0 {
            arena.refuel(1 << 18);
            let leq_actual = arena.leq_normalized(lhs, rhs);
            assert!(!arena.exhausted(), "leq_normalized exhausted");
            assert_eq!(leq_actual, expected, "leq {lhs:?} <= {rhs:?}");
        }
        Ok(())
    }

    #[test]
    fn fast_leq_matches_memoized_and_reference_across_offsets_and_fuel() -> Result<(), &'static str>
    {
        let mut arena = LevelArena::new();
        let zero = arena.zero();
        let mut params = Vec::new();
        for idx in 0..12_u32 {
            params.push(arena.param(NameId(idx)).ok_or("param")?);
        }
        let u = *params.first().ok_or("u")?;
        let v = *params.get(1).ok_or("v")?;
        let w = *params.get(2).ok_or("w")?;
        let one = arena.succ(zero).ok_or("one")?;
        let su = arena.succ(u).ok_or("su")?;
        let bad_z = arena.imax(u, zero).ok_or("bad_z")?;
        let bad_1 = arena.imax(u, one).ok_or("bad_1")?;
        let uv = arena.max(u, v).ok_or("uv")?;
        let bad_m = arena.imax(u, uv).ok_or("bad_m")?;
        let mut deep_pos = u;
        let mut all_guard_max = u;
        for &p in params.iter().skip(1) {
            deep_pos = arena.imax(deep_pos, p).ok_or("deep_pos")?;
            all_guard_max = arena.max(all_guard_max, p).ok_or("all_guard_max")?;
        }
        let mut missing_guard_max = u;
        for &p in params.iter().skip(2) {
            missing_guard_max = arena.max(missing_guard_max, p).ok_or("missing_guard_max")?;
        }
        let mut nodes = alloc::vec![
            zero,
            u,
            v,
            w,
            one,
            su,
            bad_z,
            bad_1,
            bad_m,
            deep_pos,
            all_guard_max,
            missing_guard_max,
        ];
        let mut draw = Draw(0xfa57_1e90);
        for _ in 0..48 {
            let term = draw.term(3);
            nodes.push(term.build(&mut arena).ok_or("term")?);
        }
        for &lhs in &nodes {
            for &rhs in &nodes {
                for offset in [0_u32, 1, 2, 3, u32::MAX] {
                    assert_fast_matches_offset(&mut arena, lhs, offset, rhs)?;
                }
            }
        }
        arena.refuel(1 << 18);
        assert!(arena.leq_normalized(deep_pos, all_guard_max) && !arena.exhausted());
        arena.refuel(1 << 18);
        assert!(!arena.leq_normalized(deep_pos, missing_guard_max) && !arena.exhausted());
        for fuel in 0..=16_u64 {
            arena.refuel(fuel);
            let got = arena.leq_normalized(deep_pos, all_guard_max);
            if arena.exhausted() {
                assert!(!got, "accepted while exhausted at fuel={fuel}");
            }
        }
        let mut dag = u;
        for _ in 0..80_u32 {
            let lifted = arena.succ(dag).ok_or("dag_succ")?;
            let guarded = arena.imax(lifted, v).ok_or("dag_imax")?;
            dag = arena.max(dag, guarded).ok_or("dag_max")?;
        }
        let dag_succ = arena.succ(dag).ok_or("dag_top_succ")?;
        arena.refuel(1 << 20);
        assert!(arena.leq_normalized(dag, dag_succ) && !arena.exhausted());
        arena.refuel(1 << 20);
        assert!(!arena.leq_normalized(dag_succ, dag) && !arena.exhausted());
        Ok(())
    }

    #[test]
    fn max_only_fast_matches_reference_across_deep_chains_and_overflow() -> Result<(), &'static str>
    {
        let mut arena = LevelArena::new();
        let zero = arena.zero();
        let mut params = Vec::new();
        for idx in 0..70_u32 {
            params.push(arena.param(NameId(idx)).ok_or("p")?);
        }
        let mut chain63 = *params.first().ok_or("p0")?;
        for (idx, &p) in params.iter().enumerate().skip(1).take(62) {
            let lifted = if idx % 5 == 0 {
                arena.succ(p).ok_or("lp")?
            } else {
                p
            };
            chain63 = arena.max(lifted, chain63).ok_or("chain63")?;
        }
        let mut reordered = *params.get(62).ok_or("p62")?;
        for idx in (0..62_usize).rev() {
            let p = *params.get(idx).ok_or("pr")?;
            let lifted = if idx > 0 && idx % 5 == 0 {
                arena.succ(p).ok_or("lr")?
            } else {
                p
            };
            reordered = arena.max(reordered, lifted).ok_or("reordered")?;
        }
        let p5 = *params.get(5).ok_or("p5")?;
        let p69 = *params.get(69).ok_or("p69")?;
        let chain63_plus_extra = arena.max(chain63, p69).ok_or("extra")?;
        let sp5 = arena.succ(p5).ok_or("sp5")?;
        let p5_plus_2 = arena.succ(sp5).ok_or("p5_plus_2")?;
        let sp6 = arena.succ(*params.get(6).ok_or("p6")?).ok_or("sp6")?;
        for (lhs, off, rhs, expected) in [
            (chain63, 0_u32, reordered, true),
            (reordered, 0, chain63, true),
            (chain63, 0, chain63_plus_extra, true),
            (chain63_plus_extra, 0, chain63, false),
            (sp5, 0, chain63, true),
            (p5_plus_2, 0, chain63, false),
            (sp6, 0, chain63, false),
            (p5, 1, chain63, true),
            (p5, 2, chain63, false),
            (zero, 1, chain63, true),
            (zero, 2, chain63, false),
            (sp5, u32::MAX, chain63, false),
        ] {
            arena.refuel(1 << 18);
            assert_eq!(arena.leq_max_only(lhs, off, rhs), expected);
            assert!(!arena.exhausted());
            arena.refuel(1 << 18);
            let mut memo = arena.build_leq_memo(lhs, rhs, off).ok_or("memo")?;
            assert_eq!(arena.leq_offset(lhs, off, 0, &mut memo), expected);
            assert!(!arena.exhausted());
        }
        let mut chain69 = *params.first().ok_or("c0")?;
        for &p in params.iter().skip(1) {
            chain69 = arena.max(chain69, p).ok_or("chain69")?;
        }
        arena.refuel(1 << 18);
        assert!(arena.leq_max_only(chain69, 0, chain69));
        assert!(!arena.exhausted());
        let mut chain69_rev = *params.get(69).ok_or("r69")?;
        for idx in (0..69_usize).rev() {
            let p = *params.get(idx).ok_or("rp")?;
            chain69_rev = arena.max(chain69_rev, p).ok_or("chain69_rev")?;
        }
        arena.refuel(1 << 18);
        assert!(arena.leq_max_only(chain69, 0, chain69_rev));
        assert!(!arena.exhausted());
        let chain69_missing = arena.max(*params.first().ok_or("m0")?, p69).ok_or("m")?;
        arena.refuel(1 << 18);
        assert!(!arena.leq_max_only(chain69, 0, chain69_missing));
        assert!(!arena.exhausted());
        let bad_imax = arena.imax(p5, zero).ok_or("bad_imax")?;
        let with_imax = arena.max(chain63, bad_imax).ok_or("with_imax")?;
        arena.refuel(1 << 18);
        assert!(!arena.leq_normalized(with_imax, chain63));
        assert!(!arena.exhausted());
        arena.refuel(1 << 18);
        assert!(arena.leq_normalized(chain63, with_imax));
        assert!(!arena.exhausted());
        for fuel in 0..=12_u64 {
            arena.refuel(fuel);
            let got = arena.leq_normalized(chain63, reordered);
            assert!(!got && arena.exhausted(), "fuel={fuel}");
        }
        Ok(())
    }

    #[test]
    fn fast_paths_never_double_charge_fuel_against_base_counterexamples() -> Result<(), &'static str>
    {
        let mut arena = LevelArena::new();
        let mut layer = Vec::new();
        for idx in 0..64_u32 {
            layer.push(arena.param(NameId(idx.saturating_add(1))).ok_or("p")?);
        }
        let last_param = *layer.last().ok_or("last")?;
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
        arena.refuel(1 << 20);
        let balanced64 = arena
            .normalize(*layer.first().ok_or("balanced64")?)
            .ok_or("norm_balanced64")?;
        arena.refuel(300);
        let accepted_balanced = arena.leq(last_param, balanced64);
        assert!(accepted_balanced && !arena.exhausted());
        assert!(300_u64.saturating_sub(arena.fuel) <= 258);

        let u = arena.param(NameId(100)).ok_or("u")?;
        let mut dag = u;
        for step in 0..8_u32 {
            let x = arena
                .param(NameId(200_u32.saturating_add(step)))
                .ok_or("x")?;
            let y = arena
                .param(NameId(300_u32.saturating_add(step)))
                .ok_or("y")?;
            let left = arena.max(dag, x).ok_or("l")?;
            let right = arena.max(dag, y).ok_or("r")?;
            dag = arena.max(left, right).ok_or("d")?;
        }
        arena.refuel(1 << 20);
        let dag = arena.normalize(dag).ok_or("norm_dag")?;
        arena.refuel(300);
        let accepted_dag = arena.leq(u, dag);
        assert!(accepted_dag && !arena.exhausted());
        assert!(300_u64.saturating_sub(arena.fuel) <= 94);

        let mut offset_dag = u;
        for _ in 0..80_u32 {
            let lifted = arena.succ(offset_dag).ok_or("lifted")?;
            offset_dag = arena.max(offset_dag, lifted).ok_or("odag")?;
        }
        arena.refuel(1 << 20);
        let offset_dag = arena.normalize(offset_dag).ok_or("norm_odag")?;
        let raw_top = arena.succ(offset_dag).ok_or("top")?;
        let top = arena.normalize(raw_top).ok_or("norm_top")?;
        arena.refuel(1_000);
        assert!(arena.leq(offset_dag, top) && !arena.exhausted());
        assert!(1_000_u64.saturating_sub(arena.fuel) <= 400);
        arena.refuel(10);
        assert!(!arena.leq(offset_dag, top) && arena.exhausted());

        let mut spill_dag = u;
        for step in 0..72_u32 {
            let fresh = arena
                .param(NameId(500_u32.saturating_add(step)))
                .ok_or("f")?;
            let lifted = arena.succ(spill_dag).ok_or("sl")?;
            let joined = arena.max(lifted, fresh).ok_or("sj")?;
            spill_dag = arena.max(spill_dag, joined).ok_or("sd")?;
        }
        arena.refuel(1 << 20);
        let spill_dag = arena.normalize(spill_dag).ok_or("norm_sdag")?;
        arena.refuel(1_000);
        assert!(arena.leq_normalized(u, spill_dag) && !arena.exhausted());
        assert!(1_000_u64.saturating_sub(arena.fuel) <= 400);
        arena.refuel(5);
        assert!(!arena.leq_normalized(u, spill_dag) && arena.exhausted());
        Ok(())
    }

    #[test]
    fn name_table_hash_covers_every_byte_and_preserves_anonymous_across_growth() {
        for len in 0..=96_usize {
            let base = alloc::vec![b'a'; len];
            let base_str = core::str::from_utf8(&base).unwrap_or("");
            let base_hash = super::hash_name(base_str);
            for pos in 0..len {
                let mut mutated = base.clone();
                if let Some(byte) = mutated.get_mut(pos) {
                    *byte = b'b';
                }
                let mutated_str = core::str::from_utf8(&mutated).unwrap_or("");
                assert_ne!(
                    super::hash_name(mutated_str),
                    base_hash,
                    "len={len} pos={pos} ignored"
                );
            }
        }
        let mut table = super::NameTable::with_max_bytes(1 << 20);
        let mut model = alloc::collections::BTreeMap::new();
        let mut ordered = Vec::new();
        assert_eq!(table.intern(""), Some(NameId(0)));
        assert_eq!(table.lookup(""), Some(NameId(0)));
        assert_eq!(table.get(NameId(0)), Some(""));
        model.insert(alloc::string::String::new(), NameId(0));
        ordered.push(alloc::string::String::new());
        for i in 1..2_500_usize {
            let seg = alloc::format!("Mathlib.Algebra.Group.Defs.name_{i}_tail");
            let id = table.intern(&seg);
            let expected = NameId(u32::try_from(i).unwrap_or(u32::MAX));
            assert_eq!(id, Some(expected));
            assert_eq!(table.intern(&seg), Some(expected));
            assert_eq!(table.lookup(&seg), Some(expected));
            model.insert(seg.clone(), expected);
            ordered.push(seg);
        }
        assert_eq!(table.len(), ordered.len());
        for (i, name) in ordered.iter().enumerate() {
            let id = NameId(u32::try_from(i).unwrap_or(u32::MAX));
            assert_eq!(table.get(id), Some(name.as_str()));
            assert_eq!(table.lookup(name), model.get(name).copied());
            assert_eq!(table.intern(name), Some(id));
        }
        assert_eq!(table.lookup("Mathlib.Missing.Identifier"), None);
        assert_eq!(table.get(NameId(0)), Some(""));
    }

    #[test]
    fn imax_distribution_memoizes_shared_dags_and_short_circuits_monotone()
    -> Result<(), &'static str> {
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: 2_000_000,
            max_depth: 512,
            max_nodes: 1 << 16,
        });
        let probe = arena.param(NameId(0)).ok_or("probe")?;
        let base = arena.param(NameId(1)).ok_or("base")?;
        let mut dag = base;
        for step in 0..32_u32 {
            let left_p = arena
                .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("left_p")?;
            let right_p = arena
                .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("right_p")?;
            let left = arena.max(dag, left_p).ok_or("left")?;
            let right = arena.max(dag, right_p).ok_or("right")?;
            dag = arena.max(left, right).ok_or("dag")?;
        }
        let dag_norm = arena.normalize(dag).ok_or("dag_norm")?;
        arena.refuel(50_000);
        assert_eq!(arena.mk_imax(base, dag_norm), Some(dag_norm));
        assert!(!arena.exhausted());

        arena.refuel(1_000_000);
        let dist = arena.mk_imax(probe, dag_norm).ok_or("dist")?;
        assert!(!arena.exhausted());
        let succ_probe = arena.succ(probe).ok_or("succ_probe")?;
        assert!(!arena.leq(succ_probe, dist) && !arena.exhausted());
        assert!(arena.leq(dist, dag_norm) || !arena.leq(probe, dist));

        let mut mix = base;
        for step in 0..24_u32 {
            let left_p = arena
                .param(NameId(200_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("mp")?;
            let right_p = arena
                .param(NameId(201_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("mq")?;
            let guarded = arena.imax(mix, left_p).ok_or("guarded")?;
            let left = arena.max(guarded, right_p).ok_or("ml")?;
            let right = arena.max(guarded, left_p).ok_or("mr")?;
            mix = arena.max(left, right).ok_or("mix")?;
        }
        arena.refuel(1_000_000);
        let mix_norm = arena.normalize(mix).ok_or("mix_norm")?;
        let mix_dist = arena.mk_imax(probe, mix_norm).ok_or("mix_dist")?;
        assert!(!arena.exhausted());
        let zero = arena.zero();
        assert!(arena.leq(zero, mix_dist) && !arena.exhausted());

        for fuel in 0..=8_u64 {
            arena.refuel(fuel);
            let got = arena.mk_imax(probe, dag_norm);
            if arena.exhausted() {
                assert_eq!(got, None, "accepted while exhausted at fuel={fuel}");
            }
        }
        arena.refuel(1_000_000);
        let recovered = arena.mk_imax(probe, dag_norm).ok_or("recovered")?;
        assert_eq!(recovered, dist);
        assert!(!arena.exhausted());

        let mut tiny = LevelArena::new();
        let first = tiny.param(NameId(0)).ok_or("first")?;
        let second = tiny.param(NameId(1)).ok_or("second")?;
        let third = tiny.param(NameId(2)).ok_or("third")?;
        let succ_first = tiny.succ(first).ok_or("succ_first")?;
        let joined = tiny.max(second, third).ok_or("joined")?;
        let im_norm = tiny.mk_imax(first, joined).ok_or("im_norm")?;
        let raw_lhs = tiny.imax(first, joined).ok_or("raw_lhs")?;
        assert!(tiny.is_equiv(raw_lhs, im_norm));
        let lifted_im = tiny.mk_imax(succ_first, joined).ok_or("lifted_im")?;
        let left_im = tiny.mk_imax(succ_first, second).ok_or("left_im")?;
        let right_im = tiny.mk_imax(succ_first, third).ok_or("right_im")?;
        let rhs_split = tiny.mk_max(left_im, right_im).ok_or("rhs_split")?;
        assert!(tiny.is_equiv(lifted_im, rhs_split));
        let first_second = tiny.mk_max(first, second).ok_or("first_second")?;
        assert_eq!(tiny.mk_imax(first, first_second), Some(first_second));
        Ok(())
    }

    #[test]
    fn nested_imax_pos_ids_stay_bounded_across_leaf_and_imax_dags() -> Result<(), &'static str> {
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: 2_000_000,
            max_depth: 512,
            max_nodes: 1 << 16,
        });
        let zero = arena.zero();
        let one = arena.succ(zero).ok_or("one")?;
        let base = arena.param(NameId(1)).ok_or("base")?;
        let guard = arena.param(NameId(2)).ok_or("guard")?;

        let mut d_leaf = one;
        let mut rhs_leaf = arena.imax(base, guard).ok_or("ug")?;
        for step in 0..22_u32 {
            let left_p = arena
                .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("lp")?;
            let right_p = arena
                .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("lq")?;
            let left = arena.imax(d_leaf, left_p).ok_or("ll")?;
            let right = arena.imax(d_leaf, right_p).ok_or("lr")?;
            d_leaf = arena.max(left, right).ok_or("d_leaf")?;
            rhs_leaf = arena.max(rhs_leaf, left_p).ok_or("rlp")?;
            rhs_leaf = arena.max(rhs_leaf, right_p).ok_or("rlq")?;
        }
        arena.refuel(1_000_000);
        let mut leaf_memo = arena
            .build_leq_memo(d_leaf, rhs_leaf, 0)
            .ok_or("leaf_memo")?;
        assert!(arena.leq_offset(d_leaf, 0, 0, &mut leaf_memo));
        assert!(!arena.exhausted());
        assert_eq!(leaf_memo.pos_ids.len(), 1);
        assert!(leaf_memo.leaf_boosts.len() >= 44);
        assert_eq!(leaf_memo.guarded_leaf_params.len(), 1);
        assert!(leaf_memo.guarded_leaf_params.contains(&NameId(1)));

        let mut d_imax = base;
        let mut rhs_imax = zero;
        for step in 0..22_u32 {
            let left_p = arena
                .param(NameId(100_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("ip")?;
            let right_p = arena
                .param(NameId(101_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("iq")?;
            let left = arena.imax(d_imax, left_p).ok_or("il")?;
            let right = arena.imax(d_imax, right_p).ok_or("ir")?;
            d_imax = arena.max(left, right).ok_or("d_imax")?;
            let rhs_left = arena.imax(base, left_p).ok_or("irp")?;
            let rhs_right = arena.imax(base, right_p).ok_or("irq")?;
            rhs_imax = arena.max(rhs_imax, rhs_left).ok_or("rip")?;
            rhs_imax = arena.max(rhs_imax, rhs_right).ok_or("riq")?;
        }
        arena.refuel(1_000_000);
        let mut imax_memo = arena
            .build_leq_memo(d_imax, rhs_imax, 0)
            .ok_or("imax_memo")?;
        assert!(arena.leq_offset(d_imax, 0, 0, &mut imax_memo));
        assert!(!arena.exhausted());
        assert!(imax_memo.pos_ids.len() <= 45);

        let extra = arena.param(NameId(999)).ok_or("extra")?;
        let d_bad = arena.max(d_imax, extra).ok_or("d_bad")?;
        arena.refuel(1_000_000);
        assert!(!arena.leq(d_bad, rhs_imax) && !arena.exhausted());

        for fuel in 0..=20_u64 {
            arena.refuel(fuel);
            let got = arena.leq(d_imax, rhs_imax);
            if arena.exhausted() {
                assert!(!got, "accepted while exhausted at fuel={fuel}");
            }
        }
        Ok(())
    }

    #[test]
    fn guarded_leaf_boost_and_pos_id_cap_match_reference() -> Result<(), &'static str> {
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: 2_000_000,
            max_depth: 512,
            max_nodes: 1 << 16,
        });
        let zero = arena.zero();
        let one = arena.succ(zero).ok_or("one")?;
        let two = arena.succ(one).ok_or("two")?;
        let three = arena.succ(two).ok_or("three")?;
        let base = arena.param(NameId(1)).ok_or("base")?;
        let leaf_p = arena.param(NameId(500)).ok_or("gp")?;
        let guard_q = arena.param(NameId(501)).ok_or("gq")?;
        let inner_im = arena.imax(leaf_p, guard_q).ok_or("inner_im")?;
        let lifted_once = arena.succ(inner_im).ok_or("lifted_once")?;
        let lifted_twice = arena.succ(lifted_once).ok_or("lifted_twice")?;
        let rhs_guarded = arena.max(leaf_p, lifted_twice).ok_or("rhs_guarded")?;
        let three_guarded = arena.imax(three, guard_q).ok_or("three_guarded")?;
        let lhs_guarded = arena.imax(three_guarded, leaf_p).ok_or("lhs_guarded")?;
        let lhs_missing_q = arena.imax(three, leaf_p).ok_or("lhs_missing_q")?;
        let lhs_missing_p = arena.imax(three, guard_q).ok_or("lhs_missing_p")?;
        let one_guarded = arena.imax(one, leaf_p).ok_or("one_guarded")?;
        let lhs_boost_leak = arena.max(one_guarded, one).ok_or("leak")?;
        let rhs_boost_leak = arena.max(leaf_p, guard_q).ok_or("rhs_leak")?;
        let pair_base = arena.max(base, leaf_p).ok_or("pair_base")?;
        let rhs_direct_sub = arena.max(lhs_guarded, pair_base).ok_or("rds")?;
        let lhs_direct_sub = arena.max(lhs_guarded, base).ok_or("lds")?;
        for (lhs, rhs) in [
            (lhs_guarded, rhs_guarded),
            (lhs_missing_q, rhs_guarded),
            (lhs_missing_p, rhs_guarded),
            (lhs_boost_leak, rhs_boost_leak),
            (lhs_direct_sub, rhs_direct_sub),
            (rhs_guarded, lhs_guarded),
        ] {
            for offset in [0_u32, 1, 2, u32::MAX] {
                arena.refuel(1_000_000);
                let expected = ref_leq_offset(&mut arena, lhs, offset, rhs, &mut Vec::new());
                assert!(!arena.exhausted());
                arena.refuel(1_000_000);
                let mut memo = arena.build_leq_memo(lhs, rhs, offset).ok_or("memo")?;
                let actual = arena.leq_offset(lhs, offset, 0, &mut memo);
                assert!(!arena.exhausted());
                assert_eq!(actual, expected, "{lhs:?} +{offset} <= {rhs:?}");
            }
        }
        arena.refuel(1_000_000);
        let guarded_memo = arena
            .build_leq_memo(lhs_guarded, rhs_guarded, 0)
            .ok_or("gmemo")?;
        assert!(guarded_memo.guarded_leaf_params.contains(&NameId(500)));
        assert!(!guarded_memo.leaf_boosts.contains_key(&NameId(500)));

        let mut cap_memo = arena
            .build_leq_memo(lhs_guarded, rhs_guarded, 0)
            .ok_or("cap_memo")?;
        for idx in 1..super::MAX_POS_IDS {
            let key = alloc::vec![NameId(
                10_000_u32.saturating_add(u32::try_from(idx).unwrap_or(0))
            )];
            cap_memo
                .pos_ids
                .insert(key, u32::try_from(idx).unwrap_or(0));
        }
        assert_eq!(cap_memo.pos_ids.len(), super::MAX_POS_IDS);
        assert!(cap_memo.push_positive(NameId(501), 0, 0).is_none());
        assert_eq!(cap_memo.positive, Vec::new());
        assert!(cap_memo.positive_depth.is_empty());

        let mut deep_d = two;
        let mut leaves = zero;
        for step in 0..20_u32 {
            let left_p = arena
                .param(NameId(700_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("glp")?;
            let right_p = arena
                .param(NameId(701_u32.saturating_add(step.saturating_mul(2))))
                .ok_or("glq")?;
            let left = arena.imax(deep_d, left_p).ok_or("gll")?;
            let right = arena.imax(deep_d, right_p).ok_or("glr")?;
            deep_d = arena.max(left, right).ok_or("deep_d")?;
            let succ_left = arena.succ(left_p).ok_or("sl")?;
            let succ_right = arena.succ(right_p).ok_or("sr")?;
            leaves = arena.max(leaves, succ_left).ok_or("l1")?;
            leaves = arena.max(leaves, succ_right).ok_or("l2")?;
        }
        let guarded_lhs = arena.imax(deep_d, guard_q).ok_or("guarded_lhs")?;
        let guarded_rhs = arena.imax(leaves, guard_q).ok_or("guarded_rhs")?;
        arena.refuel(1_000_000);
        let mut deep_memo = arena
            .build_leq_memo(guarded_lhs, guarded_rhs, 0)
            .ok_or("deep_memo")?;
        assert!(arena.leq_offset(guarded_lhs, 0, 0, &mut deep_memo));
        assert!(!arena.exhausted());
        assert!(deep_memo.pos_ids.len() <= 512);
        Ok(())
    }
}
