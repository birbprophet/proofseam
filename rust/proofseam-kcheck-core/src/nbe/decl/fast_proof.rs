use alloc::vec;
use alloc::vec::Vec;

use super::super::constant::{FIT_SIZE, TEL_BODY_BVAR, TEL_BODY_ZERO_PARAMS, TelParam, TelSpan};
use super::super::fail::Res;
use super::super::recall::Key;
use super::super::state::{Caches, Core, Side};
use super::super::table::{hash1, index, pair};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, Scope, Shape, Val};
use crate::level::{LevelId, NameId};

pub(super) const FAST_PROOF_BIT: u32 = 11;

const FAR_BIT: u32 = 1 << 31;
const KEY_WORDS: usize = 8;
const MEMO_START: usize = 1 << 6;
const MEMO_LIMIT: usize = 1 << 16;
const GOAL_START: usize = 1 << 5;
const GOAL_LIMIT: usize = 1 << 15;
const MAX_LET_PEEL: usize = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Bind {
    Real(Val),
    Erased(Val),
    Unused,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Out {
    Real(Val),
    Erased(Val),
    None,
}

impl Out {
    const fn real(self) -> Option<Val> {
        match self {
            Self::Real(val) => Some(val),
            Self::Erased(_) | Self::None => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Typed {
    ty: Val,
    out: Out,
}

#[derive(Clone, Copy, Debug)]
struct Stop;

type FastRes<T> = core::result::Result<T, Stop>;

const FALLBACK: Stop = Stop;

fn from_res<T>(res: Res<T>) -> FastRes<T> {
    res.map_err(|_| FALLBACK)
}

#[derive(Clone, Copy, Debug)]
struct FastKey {
    header: u64,
    words: [u64; KEY_WORDS],
    used: usize,
    hash: u32,
}

impl FastKey {
    const EMPTY: Self = Self {
        header: 0,
        words: [0; KEY_WORDS],
        used: 0,
        hash: 0,
    };
}

#[derive(Clone, Copy, Debug)]
struct MemoEntry {
    hash: u32,
    header: u64,
    used: u8,
    ty: Val,
    value: Val,
    words: [u64; KEY_WORDS],
}

impl MemoEntry {
    const EMPTY: Self = Self {
        hash: 0,
        header: 0,
        used: u8::MAX,
        ty: Val::NONE,
        value: Val::NONE,
        words: [0; KEY_WORDS],
    };
}

struct FastMemo {
    entries: Vec<MemoEntry>,
    stored: usize,
}

impl FastMemo {
    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            stored: 0,
        }
    }

    fn get_full(&self, key: &FastKey) -> (Val, Val) {
        if self.entries.is_empty() {
            return (Val::NONE, Val::NONE);
        }
        let mask = self.entries.len().wrapping_sub(1);
        let mut slot = index(key.hash) & mask;
        for _ in 0..4 {
            let Some(entry) = self.entries.get(slot) else {
                return (Val::NONE, Val::NONE);
            };
            if entry.used == u8::MAX {
                return (Val::NONE, Val::NONE);
            }
            if entry.hash == key.hash
                && entry.header == key.header
                && index(u32::from(entry.used)) == key.used
                && entry.words.get(..key.used) == key.words.get(..key.used)
            {
                return (entry.ty, entry.value);
            }
            slot = slot.wrapping_add(1) & mask;
        }
        (Val::NONE, Val::NONE)
    }

    fn set(&mut self, key: &FastKey, ty: Val, value: Val) {
        let Ok(used) = u8::try_from(key.used) else {
            return;
        };
        if key.used > KEY_WORDS || ty == Val::NONE {
            return;
        }
        if self.entries.is_empty()
            || (self.stored.wrapping_mul(2) >= self.entries.len()
                && self.entries.len() < MEMO_LIMIT)
        {
            self.grow();
        }
        if self.entries.is_empty() {
            return;
        }
        let mask = self.entries.len().wrapping_sub(1);
        let mut slot = index(key.hash) & mask;
        for _ in 0..4 {
            let Some(entry) = self.entries.get_mut(slot) else {
                return;
            };
            let empty = entry.used == u8::MAX;
            let same = !empty
                && entry.hash == key.hash
                && entry.header == key.header
                && entry.used == used
                && entry.words.get(..key.used) == key.words.get(..key.used);
            if empty || same {
                let kept_val = if value != Val::NONE || empty {
                    value
                } else {
                    entry.value
                };
                *entry = MemoEntry {
                    hash: key.hash,
                    header: key.header,
                    used,
                    ty,
                    value: kept_val,
                    words: key.words,
                };
                if empty {
                    self.stored = self.stored.saturating_add(1);
                }
                return;
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let next = if self.entries.is_empty() {
            MEMO_START
        } else {
            self.entries.len().wrapping_mul(2).min(MEMO_LIMIT)
        };
        if next == self.entries.len() {
            return;
        }
        let old = core::mem::replace(&mut self.entries, vec![MemoEntry::EMPTY; next]);
        let mask = next.wrapping_sub(1);
        self.stored = 0;
        for entry in old {
            if entry.used == u8::MAX {
                continue;
            }
            let mut slot = index(entry.hash) & mask;
            for _ in 0..4 {
                let Some(dst) = self.entries.get_mut(slot) else {
                    break;
                };
                if dst.used == u8::MAX {
                    *dst = entry;
                    self.stored = self.stored.saturating_add(1);
                    break;
                }
                slot = slot.wrapping_add(1) & mask;
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct GoalEntry {
    hash: u32,
    header: u64,
    expected: Val,
    used: u8,
    words: [u64; KEY_WORDS],
}

impl GoalEntry {
    const EMPTY: Self = Self {
        hash: 0,
        header: 0,
        expected: Val::NONE,
        used: u8::MAX,
        words: [0; KEY_WORDS],
    };
}

struct FastGoalMemo {
    entries: Vec<GoalEntry>,
    stored: usize,
}

impl FastGoalMemo {
    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            stored: 0,
        }
    }

    fn contains(&self, key: &FastKey, expected: Val) -> bool {
        if self.entries.is_empty() {
            return false;
        }
        let hash = hash1(pair(key.hash, expected.0));
        let mask = self.entries.len().wrapping_sub(1);
        let mut slot = index(hash) & mask;
        for _ in 0..4 {
            let Some(entry) = self.entries.get(slot) else {
                return false;
            };
            if entry.used == u8::MAX {
                return false;
            }
            if entry.hash == hash
                && entry.header == key.header
                && entry.expected == expected
                && index(u32::from(entry.used)) == key.used
                && entry.words.get(..key.used) == key.words.get(..key.used)
            {
                return true;
            }
            slot = slot.wrapping_add(1) & mask;
        }
        false
    }

    fn insert(&mut self, key: &FastKey, expected: Val) {
        let Ok(used) = u8::try_from(key.used) else {
            return;
        };
        if key.used > KEY_WORDS || expected == Val::NONE {
            return;
        }
        if self.entries.is_empty()
            || (self.stored.wrapping_mul(2) >= self.entries.len()
                && self.entries.len() < GOAL_LIMIT)
        {
            self.grow();
        }
        if self.entries.is_empty() {
            return;
        }
        let hash = hash1(pair(key.hash, expected.0));
        let mask = self.entries.len().wrapping_sub(1);
        let mut slot = index(hash) & mask;
        for _ in 0..4 {
            let Some(entry) = self.entries.get_mut(slot) else {
                return;
            };
            let empty = entry.used == u8::MAX;
            let same = !empty
                && entry.hash == hash
                && entry.header == key.header
                && entry.expected == expected
                && entry.used == used
                && entry.words.get(..key.used) == key.words.get(..key.used);
            if empty || same {
                *entry = GoalEntry {
                    hash,
                    header: key.header,
                    expected,
                    used,
                    words: key.words,
                };
                if empty {
                    self.stored = self.stored.saturating_add(1);
                }
                return;
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let next = if self.entries.is_empty() {
            GOAL_START
        } else {
            self.entries.len().wrapping_mul(2).min(GOAL_LIMIT)
        };
        if next == self.entries.len() {
            return;
        }
        let old = core::mem::replace(&mut self.entries, vec![GoalEntry::EMPTY; next]);
        let mask = next.wrapping_sub(1);
        self.stored = 0;
        for entry in old {
            if entry.used == u8::MAX {
                continue;
            }
            let mut slot = index(entry.hash) & mask;
            for _ in 0..4 {
                let Some(dst) = self.entries.get_mut(slot) else {
                    break;
                };
                if dst.used == u8::MAX {
                    *dst = entry;
                    self.stored = self.stored.saturating_add(1);
                    break;
                }
                slot = slot.wrapping_add(1) & mask;
            }
        }
    }
}

#[derive(Clone, Copy)]
struct EnvSave {
    vars_len: usize,
    binds_len: usize,
    missing_mask: u32,
    missing_count: usize,
    scope: Scope,
}

struct Env {
    scope: Scope,
    binds: Vec<Bind>,
    missing_mask: u32,
    missing_count: usize,
}

impl Env {
    const fn new() -> Self {
        Self {
            scope: Scope::empty(),
            binds: Vec::new(),
            missing_mask: 0,
            missing_count: 0,
        }
    }

    const fn save(&self, core: &Core<'_>) -> EnvSave {
        EnvSave {
            vars_len: core.heap.vars_len(),
            binds_len: self.binds.len(),
            missing_mask: self.missing_mask,
            missing_count: self.missing_count,
            scope: self.scope,
        }
    }

    fn restore(&mut self, core: &mut Core<'_>, saved: EnvSave) {
        core.heap.truncate_vars(saved.vars_len);
        self.binds.truncate(saved.binds_len);
        self.missing_mask = saved.missing_mask;
        self.missing_count = saved.missing_count;
        self.scope = saved.scope;
    }

    fn push(&mut self, core: &mut Core<'_>, bind: Bind) -> FastRes<()> {
        let heap_val = match bind {
            Bind::Real(val) => val,
            Bind::Erased(_) | Bind::Unused => Val::NONE,
        };
        let next = from_res(core.heap.bind(&self.scope, heap_val))?;
        self.scope = next;
        let bit = u32::from(!matches!(bind, Bind::Real(_)));
        self.missing_mask = (self.missing_mask.wrapping_shl(1) | bit) & !FAR_BIT;
        if bit != 0 {
            self.missing_count = self.missing_count.saturating_add(1);
        }
        self.binds.push(bind);
        Ok(())
    }

    #[inline]
    fn get(&self, idx: u32) -> Option<Bind> {
        let at = self.binds.len().checked_sub(1)?.checked_sub(index(idx))?;
        self.binds.get(at).copied()
    }

    #[inline]
    fn check_no_missing(&self, core: &Core<'_>, term: TermId, info: &Term) -> FastRes<()> {
        if self.missing_count == 0 || info.closed() {
            return Ok(());
        }
        if !info.uses_far() {
            if info.mask & self.missing_mask == 0 {
                return Ok(());
            }
            return Err(FALLBACK);
        }
        if info.mask & self.missing_mask != 0 {
            return Err(FALLBACK);
        }
        let range = core.heap.terms.range(term, info);
        for idx in 31..range {
            if !matches!(self.get(idx), Some(Bind::Real(_))) {
                return Err(FALLBACK);
            }
        }
        Ok(())
    }

    fn fill_key(&self, core: &mut Core<'_>, term: TermId, info: &Term, key: &mut FastKey) -> bool {
        if info.uses_far() || !core.heap.terms.shared(term, info) {
            return false;
        }
        let mut mask = info.mask;
        if index(mask.count_ones()) > KEY_WORDS {
            return false;
        }
        let first = core.heap.terms.first_copy(term, info);
        let root = if info.params() == 0 {
            0
        } else {
            self.scope.root()
        };
        let header = pair(first.0, root);
        let mut state = header;
        let mut used = 0_usize;
        while mask != 0 {
            let idx = mask.trailing_zeros();
            let word = match self.get(idx) {
                Some(Bind::Real(val)) => u64::from(val.0),
                Some(Bind::Erased(ty)) => (1_u64 << 32) | u64::from(ty.0),
                Some(Bind::Unused) | None => return false,
            };
            let Some(slot) = key.words.get_mut(used) else {
                return false;
            };
            *slot = word;
            state = mix(state, word);
            used = used.wrapping_add(1);
            mask &= mask.wrapping_sub(1);
        }
        key.header = header;
        key.used = used;
        key.hash = hash1(state);
        true
    }
}

#[inline]
const fn mix(state: u64, value: u64) -> u64 {
    (state.rotate_left(29) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[derive(Clone, Copy)]
struct FrameMissing {
    mask: u32,
    count: usize,
    far_count: usize,
}

impl FrameMissing {
    const EMPTY: Self = Self {
        mask: 0,
        count: 0,
        far_count: 0,
    };

    #[inline]
    fn push(&mut self, missing: bool) {
        if self.mask & (1_u32 << 30) != 0 {
            self.far_count = self.far_count.saturating_add(1);
        }
        let bit = u32::from(missing);
        self.mask = (self.mask.wrapping_shl(1) | bit) & !FAR_BIT;
        if missing {
            self.count = self.count.saturating_add(1);
        }
    }
}

#[inline]
fn check_frame_no_missing(core: &Core<'_>, term: TermId, missing: FrameMissing) -> FastRes<()> {
    if missing.count == 0 {
        return Ok(());
    }
    let info = core.heap.terms.get(term);
    if info.closed() {
        return Ok(());
    }
    if (info.uses_far() && missing.far_count != 0) || (info.mask & missing.mask != 0) {
        return Err(FALLBACK);
    }
    Ok(())
}

struct FastChecker {
    env: Env,
    spine: Vec<TermId>,
    args: Vec<Val>,
    memo: FastMemo,
    goal_memo: FastGoalMemo,
    fits_noted: Vec<u64>,
}

impl FastChecker {
    const fn new() -> Self {
        Self {
            env: Env::new(),
            spine: Vec::new(),
            args: Vec::new(),
            memo: FastMemo::new(),
            goal_memo: FastGoalMemo::new(),
            fits_noted: Vec::new(),
        }
    }

    fn close_safe(&self, core: &mut Core<'_>, shape: Shape, term: TermId) -> FastRes<Val> {
        let info = core.heap.terms.get(term);
        self.env.check_no_missing(core, term, info)?;
        from_res(core.heap.close(shape, term, &self.env.scope))
    }

    fn check_sort(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        want: bool,
    ) -> FastRes<(LevelId, Out)> {
        let found = self.check_term(core, term, want)?;
        let level = from_res(core.as_sort(found.ty))?.ok_or(FALLBACK)?;
        Ok((level, found.out))
    }

    fn check_goal(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        expected: Val,
        want: bool,
    ) -> FastRes<Out> {
        let info = core.heap.terms.get(term);
        match info.node {
            Node::Lam(..) => self.check_goal_lam(core, term, expected, want),
            Node::Let(..) => self.check_goal_let(core, term, expected, want),
            _ => {
                let found = self.check_term(core, term, want)?;
                if found.ty != expected && !from_res(core.conv(found.ty, expected))? {
                    return Err(FALLBACK);
                }
                Ok(found.out)
            }
        }
    }

    fn check_goal_let(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        expected: Val,
        want: bool,
    ) -> FastRes<Out> {
        let info = *core.heap.terms.get(term);
        let shared = core.heap.terms.shared(term, &info);
        let can_recall = shared
            && self.env.check_no_missing(core, term, &info).is_ok()
            && core.caches.enabled(0);
        if can_recall && want {
            let found = self.check_term_compound(core, term, &info, true)?;
            if found.ty != expected && !from_res(core.conv(found.ty, expected))? {
                return Err(FALLBACK);
            }
            return Ok(found.out);
        }
        let mut key = FastKey::EMPTY;
        let use_memo = shared && !can_recall && self.env.fill_key(core, term, &info, &mut key);
        if want && use_memo {
            let (ty, value) = self.memo.get_full(&key);
            if ty != Val::NONE && value != Val::NONE {
                if ty != expected && !from_res(core.conv(ty, expected))? {
                    return Err(FALLBACK);
                }
                return Ok(Out::Real(value));
            }
            from_res(core.enter())?;
            let res = self.check_let(core, term, true);
            core.leave();
            let found = res?;
            self.memo
                .set(&key, found.ty, found.out.real().unwrap_or(Val::NONE));
            if found.ty != expected && !from_res(core.conv(found.ty, expected))? {
                return Err(FALLBACK);
            }
            return Ok(found.out);
        }
        let use_goal_memo = shared && !want && self.env.fill_key(core, term, &info, &mut key);
        let mut recalled_key = Key::EMPTY;
        if can_recall {
            from_res(core.heap.key(term, &self.env.scope, &mut recalled_key))?;
            let known = core.caches.recalled(&recalled_key);
            if known.ty != Val::NONE {
                if known.ty != expected && !from_res(core.conv(known.ty, expected))? {
                    return Err(FALLBACK);
                }
                return Ok(Out::None);
            }
        }
        if use_goal_memo && self.goal_memo.contains(&key, expected) {
            return Ok(Out::None);
        }
        from_res(core.enter())?;
        let saved = self.env.save(core);
        let result = (|| {
            let mut cur = term;
            let mut peeled = 0_usize;
            while let Node::Let(ty, val, body) = core.node(cur) {
                if peeled > 0 && core.heap.terms.shared(cur, core.heap.terms.get(cur)) {
                    break;
                }
                if peeled >= MAX_LET_PEEL {
                    return Err(FALLBACK);
                }
                peeled = peeled.wrapping_add(1);
                from_res(core.tick())?;
                self.push_let(core, ty, val, body)?;
                cur = body;
            }
            if want {
                let body_out = self.check_goal(core, cur, expected, true)?;
                if body_out.real().is_none() {
                    return Err(FALLBACK);
                }
                Ok(body_out)
            } else {
                self.check_goal(core, cur, expected, false)
            }
        })();
        self.env.restore(core, saved);
        core.leave();
        let out = result?;
        if can_recall {
            core.caches.recall(&recalled_key, Val::NONE, expected);
        }
        if use_goal_memo {
            self.goal_memo.insert(&key, expected);
        }
        Ok(out)
    }

    fn push_let(
        &mut self,
        core: &mut Core<'_>,
        ty: TermId,
        val: TermId,
        body: TermId,
    ) -> FastRes<()> {
        let fast_prop = if self.env.scope.root() == 0 && core.heap.terms.get(ty).closed() {
            core.fixed.get(ty).some().and_then(|v| {
                let t = core.caches.get(Side::Type, v);
                match core.heap.cell(t) {
                    Cell::Sort(lvl) => Some((v, lvl)),
                    _ => None,
                }
            })
        } else {
            None
        };
        let (sort_lvl, ty_val) = if let Some((v, lvl)) = fast_prop {
            (lvl, v)
        } else {
            let (lvl, ty_out) = self.check_sort(core, ty, true)?;
            (lvl, ty_out.real().ok_or(FALLBACK)?)
        };
        let body_uses = core.heap.terms.get(body).uses_bound();
        if !body_uses {
            let _ = self.check_goal(core, val, ty_val, false)?;
            self.env.push(core, Bind::Unused)?;
            return Ok(());
        }
        let is_prop = sort_lvl == core.levels.zero() || from_res(core.level_zero(sort_lvl))?;
        if is_prop {
            let _ = self.check_goal(core, val, ty_val, false)?;
            self.env.push(core, Bind::Erased(ty_val))?;
            return Ok(());
        }
        let val_out = self.check_goal(core, val, ty_val, true)?;
        let val_val = val_out.real().ok_or(FALLBACK)?;
        self.env.push(core, Bind::Real(val_val))?;
        Ok(())
    }

    fn check_goal_lam(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        expected: Val,
        want: bool,
    ) -> FastRes<Out> {
        let orig_term = term;
        let orig_saved = self.env.save(core);
        let info = *core.heap.terms.get(orig_term);
        let no_missing = self.env.check_no_missing(core, orig_term, &info).is_ok();
        let fits_key = if !want
            && no_missing
            && core.caches.enabled(0)
            && core.heap.terms.shared(orig_term, &info)
        {
            let at = from_res(core.heap.close(Shape::Lam, orig_term, &self.env.scope))?;
            Some(pair(at.0, expected.0))
        } else {
            None
        };
        if fits_key.is_some_and(|fk| core.caches.fits.get(fk).is_some()) {
            return Ok(Out::None);
        }
        let mut key = FastKey::EMPTY;
        let use_memo =
            !want && fits_key.is_none() && self.env.fill_key(core, orig_term, &info, &mut key);
        if use_memo && self.goal_memo.contains(&key, expected) {
            return Ok(Out::None);
        }
        let result = (|| {
            from_res(core.enter())?;
            let inner = self.check_against(core, orig_term, expected);
            core.leave();
            inner
        })();
        self.env.restore(core, orig_saved);
        result?;
        if let Some(fk) = fits_key {
            core.caches.fits.set(fk, 1);
            self.fits_noted.push(fk);
        } else if use_memo {
            self.goal_memo.insert(&key, expected);
        }
        if want {
            let closed = self.close_safe(core, Shape::Lam, orig_term)?;
            Ok(Out::Real(closed))
        } else {
            Ok(Out::None)
        }
    }

    fn check_against(
        &mut self,
        core: &mut Core<'_>,
        mut term: TermId,
        mut expected: Val,
    ) -> FastRes<()> {
        while let Node::Lam(..) = core.node(term) {
            expected = from_res(core.as_pi(expected))?.ok_or(FALLBACK)?;
            let Cell::Pi { term: goal, .. } = core.heap.cell(expected) else {
                let Node::Lam(ty, body) = core.node(term) else {
                    return Err(FALLBACK);
                };
                from_res(core.tick())?;
                let (_, own_out) = self.check_sort(core, ty, true)?;
                let own = own_out.real().ok_or(FALLBACK)?;
                let domain = from_res(core.domain(expected))?;
                if !from_res(core.conv(own, domain))? {
                    return Err(FALLBACK);
                }
                let info = core.heap.terms.get(term);
                self.env.check_no_missing(core, term, info)?;
                let level = from_res(core.heap.reach(term, &self.env.scope))?
                    .max(core.heap.level(own))
                    .max(core.heap.level(expected));
                let local = from_res(core.heap.local(level, own))?;
                expected = from_res(core.codomain(expected, local))?;
                self.env.push(core, Bind::Real(local))?;
                term = body;
                continue;
            };
            let mut goal = goal;
            let mut frame = from_res(core.heap.opened(expected))?;
            while let Node::Lam(ty, body) = core.node(term)
                && let Node::Pi(domain, codomain) = core.node(goal)
            {
                from_res(core.tick())?;
                let used = core.heap.terms.get(body).uses_bound()
                    || core.heap.terms.get(codomain).uses_bound();
                let (_, own_out) = self.check_sort(core, ty, true)?;
                let own = own_out.real().ok_or(FALLBACK)?;
                expect_val_safe(core, own, domain, &frame)?;
                let bind = if used {
                    if self.env.missing_count != 0 {
                        let info = core.heap.terms.get(term);
                        self.env.check_no_missing(core, term, info)?;
                    }
                    let term_reach = from_res(core.heap.reach(term, &self.env.scope))?;
                    let goal_reach = from_res(core.heap.reach(goal, &frame))?;
                    let level = term_reach.max(goal_reach).max(core.heap.level(own));
                    let local = from_res(core.heap.local(level, own))?;
                    Bind::Real(local)
                } else {
                    Bind::Unused
                };
                let heap_val = match bind {
                    Bind::Real(val) => val,
                    Bind::Erased(_) | Bind::Unused => Val::NONE,
                };
                let bit = u32::from(!matches!(bind, Bind::Real(_)));
                let next = from_res(core.heap.deepen_pair(&self.env.scope, &mut frame, heap_val))?;
                self.env.scope = next;
                self.env.missing_mask = (self.env.missing_mask.wrapping_shl(1) | bit) & !FAR_BIT;
                if bit != 0 {
                    self.env.missing_count = self.env.missing_count.saturating_add(1);
                }
                self.env.binds.push(bind);
                term = body;
                goal = codomain;
            }
            if !matches!(core.node(term), Node::Lam(..) | Node::Let(..)) {
                let found = self.check_term(core, term, false)?;
                return expect_val_safe(core, found.ty, goal, &frame);
            }
            expected = from_res(core.eval(goal, &frame))?;
        }
        let _ = self.check_goal(core, term, expected, false)?;
        Ok(())
    }

    fn check_term(&mut self, core: &mut Core<'_>, term: TermId, want: bool) -> FastRes<Typed> {
        let info = *core.heap.terms.get(term);
        match info.node {
            Node::BVar(idx) => {
                let bind = self.env.get(idx).ok_or(FALLBACK)?;
                match bind {
                    Bind::Real(val) => {
                        let ty = from_res(core.infer(val))?;
                        Ok(Typed {
                            ty,
                            out: Out::Real(val),
                        })
                    }
                    Bind::Erased(ty) => {
                        if want {
                            Err(FALLBACK)
                        } else {
                            Ok(Typed {
                                ty,
                                out: Out::Erased(ty),
                            })
                        }
                    }
                    Bind::Unused => Err(FALLBACK),
                }
            }
            Node::FVar { .. } | Node::Str(_) | Node::Bytes(_) => Err(FALLBACK),
            Node::Sort(level) => {
                let level = from_res(core.level_at(level, self.env.scope.root()))?;
                let next = core.levels.succ(level).ok_or(FALLBACK)?;
                let ty = from_res(core.sort(next))?;
                let out = if want {
                    Out::Real(from_res(core.sort(level))?)
                } else {
                    Out::None
                };
                Ok(Typed { ty, out })
            }
            Node::Const { .. } | Node::Nat(_) => {
                let mut value = core.leaf(term, &self.env.scope);
                if value == Val::NONE {
                    value = from_res(core.eval(term, &self.env.scope))?;
                }
                let ty = from_res(core.infer(value))?;
                Ok(Typed {
                    ty,
                    out: Out::Real(value),
                })
            }
            _ => self.check_term_compound(core, term, &info, want),
        }
    }

    fn check_term_compound(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        info: &Term,
        want: bool,
    ) -> FastRes<Typed> {
        let can_recall = self.env.check_no_missing(core, term, info).is_ok()
            && core.caches.enabled(0)
            && core.heap.terms.shared(term, info);
        let mut recalled_key = Key::EMPTY;
        if can_recall {
            from_res(core.heap.key(term, &self.env.scope, &mut recalled_key))?;
            let known = core.caches.recalled(&recalled_key);
            if known.ty != Val::NONE {
                if want && known.value == Val::NONE {
                    let (depth, vars, args) = (core.depth, core.heap.vars_len(), core.args.len());
                    let res = core.eval(term, &self.env.scope);
                    core.depth = depth;
                    core.heap.truncate_vars(vars);
                    core.args.truncate(args);
                    let value = from_res(res)?;
                    core.caches.recall(&recalled_key, value, Val::NONE);
                    core.caches.set(Side::Type, value, known.ty);
                    return Ok(Typed {
                        ty: known.ty,
                        out: Out::Real(value),
                    });
                }
                if known.value != Val::NONE {
                    core.caches.set(Side::Type, known.value, known.ty);
                }
                return Ok(Typed {
                    ty: known.ty,
                    out: if want {
                        Out::Real(known.value)
                    } else {
                        Out::None
                    },
                });
            }
        }
        let mut key = FastKey::EMPTY;
        let use_memo = !can_recall && self.env.fill_key(core, term, info, &mut key);
        if use_memo {
            let (ty, value) = self.memo.get_full(&key);
            if ty != Val::NONE && (!want || value != Val::NONE) {
                return Ok(Typed {
                    ty,
                    out: if want { Out::Real(value) } else { Out::None },
                });
            }
        }
        from_res(core.enter())?;
        let res = self.check_step(core, term, info.node, want);
        core.leave();
        let typed = res?;
        if can_recall {
            let val = typed.out.real().unwrap_or(Val::NONE);
            core.caches.recall(&recalled_key, val, typed.ty);
        } else if use_memo {
            self.memo
                .set(&key, typed.ty, typed.out.real().unwrap_or(Val::NONE));
        }
        if let Out::Real(val) = typed.out {
            core.caches.set(Side::Type, val, typed.ty);
        }
        Ok(typed)
    }

    fn check_step(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        node: Node,
        want: bool,
    ) -> FastRes<Typed> {
        from_res(core.tick())?;
        match node {
            Node::App(..) => self.check_app(core, term, want),
            Node::Let(..) => self.check_let(core, term, want),
            Node::Lam(..) => self.check_lam_infer(core, term, want),
            Node::Pi(..) => self.check_pi(core, term, want),
            Node::Proj { name, idx, value } => {
                let subject = self.check_term(core, value, true)?;
                let subject_val = subject.out.real().ok_or(FALLBACK)?;
                let proj_val = from_res(core.projection(name, idx, subject_val))?;
                let proj_ty = from_res(core.projected_type(name, idx, subject_val, subject.ty))?;
                Ok(Typed {
                    ty: proj_ty,
                    out: if want { Out::Real(proj_val) } else { Out::None },
                })
            }
            _ => Err(FALLBACK),
        }
    }

    fn check_let(&mut self, core: &mut Core<'_>, term: TermId, want: bool) -> FastRes<Typed> {
        let saved = self.env.save(core);
        let result = (|| {
            let mut cur = term;
            let mut peeled = 0_usize;
            while let Node::Let(ty, val, body) = core.node(cur) {
                if peeled > 0 && core.heap.terms.shared(cur, core.heap.terms.get(cur)) {
                    break;
                }
                if peeled >= MAX_LET_PEEL {
                    return Err(FALLBACK);
                }
                peeled = peeled.wrapping_add(1);
                from_res(core.tick())?;
                self.push_let(core, ty, val, body)?;
                cur = body;
            }
            self.check_term(core, cur, want)
        })();
        self.env.restore(core, saved);
        result
    }

    fn check_lam_infer(&mut self, core: &mut Core<'_>, term: TermId, want: bool) -> FastRes<Typed> {
        let info = core.heap.terms.get(term);
        self.env.check_no_missing(core, term, info)?;
        let saved = self.env.save(core);
        let result = (|| {
            let mut cur = term;
            while let Node::Lam(ty, body) = core.node(cur) {
                from_res(core.tick())?;
                let (_, own_out) = self.check_sort(core, ty, true)?;
                let own = own_out.real().ok_or(FALLBACK)?;
                let used = core.heap.terms.get(body).uses_bound();
                let bind = if used {
                    let cur_info = core.heap.terms.get(cur);
                    self.env.check_no_missing(core, cur, cur_info)?;
                    let level =
                        from_res(core.heap.reach(cur, &self.env.scope))?.max(core.heap.level(own));
                    Bind::Real(from_res(core.heap.local(level, own))?)
                } else {
                    Bind::Unused
                };
                self.env.push(core, bind)?;
                cur = body;
            }
            self.check_term(core, cur, false)
        })();
        self.env.restore(core, saved);
        let _ = result?;
        let value = self.close_safe(core, Shape::Lam, term)?;
        let ty = from_res(core.heap.make(Cell::PiOf(value)))?;
        Ok(Typed {
            ty,
            out: if want { Out::Real(value) } else { Out::None },
        })
    }

    fn check_pi(&mut self, core: &mut Core<'_>, term: TermId, want: bool) -> FastRes<Typed> {
        if want {
            let info = core.heap.terms.get(term);
            self.env.check_no_missing(core, term, info)?;
        }
        let saved = self.env.save(core);
        let mut domains = Vec::new();
        let result = (|| {
            let mut cur = term;
            while let Node::Pi(ty, body) = core.node(cur) {
                from_res(core.tick())?;
                let used = core.heap.terms.get(body).uses_bound();
                let (d_lvl, dom_out) = self.check_sort(core, ty, used)?;
                domains.push(d_lvl);
                let bind = if used {
                    let dom = dom_out.real().ok_or(FALLBACK)?;
                    let cur_info = core.heap.terms.get(cur);
                    self.env.check_no_missing(core, cur, cur_info)?;
                    let level =
                        from_res(core.heap.reach(cur, &self.env.scope))?.max(core.heap.level(dom));
                    Bind::Real(from_res(core.heap.local(level, dom))?)
                } else {
                    Bind::Unused
                };
                self.env.push(core, bind)?;
                cur = body;
            }
            self.check_sort(core, cur, false).map(|(lvl, _)| lvl)
        })();
        self.env.restore(core, saved);
        let mut level = result?;
        for &d_lvl in domains.iter().rev() {
            level = core.levels.mk_imax(d_lvl, level).ok_or(FALLBACK)?;
        }
        let ty = from_res(core.sort(level))?;
        let out = if want {
            Out::Real(self.close_safe(core, Shape::Pi, term)?)
        } else {
            Out::None
        };
        Ok(Typed { ty, out })
    }

    fn check_app(&mut self, core: &mut Core<'_>, term: TermId, want: bool) -> FastRes<Typed> {
        let base = self.spine.len();
        let args_base = self.args.len();
        let result = (|| {
            let mut head = term;
            while let Node::App(f, x) = core.node(head) {
                self.spine.push(x);
                from_res(core.stride(self.spine.len().wrapping_sub(base)))?;
                head = f;
            }
            let head_node = core.node(head);
            if let Node::Const { name, levels } = head_node
                && self.spine.len() > base
                && let Some((ty, out, done)) =
                    self.check_const_app(core, (head, name, levels), want, base, args_base)?
            {
                if done {
                    return Ok(Typed { ty, out });
                }
                return self.check_app_tail(core, out, ty, want, base, args_base);
            }
            let head_typed = self.check_term(core, head, want)?;
            self.check_app_tail(core, head_typed.out, head_typed.ty, want, base, args_base)
        })();
        self.spine.truncate(base);
        self.args.truncate(args_base);
        result
    }

    fn resolve_tel(
        core: &mut Core<'_>,
        name: NameId,
        need: usize,
    ) -> Option<(TelSpan, usize, u64)> {
        let constant = core.constant(name)?;
        let (c_ty, c_arity, c_skip) = (constant.ty, constant.arity, constant.skip);
        if !core.caches.enabled(0) {
            return None;
        }
        if let Some(span) = core.caches.telescopes.get(name, c_ty)
            && (index(span.len) >= need || span.done)
        {
            return (span.done || need <= index(span.len)).then_some((span, c_arity, c_skip));
        }
        if !c_ty.is_base() || !matches!(core.heap.terms.node(c_ty), Node::Pi(..)) {
            return None;
        }
        let span = core
            .caches
            .telescopes
            .ensure(&core.heap.terms, name, c_ty, need)?;
        (span.done || need <= index(span.len)).then_some((span, c_arity, c_skip))
    }

    fn check_const_app(
        &mut self,
        core: &mut Core<'_>,
        (head, name, levels): (TermId, NameId, u32),
        want: bool,
        base: usize,
        args_base: usize,
    ) -> FastRes<Option<(Val, Out, bool)>> {
        let need = self.spine.len().wrapping_sub(base);
        let Some((span, arity, skip)) = Self::resolve_tel(core, name, need) else {
            return Ok(None);
        };
        let (list, root) = if levels == 0 && arity == 0 {
            (0, 0)
        } else {
            let list = from_res(core.list_at(levels, self.env.scope.root()))?;
            let root = from_res(core.const_root(name, list))?;
            (list, root)
        };
        let vars = core.heap.vars_len();
        let mut frame = if root == 0 {
            Scope::empty()
        } else {
            from_res(core.heap.scope(root))?
        };
        let mut frame_grown = false;
        let mut frame_missing = FrameMissing::EMPTY;
        let step: FastRes<(Val, bool)> = (|| {
            let mut consumed = 0_usize;
            while self.spine.len() > base
                && let Some(param) = core.caches.telescopes.param(span, consumed)
            {
                let arg = self.spine.pop().ok_or(FALLBACK)?;
                let dep = param.has(TelParam::DEPENDS);
                let is_skip = u32::try_from(consumed)
                    .is_ok_and(|bit| bit < 64 && skip.wrapping_shr(bit) & 1 != 0);
                let pushed_val = if !want && (!dep || is_skip) {
                    let arg_out =
                        self.check_arg_against_tel(core, arg, param, &frame, frame_missing, false)?;
                    if dep { arg_out.real() } else { None }
                } else {
                    let arg_out =
                        self.check_arg_against_tel(core, arg, param, &frame, frame_missing, true)?;
                    let val = arg_out.real().ok_or(FALLBACK)?;
                    if want {
                        self.args.push(val);
                    }
                    Some(val)
                };
                if dep || frame_grown {
                    frame_missing.push(dep && pushed_val.is_none());
                    from_res(
                        core.heap
                            .extend(&mut frame, pushed_val.unwrap_or(Val::NONE)),
                    )?;
                    frame_grown = true;
                }
                consumed = consumed.wrapping_add(1);
            }
            let done = self.spine.len() == base;
            let ty = eval_tel_result_safe(core, span, consumed, &frame, frame_missing)?;
            Ok((ty, done))
        })();
        if frame_grown {
            core.heap.truncate_vars(vars);
        }
        let (ty, done) = step?;
        if want {
            let head_val = const_head_val(core, head, name, list, self.env.scope.root())?;
            if done {
                if let Some(own) = self.args.get_mut(args_base..) {
                    own.reverse();
                }
                let wrapped = wrap_local(core, head_val, &mut self.args, args_base)?;
                let known = core.caches.get(Side::Type, wrapped);
                let out_ty = if known == Val::NONE { ty } else { known };
                return Ok(Some((out_ty, Out::Real(wrapped), true)));
            }
            return Ok(Some((ty, Out::Real(head_val), false)));
        }
        Ok(Some((ty, Out::None, done)))
    }

    fn check_arg_against_tel(
        &mut self,
        core: &mut Core<'_>,
        arg: TermId,
        param: TelParam,
        frame: &Scope,
        frame_missing: FrameMissing,
        want_val: bool,
    ) -> FastRes<Out> {
        let anode = core.node(arg);
        if matches!(anode, Node::Lam(..)) {
            check_frame_no_missing(core, param.domain, frame_missing)?;
            let expected = eval_tel_domain(core, param, frame)?;
            return self.check_goal(core, arg, expected, want_val);
        }
        if let Node::BVar(idx) = anode {
            return match self.env.get(idx) {
                Some(Bind::Real(val)) => {
                    let aty = from_res(core.infer(val))?;
                    check_frame_no_missing(core, param.domain, frame_missing)?;
                    expect_tel_safe(core, aty, param, frame)?;
                    Ok(Out::Real(val))
                }
                Some(Bind::Erased(aty)) if !want_val => {
                    if param.has(TelParam::ZERO_PARAMS) {
                        let expected = core.fixed.get(param.domain);
                        if expected == aty && expected != Val::NONE {
                            return Ok(Out::Erased(aty));
                        }
                    }
                    check_frame_no_missing(core, param.domain, frame_missing)?;
                    expect_tel_safe(core, aty, param, frame)?;
                    Ok(Out::Erased(aty))
                }
                _ => Err(FALLBACK),
            };
        }
        let found = self.check_term(core, arg, want_val)?;
        check_frame_no_missing(core, param.domain, frame_missing)?;
        expect_tel_safe(core, found.ty, param, frame)?;
        Ok(found.out)
    }

    fn check_app_tail(
        &mut self,
        core: &mut Core<'_>,
        mut head_out: Out,
        mut ty: Val,
        want: bool,
        base: usize,
        args_base: usize,
    ) -> FastRes<Typed> {
        while self.spine.len() > base {
            ty = from_res(core.as_pi(ty))?.ok_or(FALLBACK)?;
            let Cell::Pi { term, .. } = core.heap.cell(ty) else {
                let arg = self.spine.pop().ok_or(FALLBACK)?;
                let expected = from_res(core.domain(ty))?;
                let arg_out = self.check_goal(core, arg, expected, true)?;
                let arg_val = arg_out.real().ok_or(FALLBACK)?;
                ty = from_res(core.codomain(ty, arg_val))?;
                if want {
                    self.args.push(arg_val);
                }
                continue;
            };
            let vars = core.heap.vars_len();
            let mut frame = from_res(core.heap.frame(ty))?;
            let step: FastRes<Val> = (|| {
                let mut body = term;
                while self.spine.len() > base
                    && let Node::Pi(domain, inner) = core.node(body)
                {
                    let arg = self.spine.pop().ok_or(FALLBACK)?;
                    let dep = core.heap.terms.get(inner).uses_bound();
                    let need_val = want || dep;
                    let arg_out = if matches!(core.node(arg), Node::Lam(..)) {
                        let expected = from_res(core.eval(domain, frame.scope()))?;
                        self.check_goal(core, arg, expected, need_val)?
                    } else {
                        let found = self.check_term(core, arg, need_val)?;
                        expect_val_safe(core, found.ty, domain, frame.scope())?;
                        found.out
                    };
                    let hv = if dep || want {
                        let v = arg_out.real().ok_or(FALLBACK)?;
                        if want {
                            self.args.push(v);
                        }
                        v
                    } else {
                        Val::NONE
                    };
                    from_res(core.heap.grow(&mut frame, hv))?;
                    body = inner;
                }
                from_res(core.eval(body, frame.scope()))
            })();
            core.heap.truncate_vars(vars);
            ty = step?;
        }
        if want {
            let head_val = head_out.real().ok_or(FALLBACK)?;
            if self.args.len() > args_base {
                if let Some(own) = self.args.get_mut(args_base..) {
                    own.reverse();
                }
                let wrapped = wrap_local(core, head_val, &mut self.args, args_base)?;
                head_out = Out::Real(wrapped);
                let known = core.caches.get(Side::Type, wrapped);
                if known != Val::NONE {
                    ty = known;
                }
            }
            return Ok(Typed { ty, out: head_out });
        }
        Ok(Typed { ty, out: Out::None })
    }
}

fn eval_tel_domain(core: &mut Core<'_>, param: TelParam, scope: &Scope) -> FastRes<Val> {
    if param.has(TelParam::BVAR) {
        let known = core.heap.peek(scope, param.bvar);
        if known != Val::NONE {
            return Ok(known);
        }
    } else if param.has(TelParam::ZERO_PARAMS) {
        let known = core.fixed.get(param.domain);
        if known != Val::NONE {
            return Ok(known);
        }
    }
    from_res(core.eval(param.domain, scope))
}

fn eval_tel_result_safe(
    core: &mut Core<'_>,
    span: TelSpan,
    consumed: usize,
    scope: &Scope,
    frame_missing: FrameMissing,
) -> FastRes<Val> {
    if consumed == index(span.len) && span.done {
        if span.body_flags & TEL_BODY_BVAR != 0 {
            let found = core.heap.peek(scope, span.body_bvar);
            if found != Val::NONE {
                return Ok(found);
            }
            return Err(FALLBACK);
        }
        if span.body_flags & TEL_BODY_ZERO_PARAMS != 0 {
            let known = core.fixed.get(span.body);
            if known != Val::NONE {
                return Ok(known);
            }
        }
        check_frame_no_missing(core, span.body, frame_missing)?;
        return from_res(core.eval(span.body, scope));
    }
    if let Some(param) = core.caches.telescopes.param(span, consumed) {
        if param.has(TelParam::PI_ZERO_PARAMS) {
            let known = core.fixed.get(param.pi);
            if known != Val::NONE {
                return Ok(known);
            }
        }
        check_frame_no_missing(core, param.pi, frame_missing)?;
        return from_res(core.eval(param.pi, scope));
    }
    check_frame_no_missing(core, span.body, frame_missing)?;
    from_res(core.eval(span.body, scope))
}

fn expect_tel_safe(
    core: &mut Core<'_>,
    actual: Val,
    param: TelParam,
    scope: &Scope,
) -> FastRes<()> {
    if param.has(TelParam::BVAR) {
        let expected = core.heap.peek(scope, param.bvar);
        if expected == actual {
            return Ok(());
        }
        if expected != Val::NONE {
            return reconcile_safe(core, actual, expected);
        }
        return Err(FALLBACK);
    }
    if param.has(TelParam::CLOSED) {
        let expected = if param.has(TelParam::ZERO_PARAMS) {
            let known = core.fixed.get(param.domain);
            if known == Val::NONE {
                from_res(core.eval(param.domain, scope))?
            } else {
                known
            }
        } else {
            from_res(core.eval(param.domain, scope))?
        };
        if expected == actual {
            return Ok(());
        }
        return reconcile_safe(core, actual, expected);
    }
    if param.has(TelParam::SMALL_FIT) && fits_safe(core, param.domain, scope, actual)? {
        return Ok(());
    }
    let expected = from_res(core.eval(param.domain, scope))?;
    reconcile_safe(core, actual, expected)
}

fn expect_val_safe(core: &mut Core<'_>, actual: Val, wanted: TermId, scope: &Scope) -> FastRes<()> {
    let info = core.heap.terms.get(wanted);
    if let Node::BVar(idx) = info.node {
        if core.heap.peek(scope, idx) == actual {
            return Ok(());
        }
    } else if info.closed() {
        let expected = from_res(core.eval(wanted, scope))?;
        if expected == actual {
            return Ok(());
        }
        return reconcile_safe(core, actual, expected);
    } else if info.size() <= FIT_SIZE && fits_safe(core, wanted, scope, actual)? {
        return Ok(());
    }
    let expected = from_res(core.eval(wanted, scope))?;
    reconcile_safe(core, actual, expected)
}

fn reconcile_safe(core: &mut Core<'_>, actual: Val, expected: Val) -> FastRes<()> {
    if from_res(core.conv(actual, expected))? {
        return Ok(());
    }
    Err(FALLBACK)
}

fn fits_safe(core: &mut Core<'_>, term: TermId, scope: &Scope, actual: Val) -> FastRes<bool> {
    let (mut term, mut actual, mut past) = (term, actual, 0_usize);
    loop {
        let known = core.leaf(term, scope);
        if known != Val::NONE {
            if past == 0 {
                return Ok(known == actual);
            }
            let rest = core.heap.args(actual).len().saturating_sub(past);
            if core.heap.head(known) != core.heap.head(actual)
                || core.heap.args(known).len() != rest
            {
                return Ok(false);
            }
            from_res(core.walk(rest))?;
            return Ok(core.heap.args(actual).get(past..) == Some(core.heap.args(known)));
        }
        let node = core.heap.terms.get(term).node;
        if let Some(&arg) = core.heap.args(actual).get(past) {
            let Node::App(f, x) = node else {
                return Ok(false);
            };
            let known = core.leaf(x, scope);
            let same = if known == Val::NONE {
                fits_safe(core, x, scope, arg)?
            } else {
                known == arg
            };
            if !same {
                return Ok(false);
            }
            (term, past) = (f, past.wrapping_add(1));
            continue;
        }
        if past != 0 {
            (actual, past) = (core.heap.head(actual), 0);
        }
        match (node, core.heap.cell(actual)) {
            (Node::Lam(..), Cell::Lam { .. }) | (Node::Pi(..), Cell::Pi { .. }) => {
                return Ok(core.heap.covers(term, scope, actual));
            }
            (Node::Const { name, .. }, Cell::Const { name: other, .. }) if name != other => {
                return Ok(false);
            }
            (Node::Const { .. }, Cell::Const { .. })
            | (Node::Sort(_), Cell::Sort(_))
            | (Node::Nat(_), Cell::Nat(_))
            | (Node::Str(_), Cell::Str(_))
            | (Node::Bytes(_), Cell::Bytes(_)) => {
                return Ok(from_res(core.eval(term, scope))? == actual);
            }
            (
                Node::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => {
                term = value;
                actual = inner;
            }
            _ => return Ok(false),
        }
    }
}

fn const_head_val(
    core: &mut Core<'_>,
    head: TermId,
    name: NameId,
    list: u32,
    scope_root: u32,
) -> FastRes<Val> {
    let fixed_ok = scope_root == 0 || core.heap.terms.get(head).params() == 0;
    if fixed_ok {
        let known = core.fixed.get(head);
        if known != Val::NONE {
            return Ok(known);
        }
    }
    let value = from_res(core.heap.make(Cell::Const { name, levels: list }))?;
    if fixed_ok && core.caches.enabled(7) {
        core.fixed.set(head, value);
    }
    Ok(value)
}

fn wrap_local(core: &mut Core<'_>, head: Val, args: &mut Vec<Val>, base: usize) -> FastRes<Val> {
    if args.len() > base && matches!(core.heap.cell(head), Cell::App { .. }) {
        from_res(core.pay(core.arity(head)))?;
    }
    let slice = args.get(base..).unwrap_or_default();
    let value = from_res(core.heap.apply(head, slice))?;
    args.truncate(base);
    Ok(value)
}

fn begin_speculative(caches: &mut Caches) {
    caches.pending = Some(Vec::new());
    caches.swap_spare();
}

fn commit_speculative(caches: &mut Caches, fits_noted: &[u64]) {
    caches.pending = None;
    caches.recall.keep_noted();
    caches.conv.empty();
    caches.fits.empty();
    caches.swap_spare();
    for &fk in fits_noted {
        caches.fits.set(fk, 1);
    }
}

fn rollback_speculative(caches: &mut Caches) {
    caches.forget_numbers();
    for (side, at) in caches.pending.take().unwrap_or_default() {
        caches.write(side, at, Val::NONE);
    }
    caches.recall.forget_noted();
    caches.conv.empty();
    caches.fits.empty();
    caches.swap_spare();
}

pub(super) fn try_accept(core: &mut Core<'_>, ty: TermId, value: TermId) -> bool {
    begin_speculative(&mut core.caches);
    core.fixed.begin_speculative();
    let mut checker = FastChecker::new();
    let accepted = core
        .open_term(ty)
        .is_ok_and(|expected| checker.check_goal(core, value, expected, false).is_ok());
    if accepted {
        commit_speculative(&mut core.caches, &checker.fits_noted);
        core.fixed.commit_speculative();
    } else {
        rollback_speculative(&mut core.caches);
        core.fixed.rollback_speculative();
    }
    accepted
}

#[cfg(test)]
mod fast_proof_test;
