use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::recall::Fixed;
use super::super::table::{Memo, hash1, index, pair, split};
use super::super::tally::{Event, hit};
use super::super::term::{Node, Term, TermId, Terms};
use super::super::value::{Heap, Scope, Val, pair_key as key};

const LARGE: u32 = 8;
const MAX_CAPTURE_RANGE: u32 = 256;
const DENSE_CAP: usize = 256;
const NEAR_VARS: u32 = 31;
const NEAR_MASK: u32 = u32::MAX.wrapping_shr(1);
const TAG_SPARSE: u32 = u32::MAX;
const SPARSE_CAP: usize = 128;
const SEEN_SMALL_CAP: usize = 16;
const FV_VISIT_CAP: usize = 1 << 18;
const DOM_CACHE_ENTRIES: usize = 1 << 12;
const DOM_CACHE_WORDS: usize = 1 << 15;
const MAX_FAR_RUN: usize = 1 << 14;
const WARM_START: usize = 1 << 10;
const WARM_SLOTS: usize = 1 << 15;
pub(super) const WARM_WORDS: usize = 1 << 20;
const WARM_RUN: usize = 1 << 12;
const WARM_PROBE: usize = 8;
type Slot = [u32; 5];

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Fixed, (&Memo, &Memo), (bool, bool, u64));
    fn tick(&mut self) -> Res<()>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val>;
    fn conv(&mut self, a: Val, b: Val) -> Res<bool>;
}

pub(super) enum Outcome {
    Decided(bool),
    Tail(Val, Val),
}

struct Ctx<'a> {
    heap: &'a Heap<'a>,
    fixed: &'a Fixed,
    rooted: &'a Memo,
    conv: &'a Memo,
    level: u32,
    evictions: u64,
}

struct Staged {
    term: TermId,
    scope: Scope,
    frame: Scope,
    level: u32,
    step: usize,
    far: bool,
}

struct FarRun {
    start_step: usize,
    base_scope: Scope,
    base_frame: Scope,
    doms: Vec<TermId>,
    locals: Vec<Val>,
}

fn insert_coord(target: &mut Vec<u32>, coord: u32) -> bool {
    match target.binary_search(&coord) {
        Ok(_) => true,
        Err(at) => {
            if target.len() >= SPARSE_CAP {
                return false;
            }
            target.insert(at, coord);
            true
        }
    }
}

fn insert_all_shifted(target: &mut Vec<u32>, indices: &[u32], base_shift: u32) -> bool {
    for &idx in indices {
        let Some(coord) = base_shift.checked_add(idx) else {
            return false;
        };
        if !insert_coord(target, coord) {
            return false;
        }
    }
    true
}

struct FvWork {
    active: Vec<u32>,
    seen_small: Vec<(TermId, u32)>,
    seen_large: BTreeSet<(TermId, u32)>,
    stack: Vec<(TermId, u32)>,
    dom_scratch: Vec<u32>,
    dom_words: Vec<u32>,
    dom_spans: BTreeMap<TermId, (usize, usize)>,
    visits: usize,
}

impl FvWork {
    const fn new() -> Self {
        Self {
            active: Vec::new(),
            seen_small: Vec::new(),
            seen_large: BTreeSet::new(),
            stack: Vec::new(),
            dom_scratch: Vec::new(),
            dom_words: Vec::new(),
            dom_spans: BTreeMap::new(),
            visits: 0,
        }
    }

    fn mark_seen(&mut self, key: (TermId, u32)) -> bool {
        if self.seen_large.is_empty() {
            if self.seen_small.contains(&key) {
                return false;
            }
            if self.seen_small.len() < SEEN_SMALL_CAP {
                self.seen_small.push(key);
                return true;
            }
            self.seen_large.extend(self.seen_small.drain(..));
        }
        self.seen_large.insert(key)
    }

    fn clear_seen(&mut self) {
        self.seen_small.clear();
        if !self.seen_large.is_empty() {
            self.seen_large.clear();
        }
    }

    fn collect(&mut self, terms: &Terms<'_>, root: TermId, base_shift: u32) -> bool {
        let info = terms.get(root);
        if info.closed() {
            return true;
        }
        if let Node::BVar(idx) = terms.node(root) {
            if self.visits >= FV_VISIT_CAP {
                return false;
            }
            self.visits = self.visits.saturating_add(1);
            return self.insert_shifted(idx, base_shift);
        }
        if let Some(&(start, len)) = self.dom_spans.get(&root) {
            let Some(cached) = self.dom_words.get(start..start.saturating_add(len)) else {
                return false;
            };
            return insert_all_shifted(&mut self.active, cached, base_shift);
        }
        self.clear_seen();
        self.stack.clear();
        self.dom_scratch.clear();
        self.stack.push((root, 0));
        while let Some((cur, depth)) = self.stack.pop() {
            if self.visits >= FV_VISIT_CAP {
                return false;
            }
            self.visits = self.visits.saturating_add(1);
            let info = terms.get(cur);
            if info.closed() || terms.range(cur, info) <= depth || !self.mark_seen((cur, depth)) {
                continue;
            }
            if !self.push_children(terms.node(cur), depth) {
                return false;
            }
        }
        if self.dom_spans.len() < DOM_CACHE_ENTRIES
            && self.dom_words.len().saturating_add(self.dom_scratch.len()) <= DOM_CACHE_WORDS
        {
            let start = self.dom_words.len();
            let len = self.dom_scratch.len();
            self.dom_words.extend_from_slice(&self.dom_scratch);
            self.dom_spans.insert(root, (start, len));
        }
        insert_all_shifted(&mut self.active, &self.dom_scratch, base_shift)
    }

    fn insert_shifted(&mut self, shifted: u32, base_shift: u32) -> bool {
        let Some(coord) = base_shift.checked_add(shifted) else {
            return false;
        };
        insert_coord(&mut self.active, coord)
    }

    fn remove_bound(&mut self, removed: u32) {
        if self.active.first() == Some(&removed) {
            self.active.remove(0);
        }
    }

    fn push_children(&mut self, node: Node, depth: u32) -> bool {
        match node {
            Node::BVar(idx) => {
                if let Some(shifted) = idx.checked_sub(depth) {
                    return insert_coord(&mut self.dom_scratch, shifted);
                }
                true
            }
            Node::App(f, x) => {
                self.stack.push((f, depth));
                self.stack.push((x, depth));
                true
            }
            Node::Lam(ty, body) | Node::Pi(ty, body) => {
                let Some(next) = depth.checked_add(1) else {
                    return false;
                };
                self.stack.push((ty, depth));
                self.stack.push((body, next));
                true
            }
            Node::Let(ty, val, body) => {
                let Some(next) = depth.checked_add(1) else {
                    return false;
                };
                self.stack.push((ty, depth));
                self.stack.push((val, depth));
                self.stack.push((body, next));
                true
            }
            Node::Proj { value, .. } => {
                self.stack.push((value, depth));
                true
            }
            Node::FVar { .. }
            | Node::Sort(_)
            | Node::Const { .. }
            | Node::Nat(_)
            | Node::Str(_)
            | Node::Bytes(_) => true,
        }
    }
}

fn closed_val(ctx: &Ctx<'_>, term: TermId, info: &Term, root: u32) -> Option<Val> {
    let val = if root == 0 || info.params() == 0 {
        ctx.fixed.get(term)
    } else {
        Val(split(ctx.rooted.get(pair(term.0, root))?).1)
    };
    val.some()
}

fn home(term: u32, root: u32) -> usize {
    index(hash1(pair(term, root)))
}

fn window(len: usize, start: usize) -> impl Iterator<Item = usize> {
    let mask = len.wrapping_sub(1);
    (0..len.min(WARM_PROBE)).map(move |offset| start.wrapping_add(offset) & mask)
}

fn grow(slots: &mut Vec<Slot>) {
    let size = slots.len().saturating_mul(2).clamp(WARM_START, WARM_SLOTS);
    let old = core::mem::replace(slots, alloc::vec![[0; 5]; size]);
    let mask = old.len().wrapping_sub(1);
    for (at, entry @ [term, root, _, _, len]) in old.into_iter().enumerate() {
        if len == 0 {
            continue;
        }
        let start = home(term, root);
        let offset = at.wrapping_sub(start) & mask;
        if let Some(slot) = slots.get_mut(start.wrapping_add(offset) & size.wrapping_sub(1)) {
            *slot = entry;
        }
    }
}

struct CommitState {
    budget: usize,
    outer: bool,
}

struct FarPool {
    words: Vec<u32>,
    spans: Vec<Option<(usize, usize)>>,
}

impl FarPool {
    fn get(&self, pos: usize) -> Option<&[u32]> {
        let &(start, len) = self.spans.get(pos)?.as_ref()?;
        self.words.get(start..start.saturating_add(len))
    }
}

fn cached_outer(
    heap: &Heap<'_>,
    cache: &mut Vec<(u32, Option<u32>)>,
    far_run: &FarRun,
    outer_idx: u32,
) -> Option<u32> {
    if let Ok(at) = cache.binary_search_by_key(&outer_idx, |&(k, _)| k) {
        return cache.get(at).and_then(|&(_, v)| v);
    }
    let val = heap.same(&far_run.base_scope, &far_run.base_frame, outer_idx);
    if let Err(at) = cache.binary_search_by_key(&outer_idx, |&(k, _)| k) {
        cache.insert(at, (outer_idx, val));
    }
    val
}

impl Heap<'_> {
    fn captured_dense(
        &self,
        term: TermId,
        info: &Term,
    ) -> Option<impl Iterator<Item = u32> + Clone + use<>> {
        let near = info.mask & NEAR_MASK;
        let far = if info.uses_far() {
            let range = self.terms.range(term, info);
            if range > MAX_CAPTURE_RANGE {
                return None;
            }
            NEAR_VARS..range
        } else {
            0..0
        };
        let near = (0..NEAR_VARS).filter(move |&idx| near & 1_u32.wrapping_shl(idx) != 0);
        Some(near.chain(far))
    }

    fn same(&self, scope: &Scope, frame: &Scope, idx: u32) -> Option<u32> {
        let value = self.peek(scope, idx);
        (value != Val::NONE && value.0 != TAG_SPARSE && value == self.peek(frame, idx))
            .then_some(value.0)
    }

    fn matches_stored(
        &self,
        term: TermId,
        info: &Term,
        stored: &[u32],
        scope: &Scope,
        frame: &Scope,
    ) -> bool {
        if info.uses_far()
            && let Some((&TAG_SPARSE, rest)) = stored.split_first()
        {
            let Some((&count, pairs)) = rest.split_first() else {
                return false;
            };
            let count = index(count);
            if pairs.len() != count.saturating_mul(2) {
                return false;
            }
            let (chunks, rem) = pairs.as_chunks::<2>();
            if !rem.is_empty() {
                return false;
            }
            return chunks
                .iter()
                .all(|&[idx, word]| word != 0 && self.same(scope, frame, idx) == Some(word));
        }
        let Some(refs) = self.captured_dense(term, info) else {
            return false;
        };
        stored
            .iter()
            .map(|&word| Some(word))
            .eq(refs.map(|idx| self.same(scope, frame, idx)))
    }

    fn warmed(
        &self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        frame: &Scope,
        level: u32,
        evictions: u64,
    ) -> Option<u32> {
        let warm = &self.warm_binders;
        let slots = &warm.slots;
        let root = scope.root();
        window(slots.len(), home(term.0, root))
            .filter_map(|at| slots.get(at))
            .filter(|&&[seen, owner, incoming, start, len]| {
                len != 0
                    && seen == term.0
                    && owner == root
                    && incoming == level
                    && (warm.evictions == evictions || warm.last_outer == Some(start))
            })
            .find(|&&[_, _, _, start, len]| {
                let start = index(start);
                warm.words
                    .get(start..start.saturating_add(index(len)))
                    .is_some_and(|stored| self.matches_stored(term, info, stored, scope, frame))
            })
            .map(|&[_, _, _, start, _]| start)
    }

    fn capture_dense<'b>(
        &self,
        term: TermId,
        scope: &Scope,
        frame: &Scope,
        buf: &'b mut [u32; DENSE_CAP],
    ) -> Option<&'b [u32]> {
        let refs = self.captured_dense(term, self.terms.get(term))?;
        let mut count = 0;
        for idx in refs {
            *buf.get_mut(count)? = self.same(scope, frame, idx)?;
            count = count.saturating_add(1);
        }
        buf.get(..count).filter(|words| !words.is_empty())
    }

    fn seed_exit_fv(&self, work: &mut FvWork, exit_term: TermId, matched: Option<u32>) -> bool {
        let info = self.terms.get(exit_term);
        if info.closed() {
            return true;
        }
        if let Some(start) = matched {
            let start = index(start);
            if let Some((&TAG_SPARSE, tail)) = self
                .warm_binders
                .words
                .get(start..)
                .and_then(<[u32]>::split_first)
            {
                let Some((&count, pairs)) = tail.split_first() else {
                    return false;
                };
                let needed = index(count).saturating_mul(2);
                let Some(slice) = pairs.get(..needed) else {
                    return false;
                };
                let (chunks, _) = slice.as_chunks::<2>();
                for &[idx, _] in chunks {
                    if !work.insert_shifted(idx, 0) {
                        return false;
                    }
                }
                return true;
            }
        }
        work.collect(&self.terms, exit_term, 0)
    }

    fn push_sparse_entry(
        &self,
        active: &[u32],
        rel: usize,
        base_shift: u32,
        far_run: &FarRun,
        outer_cache: &mut Vec<(u32, Option<u32>)>,
        words: &mut Vec<u32>,
    ) -> Option<(usize, usize)> {
        let Ok(count) = u32::try_from(active.len()) else {
            return None;
        };
        let start = words.len();
        words.push(TAG_SPARSE);
        words.push(count);
        for &coord in active {
            let Some(idx) = coord.checked_sub(base_shift) else {
                words.truncate(start);
                return None;
            };
            let idx_usize = index(idx);
            let word = if idx_usize < rel {
                let pos = rel.wrapping_sub(idx_usize).wrapping_sub(1);
                let Some(&val) = far_run.locals.get(pos) else {
                    words.truncate(start);
                    return None;
                };
                if val == Val::NONE || val.0 == TAG_SPARSE {
                    words.truncate(start);
                    return None;
                }
                val.0
            } else {
                let Ok(outer_idx) = u32::try_from(idx_usize.wrapping_sub(rel)) else {
                    words.truncate(start);
                    return None;
                };
                let Some(val) = cached_outer(self, outer_cache, far_run, outer_idx) else {
                    words.truncate(start);
                    return None;
                };
                val
            };
            words.push(idx);
            words.push(word);
        }
        Some((start, words.len().wrapping_sub(start)))
    }

    fn compute_far_entries(
        &self,
        staged: &[Staged],
        far_run: &FarRun,
        exit_term: TermId,
        matched: Option<u32>,
    ) -> FarPool {
        let mut pool = FarPool {
            words: Vec::new(),
            spans: alloc::vec![None; staged.len()],
        };
        let total = far_run.doms.len();
        let mut work = FvWork::new();
        if !self.seed_exit_fv(&mut work, exit_term, matched) {
            return pool;
        }
        let mut cursor = staged.len();
        let mut outer_cache = Vec::new();
        for rel in (0..total).rev() {
            let Some(base_shift_usize) = total.checked_sub(rel) else {
                break;
            };
            let Ok(base_shift) = u32::try_from(base_shift_usize) else {
                break;
            };
            if let Some(removed) = base_shift.checked_sub(1) {
                work.remove_bound(removed);
            }
            let Some(&dom) = far_run.doms.get(rel) else {
                break;
            };
            if !work.collect(&self.terms, dom, base_shift) {
                break;
            }
            let target_step = far_run.start_step.saturating_add(rel);
            while let Some(next_pos) = cursor.checked_sub(1) {
                let Some(item) = staged.get(next_pos) else {
                    break;
                };
                if item.step < target_step {
                    break;
                }
                cursor = next_pos;
                if item.far
                    && item.step == target_step
                    && let Some(span) = self.push_sparse_entry(
                        &work.active,
                        rel,
                        base_shift,
                        far_run,
                        &mut outer_cache,
                        &mut pool.words,
                    )
                    && let Some(slot) = pool.spans.get_mut(cursor)
                {
                    *slot = Some(span);
                }
            }
        }
        pool
    }

    fn commit_one(
        &mut self,
        state: &mut CommitState,
        item: &Staged,
        fresh: &[u32],
        evictions: u64,
    ) -> bool {
        if fresh.len() > state.budget {
            return false;
        }
        state.budget = state.budget.saturating_sub(fresh.len());
        let warm = &mut self.warm_binders;
        if warm.evictions != evictions || warm.words.len().saturating_add(fresh.len()) > WARM_WORDS
        {
            if !state.outer {
                return false;
            }
            warm.words.clear();
            warm.slots.clear();
            warm.evictions = evictions;
            warm.last_outer = None;
        }
        let (Ok(start), Ok(len)) = (u32::try_from(warm.words.len()), u32::try_from(fresh.len()))
        else {
            return false;
        };
        if self.place(
            [item.term.0, item.scope.root(), item.level, start, len],
            fresh,
            state.outer,
        ) {
            self.warm_binders.words.extend_from_slice(fresh);
            if state.outer {
                self.warm_binders.last_outer = Some(start);
            }
        }
        state.outer = false;
        true
    }

    fn prefer_dense(&self, term: TermId, sparse_len: usize) -> bool {
        let info = self.terms.get(term);
        let range = self.terms.range(term, info);
        range <= MAX_CAPTURE_RANGE
            && index((info.mask & NEAR_MASK).count_ones())
                .saturating_add(index(range.saturating_sub(NEAR_VARS)))
                <= sparse_len
    }

    #[inline(never)]
    fn settle(
        &mut self,
        staged: &[Staged],
        far_run: Option<&FarRun>,
        exit_term: TermId,
        matched: Option<u32>,
        evictions: u64,
    ) {
        let far_pool = far_run.map(|fr| self.compute_far_entries(staged, fr, exit_term, matched));
        let mut state = CommitState {
            budget: WARM_RUN,
            outer: true,
        };
        let mut dense_buf = [0_u32; DENSE_CAP];
        for (pos, item) in staged.iter().enumerate() {
            let sparse = item
                .far
                .then(|| far_pool.as_ref().and_then(|pool| pool.get(pos)))
                .flatten();
            let dense = if sparse.is_none_or(|words| self.prefer_dense(item.term, words.len())) {
                self.capture_dense(item.term, &item.scope, &item.frame, &mut dense_buf)
            } else {
                None
            };
            let fresh = match (dense, sparse) {
                (Some(d), Some(s)) if d.len() <= s.len() => d,
                (_, Some(s)) => s,
                (Some(d), None) => d,
                (None, None) => continue,
            };
            if !self.commit_one(&mut state, item, fresh, evictions) {
                break;
            }
        }
    }

    fn place(&mut self, entry: Slot, fresh: &[u32], outer: bool) -> bool {
        let warm = &mut self.warm_binders;
        let (slots, words) = (&mut warm.slots, &warm.words);
        let [term, root, level, _, _] = entry;
        loop {
            if slots.is_empty() {
                grow(slots);
            }
            let start = home(term, root);
            let mut free = None;
            for at in window(slots.len(), start) {
                let Some(&[seen, owner, incoming, from, len]) = slots.get(at) else {
                    continue;
                };
                if len == 0 {
                    free = free.or(Some(at));
                    continue;
                }
                let from = index(from);
                let stored = words.get(from..from.saturating_add(index(len)));
                if seen == term && owner == root && incoming == level && stored == Some(fresh) {
                    return false;
                }
            }
            let full = slots.len() >= WARM_SLOTS;
            let mask = slots.len().wrapping_sub(1);
            let target = free.or_else(|| (full && outer).then_some(start & mask));
            if let Some(slot) = target.and_then(|at| slots.get_mut(at)) {
                *slot = entry;
                return true;
            }
            if full {
                return false;
            }
            grow(slots);
        }
    }
}

fn probe(
    ctx: &Ctx<'_>,
    left: (TermId, &Scope),
    right: (TermId, &Scope),
    matched: &mut Option<u32>,
) -> Option<bool> {
    let (li, ri) = (ctx.heap.terms.get(left.0), ctx.heap.terms.get(right.0));
    let large = li.size() > LARGE && ri.size() > LARGE;
    if large && left.0 == right.0 && (li.params() == 0 || left.1.root() == right.1.root()) {
        if li.closed() {
            return Some(true);
        }
        *matched = ctx
            .heap
            .warmed(left.0, li, left.1, right.1, ctx.level, ctx.evictions);
        return matched.map(|_| true);
    }
    if !li.closed() || !ri.closed() {
        return None;
    }
    let (lv, rv) = (
        closed_val(ctx, left.0, li, left.1.root())?,
        closed_val(ctx, right.0, ri, right.1.root())?,
    );
    if large && lv == rv {
        return Some(true);
    }
    if let Some(known) = ctx.conv.get(key(lv, rv)) {
        hit(Event::ConvCached);
        return Some(known != 0);
    }
    None
}

struct Recorder {
    staged: Vec<Staged>,
    far_run: Option<FarRun>,
    far_aborted: bool,
}

impl Recorder {
    const fn new() -> Self {
        Self {
            staged: Vec::new(),
            far_run: None,
            far_aborted: false,
        }
    }

    fn stage(
        &mut self,
        terms: &Terms<'_>,
        left: TermId,
        scope: Scope,
        frame: Scope,
        level: u32,
        step: usize,
    ) {
        let info = terms.get(left);
        let rooted = info.params() == 0 || scope.root() == frame.root();
        let open = !info.closed() && info.size() > LARGE;
        if !rooted || !open || self.staged.len() >= WARM_RUN {
            return;
        }
        let far = info.uses_far();
        if far && self.far_aborted && terms.range(left, info) > MAX_CAPTURE_RANGE {
            return;
        }
        if far && !self.far_aborted && self.far_run.is_none() {
            self.far_run = Some(FarRun {
                start_step: step,
                base_scope: scope,
                base_frame: frame,
                doms: Vec::new(),
                locals: Vec::new(),
            });
        }
        self.staged.push(Staged {
            term: left,
            scope,
            frame,
            level,
            step,
            far,
        });
    }

    fn track_step(&mut self, dom: TermId, local: Val) {
        if let Some(fr) = &mut self.far_run {
            if fr.doms.len() < MAX_FAR_RUN {
                fr.doms.push(dom);
                fr.locals.push(local);
            } else {
                self.far_run = None;
                self.far_aborted = true;
            }
        }
    }
}

pub(super) fn run<'a>(
    host: &mut impl Host<'a>,
    a: Val,
    b: Val,
    mut left: TermId,
    mut right: TermId,
) -> Res<Outcome> {
    let (heap, _, _, (cache_conv, can_record, mut generation)) = host.parts();
    let start = heap.vars_len();
    let mut recorder = Recorder::new();
    let mut matched = None;
    let (mut scope, mut frame) = (heap.opened(a)?, heap.opened(b)?);
    let mut level = heap.level(a).max(heap.level(b));
    let result = (|| -> Res<Outcome> {
        let mut step = 0_usize;
        loop {
            let (ln, rn) = {
                let (heap, _, _, _) = host.parts();
                (heap.terms.node(left), heap.terms.node(right))
            };
            let ((ty, body), (own, inner)) = match (ln, rn) {
                (Node::Pi(dom_l, body_l), Node::Pi(dom_r, body_r))
                | (Node::Lam(dom_l, body_l), Node::Lam(dom_r, body_r)) => {
                    ((dom_l, body_l), (dom_r, body_r))
                }
                _ => break,
            };
            if step != 0 && cache_conv {
                let hit_val = {
                    let (heap, fixed, (rooted, conv), (_, _, evictions)) = host.parts();
                    if recorder.staged.is_empty() {
                        generation = evictions;
                    }
                    let ctx = Ctx {
                        heap,
                        fixed,
                        rooted,
                        conv,
                        level,
                        evictions,
                    };
                    probe(&ctx, (left, &scope), (right, &frame), &mut matched)
                };
                if let Some(eq) = hit_val {
                    return Ok(Outcome::Decided(eq));
                }
                if can_record && left == right {
                    recorder.stage(&host.parts().0.terms, left, scope, frame, level, step);
                }
            }
            step = step.saturating_add(1);
            host.tick()?;
            let (dom, exp) = (host.eval(ty, &scope)?, host.eval(own, &frame)?);
            if !host.conv(dom, exp)? {
                return Ok(Outcome::Decided(false));
            }
            let (heap, _, _, _) = host.parts();
            let used = heap.terms.get(body).uses_bound() || heap.terms.get(inner).uses_bound();
            let local = if used {
                level = level.max(heap.level(dom));
                let local = heap.local(level, dom)?;
                level = level.checked_add(1).ok_or(Fail::Nodes)?;
                local
            } else {
                Val::NONE
            };
            heap.bind_pair(&mut scope, &mut frame, local)?;
            recorder.track_step(ty, local);
            (left, right) = (body, inner);
        }
        Ok(Outcome::Tail(
            host.eval(left, &scope)?,
            host.eval(right, &frame)?,
        ))
    })();
    let completed = matches!(result, Ok(Outcome::Decided(true)))
        || matches!(result, Ok(Outcome::Tail(first, second)) if first == second);
    let (heap, _, _, (_, _, current)) = host.parts();
    if completed && can_record {
        if !recorder.staged.is_empty() {
            if matched.is_some() && generation == current {
                generation = heap.warm_binders.evictions;
            }
            heap.settle(
                &recorder.staged,
                recorder.far_run.as_ref(),
                left,
                matched,
                generation,
            );
        } else if matched.is_some() {
            heap.warm_binders.last_outer = matched;
        }
    }
    heap.truncate_vars(start);
    result
}

#[cfg(test)]
#[path = "binder_cache_test.rs"]
mod binder_cache_test;
