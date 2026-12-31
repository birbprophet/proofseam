mod arg_probe;
mod binder_cache;
mod look;
mod memo;
mod nat_offset;
mod unit_inductive;

use alloc::vec::Vec;
use arg_probe::ArgProbe;
use binder_cache::Outcome;

use super::constant::{Kind, Proof, Traits};
use super::fail::{Code, Fail, Res};
use super::state::{Core, FrameDepth, Mode, Side};
use super::table::index;
use super::tally::{Event, hit};
use super::value::{
    Cell, EtaEnv, Heap, Scope, Val, failed_key, pair_key as key, run_eta, run_partial_eta,
};
use super::words::Word;
use crate::level::NameId;
use crate::nat::Nat;

#[derive(Clone, Copy)]
pub(super) struct Look {
    name: NameId,
    levels: u32,
    kind: Kind,
    proof: Proof,
}

pub(super) const ALIGN_BUDGET: u64 = 1 << 12;
const SAME_BUDGET: u64 = 1 << 20;
const HEAVY_STEPS: u64 = ALIGN_BUDGET >> 1;
const REFUTED: u64 = 0;
const HEAVY: u64 = 1;
const LEAST_BUDGET: u64 = 1 << 8;
const MOST_WASTED: u64 = 1 << 23;
pub(super) const NATIVE_BUDGET: u64 = 1 << 16;
const SUM_BUDGET: u64 = 1 << 12;
const SUM_UNFOLDS: u32 = 4;

const NAMELESS: NameId = NameId(u32::MAX);

#[derive(Clone, Copy)]
enum Step {
    Binders(Val, Val),
    Decided(bool),
    Stuck(Val, Val),
}

const ETA_REVERSE: u32 = 1;
const ETA_DEPTH_CHARGED: u32 = 2;
const ETA_PAST_SHIFT: u32 = 2;
const ETA_PAST_MAX: u32 = u32::MAX >> ETA_PAST_SHIFT;

#[derive(Clone, Copy)]
struct EtaRetry {
    left: Val,
    right: Val,
    state: u32,
}

impl EtaRetry {
    const fn new(left: Val, right: Val, past: u32, reverse: bool) -> Self {
        Self {
            left,
            right,
            state: (past << ETA_PAST_SHIFT) | if reverse { ETA_REVERSE } else { 0 },
        }
    }

    const fn past(self) -> u32 {
        self.state >> ETA_PAST_SHIFT
    }

    const fn reverse(self) -> bool {
        self.state & ETA_REVERSE != 0
    }

    const fn depth_charged(self) -> bool {
        self.state & ETA_DEPTH_CHARGED != 0
    }

    const fn with_past(self, past: u32) -> Self {
        Self {
            state: (past << ETA_PAST_SHIFT) | (self.state & ETA_REVERSE),
            ..self
        }
    }

    const fn with_depth_charged(self, charged: bool) -> Self {
        Self {
            state: (self.state & !ETA_DEPTH_CHARGED) | if charged { ETA_DEPTH_CHARGED } else { 0 },
            ..self
        }
    }

    const fn reversed(self) -> Self {
        Self {
            state: self.state & !ETA_REVERSE & !ETA_DEPTH_CHARGED,
            ..self
        }
    }
}

struct EtaFrame {
    retry: EtaRetry,
    depth: (u32, u32),
    base: u32,
}

type ConvMemo = (Val, Val, u64);
type Next = (Outcome, Option<EtaRetry>);

#[derive(Clone, Copy)]
struct ConvProjFrame {
    a: Val,
    b: Val,
    start: u64,
}

struct ProjUnwind {
    stuck_a: Val,
    stuck_b: Val,
    ty_a: Option<(Val, Val)>,
    ty_b: Option<(Val, Val)>,
    last_prop: (Val, bool),
    last_unit: (Val, bool),
}

fn trim_seen_with(
    seen: &mut Vec<ConvMemo>,
    frames: &mut [EtaFrame],
    budget: usize,
    reserve: impl FnOnce(&mut Vec<ConvMemo>, usize) -> bool,
) {
    let keep = seen.len().min(budget);
    *seen = if keep > 0
        && let Some(kept) = seen.get(..keep)
    {
        let mut fresh = Vec::new();
        if reserve(&mut fresh, keep) && fresh.capacity() >= keep && fresh.capacity() <= budget {
            fresh.extend_from_slice(kept);
            fresh
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };
    let len = seen.len();
    let len_u32 = u32::try_from(len).unwrap_or(u32::MAX);
    for frame in frames.iter_mut().rev() {
        if index(frame.base) <= len {
            break;
        }
        frame.base = len_u32;
    }
}

#[cold]
#[inline(never)]
fn trim_seen(seen: &mut Vec<ConvMemo>, frames: &mut [EtaFrame], budget: usize) {
    trim_seen_with(seen, frames, budget, |buf, keep| {
        buf.try_reserve_exact(keep).is_ok()
    });
}

#[cfg(test)]
mod seen_probe {
    extern crate std;

    use core::cell::Cell;
    use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[derive(Clone, Copy, Default)]
    pub(super) struct SeenProbe {
        active: bool,
        pub(super) events: usize,
        pub(super) peak_cap: usize,
        target_outer: Option<usize>,
        pub(super) saw_target: bool,
        expected_max_nodes: Option<usize>,
        pub(super) budget_mismatch: bool,
    }

    static OBSERVING: AtomicUsize = AtomicUsize::new(0);

    std::thread_local! {
        static PROBE: Cell<SeenProbe> = const {
            Cell::new(SeenProbe {
                active: false,
                events: 0,
                peak_cap: 0,
                target_outer: None,
                saw_target: false,
                expected_max_nodes: None,
                budget_mismatch: false,
            })
        };
    }

    struct Guard(SeenProbe);

    impl Drop for Guard {
        fn drop(&mut self) {
            PROBE.with(|cell| cell.set(self.0));
            OBSERVING.fetch_sub(1, Relaxed);
        }
    }

    pub(super) fn with<T>(
        expected_max_nodes: Option<usize>,
        target_outer: Option<usize>,
        f: impl FnOnce() -> T,
    ) -> (T, SeenProbe) {
        let previous = PROBE.with(|cell| {
            cell.replace(SeenProbe {
                active: true,
                events: 0,
                peak_cap: 0,
                target_outer,
                saw_target: false,
                expected_max_nodes,
                budget_mismatch: false,
            })
        });
        OBSERVING.fetch_add(1, Relaxed);
        let guard = Guard(previous);
        let out = f();
        let stats = PROBE.with(Cell::get);
        drop(guard);
        (out, stats)
    }

    pub(super) fn is_active() -> bool {
        OBSERVING.load(Relaxed) != 0
    }

    #[cold]
    #[inline(never)]
    pub(super) fn violation(
        len: usize,
        cap: usize,
        budget: usize,
        max_nodes: u32,
        outer_eval_frames: usize,
    ) {
        assert!(
            len <= cap && cap <= budget,
            "seen len={len} cap={cap} budget={budget} max_nodes={max_nodes} outer_eval_frames={outer_eval_frames}",
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn record(outer_eval_frames: usize, len: usize, cap: usize, budget: usize) {
        PROBE.with(|cell| {
            let mut probe = cell.get();
            if !probe.active {
                return;
            }
            probe.events = probe.events.saturating_add(1);
            probe.peak_cap = probe.peak_cap.max(cap);
            if probe.target_outer == Some(outer_eval_frames) {
                probe.saw_target = true;
            }
            if len > cap
                || cap > budget
                || probe
                    .expected_max_nodes
                    .is_some_and(|max| budget != max.saturating_sub(outer_eval_frames))
            {
                probe.budget_mismatch = true;
            }
            cell.set(probe);
        });
    }
}

impl ProjUnwind {
    const fn new() -> Self {
        Self {
            stuck_a: Val::NONE,
            stuck_b: Val::NONE,
            ty_a: None,
            ty_b: None,
            last_prop: (Val::NONE, false),
            last_unit: (Val::NONE, false),
        }
    }
}

impl Core<'_> {
    pub(super) fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        if let Some(known) = self.known_pair(a, b) {
            return Ok(known);
        }
        let start = self.steps;
        let result = self.nested(|core, _| {
            let step = core.step(a, b)?;
            core.resolve(step)
        });
        self.finish_pair(a, b, start, result);
        result
    }

    fn decide(&mut self, a: Val, b: Val) -> Res<Option<Step>> {
        if a == b {
            return Ok(Some(Step::Decided(true)));
        }
        let equal = match (self.heap.cell(a), self.heap.cell(b)) {
            (Cell::Sort(left), Cell::Sort(right)) => self.levels_equal(left, right)?,
            (Cell::Nat(left), Cell::Nat(right)) => self.heap.nats_equal(left, right)?,
            (Cell::Str(left), Cell::Str(right)) | (Cell::Bytes(left), Cell::Bytes(right)) => {
                left == right
            }
            (Cell::Sort(_), Cell::Pi { .. } | Cell::PiOf(_))
            | (Cell::Pi { .. } | Cell::PiOf(_), Cell::Sort(_))
            | (Cell::Erased, _)
            | (_, Cell::Erased) => false,
            (Cell::Pi { .. } | Cell::PiOf(_), Cell::Pi { .. } | Cell::PiOf(_))
            | (Cell::Lam { .. }, Cell::Lam { .. }) => return Ok(Some(Step::Binders(a, b))),
            _ => return Ok(None),
        };
        Ok(Some(Step::Decided(equal)))
    }

    fn push_eta_frame(
        &mut self,
        frames: &mut Vec<EtaFrame>,
        retry: EtaRetry,
        depth: (u32, u32),
        base: usize,
    ) -> Res<()> {
        let base = u32::try_from(base).map_err(|_| Fail::Nodes)?;
        if retry.past() > 0 {
            let metered = self.meter_frames();
            let remaining = if metered {
                if self.depth >= self.limits.max_depth {
                    return Err(Code::DEPTH);
                }
                index(self.limits.max_depth).saturating_sub(index(self.depth))
            } else {
                let logical = self.depth.saturating_add(self.elided_depth);
                if logical >= self.limits.max_depth {
                    return self.push_frame(
                        frames,
                        EtaFrame {
                            retry: retry.with_depth_charged(false),
                            depth,
                            base,
                        },
                        FrameDepth::Root,
                    );
                }
                let depth_rem = index(self.limits.max_depth).saturating_sub(index(logical));
                let node_rem = index(self.limits.max_nodes).saturating_sub(self.outer_eval_frames);
                depth_rem.saturating_add(node_rem)
            };
            let grow = frames.len().max(1).min(remaining);
            if grow == 0
                || (frames.len() == frames.capacity() && frames.try_reserve_exact(grow).is_err())
            {
                return Err(Fail::Nodes.into());
            }
            if metered {
                self.depth = self.depth.wrapping_add(1);
            } else {
                self.elided_depth = self.elided_depth.checked_add(1).ok_or(Fail::Nodes)?;
            }
            frames.push(EtaFrame {
                retry: retry.with_depth_charged(true),
                depth,
                base,
            });
            return Ok(());
        }
        self.push_frame(
            frames,
            EtaFrame {
                retry: retry.with_depth_charged(false),
                depth,
                base,
            },
            FrameDepth::Root,
        )
    }

    fn pop_eta_frame(&mut self, frames: &mut Vec<EtaFrame>) -> Option<EtaFrame> {
        if frames.last()?.retry.depth_charged() {
            frames.pop()
        } else {
            self.pop_frame(frames, FrameDepth::Root)
        }
    }

    fn resolve(&mut self, step: Step) -> Res<bool> {
        let depth = (self.depth, self.elided_depth);
        match step {
            Step::Decided(result) => Ok(result),
            Step::Binders(a, b) => match self.binders(a, b) {
                Ok(Outcome::Decided(result)) => Ok(result),
                Err(error) => Err(error),
                Ok(Outcome::Tail(a, b)) => self.resolve_tail(a, b, None, depth),
            },
            Step::Stuck(a, b) => match self.late(a, b) {
                Ok((Outcome::Decided(result), _)) => Ok(result),
                Err(error) => Err(error),
                Ok((Outcome::Tail(a, b), retry)) => self.resolve_tail(a, b, retry, depth),
            },
        }
    }

    #[inline(never)]
    fn resolve_tail(
        &mut self,
        a: Val,
        b: Val,
        retry: Option<EtaRetry>,
        depth: (u32, u32),
    ) -> Res<bool> {
        const MAX_MEMO: usize = 4096;
        let mut seen = Vec::new();
        let mut frames = Vec::new();
        let mut outcome: Res<Next> = Ok((Outcome::Tail(a, b), retry));
        loop {
            let result = match outcome {
                Ok((Outcome::Decided(result), _)) => Ok(result),
                Err(error) => Err(error),
                Ok((Outcome::Tail(a, b), retry)) => {
                    let field = retry.is_some();
                    if let Some(retry) = retry {
                        if retry.past() == 0
                            && let Some(known) = self.known_pair(a, b)
                        {
                            outcome = if known {
                                Ok((Outcome::Decided(true), None))
                            } else {
                                self.retry_eta(retry)
                            };
                            continue;
                        }
                        if let Err(error) = self.push_eta_frame(
                            &mut frames,
                            retry,
                            (self.depth, self.elided_depth),
                            seen.len(),
                        ) {
                            outcome = Err(error);
                            continue;
                        }
                        let budget =
                            index(self.limits.max_nodes).saturating_sub(self.outer_eval_frames);
                        if seen.capacity() > budget {
                            trim_seen(&mut seen, &mut frames, budget);
                        }
                        #[cfg(test)]
                        {
                            if seen.len() > seen.capacity() || seen.capacity() > budget {
                                seen_probe::violation(
                                    seen.len(),
                                    seen.capacity(),
                                    budget,
                                    self.limits.max_nodes,
                                    self.outer_eval_frames,
                                );
                            }
                            if seen_probe::is_active() {
                                seen_probe::record(
                                    self.outer_eval_frames,
                                    seen.len(),
                                    seen.capacity(),
                                    budget,
                                );
                            }
                        }
                    }
                    let base = frames
                        .last()
                        .map_or(0, |frame| index(frame.base).saturating_add(1));
                    let memo =
                        field || self.speculating || seen.len().saturating_sub(base) < MAX_MEMO;
                    outcome = self
                        .tail_step(a, b, field, memo, &mut seen, &mut frames)
                        .and_then(|next| self.advance(next));
                    continue;
                }
            };
            let Some(frame) = self.pop_eta_frame(&mut frames) else {
                (self.depth, self.elided_depth) = depth;
                self.finish_chain(&mut seen, 0, MAX_MEMO, result);
                return result;
            };
            (self.depth, self.elided_depth) = frame.depth;
            self.finish_chain(&mut seen, index(frame.base), MAX_MEMO + 1, result);
            outcome = match result {
                Ok(true) if frame.retry.past() > 0 => self.eta_field(frame.retry),
                Ok(false) => self.retry_eta(frame.retry),
                other => other.map(|equal| (Outcome::Decided(equal), None)),
            };
        }
    }

    fn finish_chain(
        &mut self,
        seen: &mut Vec<ConvMemo>,
        base: usize,
        limit: usize,
        result: Res<bool>,
    ) {
        let base = base.min(seen.len());
        if result.is_ok() {
            seen.truncate(base.saturating_add(limit));
        }
        for (a, b, start) in seen.drain(base..).rev() {
            self.finish_pair(a, b, start, result);
        }
    }

    fn advance(&mut self, step: Step) -> Res<Next> {
        match step {
            Step::Decided(result) => Ok((Outcome::Decided(result), None)),
            Step::Binders(a, b) => self.binders(a, b).map(|next| (next, None)),
            Step::Stuck(a, b) => self.late(a, b),
        }
    }

    fn tail_step(
        &mut self,
        a: Val,
        b: Val,
        field: bool,
        memo: bool,
        seen: &mut Vec<ConvMemo>,
        frames: &mut [EtaFrame],
    ) -> Res<Step> {
        if let Some(known) = self.known_pair(a, b) {
            return Ok(Step::Decided(known));
        }
        if !(field
            && frames
                .last()
                .is_some_and(|frame| frame.retry.depth_charged()))
        {
            if self.speculating || (field && self.meter_frames()) {
                self.enter()?;
            } else {
                self.elided_depth = self.elided_depth.saturating_add(1);
            }
        }
        let budget = index(self.limits.max_nodes).saturating_sub(self.outer_eval_frames);
        if seen.capacity() > budget {
            trim_seen(seen, frames, budget);
        }
        if self.caches.enabled(4) && memo && seen.len() < budget {
            if seen.len() == seen.capacity() {
                let grow = seen.len().max(1).min(budget.saturating_sub(seen.len()));
                if grow > 0 && seen.try_reserve_exact(grow).is_ok() && seen.capacity() > budget {
                    trim_seen(seen, frames, budget);
                }
            }
            if seen.len() < seen.capacity() && seen.capacity() <= budget {
                seen.push((a, b, self.steps));
            }
        }
        #[cfg(test)]
        {
            if seen.len() > seen.capacity() || seen.capacity() > budget {
                seen_probe::violation(
                    seen.len(),
                    seen.capacity(),
                    budget,
                    self.limits.max_nodes,
                    self.outer_eval_frames,
                );
            }
            if seen_probe::is_active() {
                seen_probe::record(self.outer_eval_frames, seen.len(), seen.capacity(), budget);
            }
        }
        self.step(a, b)
    }

    fn binders(&mut self, a: Val, b: Val) -> Res<Outcome> {
        self.tick()?;
        let (
            Cell::Lam { term: left, .. } | Cell::Pi { term: left, .. },
            Cell::Lam { term: right, .. } | Cell::Pi { term: right, .. },
        ) = (self.heap.cell(a), self.heap.cell(b))
        else {
            return self.binders_slow(a, b);
        };
        binder_cache::run(self, a, b, left, right)
    }

    #[inline(never)]
    fn binders_slow(&mut self, a: Val, b: Val) -> Res<Outcome> {
        let (dom, exp) = (self.domain(a)?, self.domain(b)?);
        if !self.conv(dom, exp)? {
            return Ok(Outcome::Decided(false));
        }
        let local = self.open_with(&[a, b], dom)?;
        let (first, second) = (self.codomain(a, local)?, self.codomain(b, local)?);
        Ok(Outcome::Tail(first, second))
    }

    fn irrelevant(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        let left = self.look(a)?.proof;
        if left == Proof::Never || self.look(b)?.proof == Proof::Never {
            return Ok(None);
        }
        let ty = self.infer(a)?;
        if left == Proof::Maybe && !self.is_prop(ty)? {
            return Ok(None);
        }
        let other = self.infer(b)?;
        self.conv(ty, other).map(Some)
    }

    fn shortcut(
        &mut self,
        mut budget: u64,
        f: impl FnOnce(&mut Self) -> Res<bool>,
    ) -> Res<Option<bool>> {
        if self.wasted > MOST_WASTED {
            budget = budget.min(LEAST_BUDGET);
        }
        let (start, result) = (self.steps, self.attempt(budget, f)?);
        if result.is_none() && self.ceiling == self.limits.max_steps {
            self.wasted = self.wasted.saturating_add(self.steps.wrapping_sub(start));
        }
        Ok(result)
    }

    fn aligned(&mut self, a: Val, b: Val) -> Res<bool> {
        if self.caches.conv.get(failed_key(a, b)).is_some() {
            return Ok(false);
        }
        let (first, second) = (self.heap.head(a), self.heap.head(b));
        let result = match (self.heap.cell(first), self.heap.cell(second)) {
            (
                Cell::Const { name, levels },
                Cell::Const {
                    name: other,
                    levels: others,
                },
            ) if name == other && a != first && b != second => {
                if !self.lists_equal(levels, others)? {
                    return Ok(false);
                }
                self.shortcut(ALIGN_BUDGET, |core| core.spines(a, b, name))?
            }
            (
                Cell::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => self.shortcut(ALIGN_BUDGET, |core| {
                Ok(core.conv(value, inner)? && core.spines(a, b, NAMELESS)?)
            })?,
            _ => return Ok(false),
        };
        if result != Some(true) {
            hit(Event::ConvAlignedFailed);
        }
        Ok(result.unwrap_or(false))
    }

    fn step(&mut self, a: Val, b: Val) -> Res<Step> {
        self.tick()?;
        hit(Event::ConvCompare);
        if let Some(result) = self.decide(a, b)? {
            hit(Event::ConvDecided);
            return Ok(result);
        }
        if self.look(a)?.proof == Proof::Always
            && let Some(result) = self.irrelevant(a, b)?
        {
            hit(Event::ConvProof);
            return Ok(Step::Decided(result));
        }
        if self.aligned(a, b)? {
            hit(Event::ConvAligned);
            return Ok(Step::Decided(true));
        }
        for (value, goal) in [(a, b), (b, a)] {
            if self.is_true(goal) && self.heap.level(value) == 0 {
                let value = self.whnf(value, Mode::Full)?;
                if self.is_true(value) {
                    return Ok(Step::Decided(true));
                }
            }
        }
        if let Some(result) = self.irrelevant(a, b)? {
            hit(Event::ConvProof);
            return Ok(Step::Decided(result));
        }
        let left = self.whnf(a, Mode::Cheap)?;
        let right = self.whnf(b, Mode::Cheap)?;
        if (left != a || right != b)
            && let Some(result) = self.decide(left, right)?
        {
            hit(Event::ConvCheap);
            return Ok(result);
        }
        let result = self.lazy_delta(left, right)?;
        if !matches!(result, Step::Stuck(..)) {
            hit(Event::ConvDelta);
        }
        Ok(result)
    }

    #[inline(never)]
    fn late(&mut self, left: Val, right: Val) -> Res<Next> {
        if self.congruent(left, right)? {
            hit(Event::ConvCongruent);
            return Ok((Outcome::Decided(true), None));
        }
        hit(Event::ConvLate);
        let next = self.whnf(left, Mode::Core)?;
        let other = self.whnf(right, Mode::Core)?;
        if next != left || other != right {
            return Ok((Outcome::Tail(next, other), None));
        }
        if self.eta(left, right)? || self.eta(right, left)? {
            return Ok((Outcome::Decided(true), None));
        }
        let next = EtaRetry::new(left, right, 0, true);
        if let Some(outcome) = self.struct_eta(left, right, next)? {
            return Ok(outcome);
        }
        self.retry_eta(next)
    }

    fn retry_eta(&mut self, next: EtaRetry) -> Res<Next> {
        if next.reverse()
            && let Some(outcome) = self.struct_eta(next.right, next.left, next.reversed())?
        {
            return Ok(outcome);
        }
        let equal = self.partial_eta(next.left, next.right)?
            || self.partial_eta(next.right, next.left)?
            || self.unit_eta(next.left, next.right)?;
        Ok((Outcome::Decided(equal), None))
    }

    fn unfold(&mut self, at: Val, look: &Look) -> Res<(Val, Look)> {
        let (Kind::Definition { value, .. } | Kind::Theorem { value }) = look.kind else {
            return Err(Fail::Invalid.into());
        };
        let known = self.caches.get(Side::Unfold, at);
        let result = if known == Val::NONE {
            let arity = self.arity(at);
            let result = self
                .nested(|core, base| {
                    core.spread(at)?;
                    let start = if let Kind::Definition { method, .. } = look.kind
                        && method != 0
                        && arity >= method
                    {
                        core.args
                            .truncate(base.saturating_add(arity.wrapping_sub(method)));
                        let prefix = core.heap.prefix(at, method)?;
                        core.method(prefix, look.name, look.levels, value)?
                    } else {
                        core.expand(look.name, look.levels, value, base, None)?
                            .value()
                    };
                    core.run(start, base, Mode::Cheap, None)
                })?
                .value();
            self.caches.set(Side::Unfold, at, result);
            result
        } else {
            known
        };
        Ok((result, self.look(result)?))
    }

    fn returns_with(&mut self, p: &mut ArgProbe, at: Val, lk: &Look, to: Val) -> Res<bool> {
        arg_probe::run(self, p, at, *lk, to, ALIGN_BUDGET, |c, v, l| {
            c.rank(l).is_some().then(|| c.unfold(v, l)).transpose()
        })
    }

    #[cfg(test)]
    pub(super) fn returns(&mut self, at: Val, look: &Look, goal: Val) -> Res<bool> {
        self.returns_with(&mut ArgProbe::new(), at, look, goal)
    }

    fn unfold_all(&mut self, at: Val, look: &Look, target: Val, other: &Look) -> Res<(Val, Look)> {
        let fixed = matches!(other.kind, Kind::Constructor(_) | Kind::Inductive(_))
            || matches!(
                self.heap.cell(target),
                Cell::Nat(_) | Cell::Sort(_) | Cell::Pi { .. } | Cell::PiOf(_)
            );
        if fixed {
            let next = self.whnf(at, Mode::Full)?;
            if next != at {
                return Ok((next, self.look(next)?));
            }
        }
        self.unfold(at, look)
    }

    fn projected(&mut self, at: Val) -> Res<Option<(Val, Look)>> {
        if !matches!(self.heap.cell(self.heap.head(at)), Cell::Proj { .. }) {
            return Ok(None);
        }
        let next = self.whnf(at, Mode::Core)?;
        (next != at)
            .then(|| self.look(next).map(|l| (next, l)))
            .transpose()
    }

    fn lazy_delta(&mut self, a: Val, b: Val) -> Res<Step> {
        let (mut a, mut b) = (a, b);
        let mut left = self.look(a)?;
        let mut right = self.look(b)?;
        let (mut heavy, mut probes) = ((false, false), (ArgProbe::new(), ArgProbe::new()));
        loop {
            self.tick()?;
            if let Some(result) = self.offset(a, &left, b, &right)? {
                return Ok(Step::Decided(result));
            }
            for (at, look, other, heavy) in
                [(a, &left, b, &mut heavy.0), (b, &right, a, &mut heavy.1)]
            {
                if *heavy {
                    continue;
                }
                match self.attempt(NATIVE_BUDGET, |core| core.native_try(at, look.kind))? {
                    Some(Some(value)) => return self.conv(value, other).map(Step::Decided),
                    Some(None) => {
                        if self.outgrows(at, look.kind, other)? {
                            return Ok(Step::Decided(false));
                        }
                    }
                    None => *heavy = true,
                }
            }
            if self.text_equal(a, b, &right)? || self.text_equal(b, a, &left)? {
                return Ok(Step::Decided(true));
            }
            let (first, second) = (self.rank(&left), self.rank(&right));
            if first.is_none() && second.is_none() {
                return Ok(Step::Stuck(a, b));
            }
            if first.is_none()
                && let Some(next) = self.projected(a)?
            {
                (a, left) = next;
            } else if second.is_none()
                && let Some(next) = self.projected(b)?
            {
                (b, right) = next;
            } else {
                if self.is(left.name, Word::Add)
                    && left.name == right.name
                    && let Some(result) = self.same_sum(a, b)?
                {
                    return Ok(Step::Decided(result));
                }
                if first == second
                    && left.name == right.name
                    && (first != Some(u64::MAX) || Self::compares_first(&left))
                    && self.same_head(a, b, &left, &right)?
                {
                    return Ok(Step::Decided(true));
                }
                let (old, other) = (a, b);
                let lone = first.is_none() || second.is_none();
                if !lone
                    && ((first < second && self.returns_with(&mut probes.0, a, &left, b)?)
                        || (second < first && self.returns_with(&mut probes.1, b, &right, a)?))
                {
                    return Ok(Step::Decided(true));
                }
                let turns = if heavy.0 != heavy.1 && !lone {
                    (heavy.1, heavy.0)
                } else {
                    (first >= second, second >= first)
                };
                if turns.0 {
                    if heavy.0
                        && let Some(value) = self.native_try(a, left.kind)?
                    {
                        return self.conv(value, b).map(Step::Decided);
                    }
                    (a, left) = if lone {
                        self.unfold_all(a, &left, b, &right)?
                    } else {
                        self.unfold(a, &left)?
                    };
                    heavy.0 = false;
                }
                if turns.1 {
                    if heavy.1
                        && let Some(value) = self.native_try(other, right.kind)?
                    {
                        return self.conv(a, value).map(Step::Decided);
                    }
                    (b, right) = if lone {
                        self.unfold_all(other, &right, old, &left)?
                    } else {
                        self.unfold(other, &right)?
                    };
                    heavy.1 = false;
                }
            }
            if let Some(result) = self.decide(a, b)? {
                return Ok(result);
            }
        }
    }

    fn same_sum(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        if !self.certified(Word::Add) {
            return Ok(None);
        }
        let equal = self.attempt(SUM_BUDGET, |core| {
            let (left, first) = core.addends(a)?;
            let (right, second) = core.addends(b)?;
            if first != second {
                return Ok((left == right).then_some(false));
            }
            if first.is_zero() {
                return Ok(None);
            }
            Ok(core.conv(left, right)?.then_some(true))
        })?;
        Ok(equal.flatten())
    }

    fn addends(&mut self, at: Val) -> Res<(Val, Nat)> {
        let mut total = Nat::ZERO;
        let mut base = at;
        let (mut next, mut opened) = (at, 0_u32);
        while opened < SUM_UNFOLDS {
            self.tick()?;
            let look = self.look(next)?;
            if self.is(look.name, Word::Add)
                && let &[right, left] = self.heap.args(next)
            {
                if self.heap.level(right) != 0 {
                    break;
                }
                let Some(value) = self.eval_nat(right)? else {
                    break;
                };
                total = total.add(&value);
                (base, next, opened) = (left, left, 0);
                continue;
            }
            match look.kind {
                Kind::Definition { rank, method, .. } if rank == u64::MAX || method != 0 => {
                    (next, _) = self.unfold(next, &look)?;
                    opened = opened.saturating_add(1);
                }
                _ => break,
            }
        }
        Ok((base, total))
    }

    fn same_head(&mut self, a: Val, b: Val, left: &Look, right: &Look) -> Res<bool> {
        if !self.lists_equal(left.levels, right.levels)? {
            return Ok(false);
        }
        let failed = failed_key(a, b);
        if self.caches.conv.get(failed) == Some(REFUTED) {
            return Ok(false);
        }
        hit(Event::SameHead);
        let equal = self.shortcut(SAME_BUDGET, |core| core.spines(a, b, left.name))?;
        if equal != Some(true) {
            hit(Event::SameHeadFailed);
        }
        if equal == Some(false) {
            self.caches.conv.set(failed, REFUTED);
        }
        Ok(equal == Some(true))
    }

    fn spines(&mut self, a: Val, b: Val, name: NameId) -> Res<bool> {
        let count = self.arity(a);
        if a == b || count != self.arity(b) {
            return Ok(a == b);
        }
        self.walk(count)?;
        let skip = self.constant(name).map_or(0, |c| c.skip);
        let (mut left, mut right, mut peeled) = (a, b, Vec::new());
        while left != right
            && let Cell::AppStep { prev: l, arg, .. } = self.heap.cell(left)
            && let Cell::AppStep { prev, arg: y, .. } = self.heap.cell(right)
        {
            if l == prev && peeled.is_empty() {
                return self.agrees(skip, count.saturating_sub(1), arg, y);
            }
            peeled.push((arg, y));
            (left, right) = (l, prev);
        }
        let rest = count.saturating_sub(peeled.len());
        for (past, at) in (0..rest).rev().zip(0..).filter(|_| left != right) {
            let x = self.heap.app_arg(left, past).ok_or(Fail::Invalid)?;
            let y = self.heap.app_arg(right, past).ok_or(Fail::Invalid)?;
            if !self.agrees(skip, at, x, y)? {
                return Ok(false);
            }
        }
        for (at, &(x, y)) in (rest..count).zip(peeled.iter().rev()) {
            if !self.agrees(skip, at, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn agrees(&mut self, skip: u64, at: usize, left: Val, right: Val) -> Res<bool> {
        let bit = u32::try_from(at).ok().and_then(|at| skip.checked_shr(at));
        Ok(bit.is_some_and(|bit| bit & 1 != 0) || left == right || self.conv(left, right)?)
    }

    fn congruent(&mut self, a: Val, b: Val) -> Res<bool> {
        let (left, right) = (self.heap.head(a), self.heap.head(b));
        match (self.heap.cell(left), self.heap.cell(right)) {
            (
                Cell::Const { name, levels },
                Cell::Const {
                    name: other,
                    levels: others,
                },
            ) if name == other => Ok(self.lists_equal(levels, others)? && self.spines(a, b, name)?),
            (
                Cell::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => {
                if self.meter_frames() {
                    Ok(self.conv(value, inner)? && self.spines(a, b, NAMELESS)?)
                } else {
                    self.congruent_proj(a, b, value, inner)
                }
            }
            (Cell::Local { .. }, Cell::Local { .. }) => {
                Ok(left == right && self.spines(a, b, NAMELESS)?)
            }
            _ => Ok(false),
        }
    }

    fn proj_type_step(&mut self, state: &mut Option<(Val, Val)>, at: Val) -> Res<Val> {
        let found = if let Some((prev, prev_ty)) = *state
            && let Cell::Proj { name, idx, value } = self.heap.cell(at)
            && value == prev
        {
            self.projected_type(name, idx, value, prev_ty)?
        } else {
            self.infer(at)?
        };
        *state = Some((at, found));
        Ok(found)
    }

    fn retry_proj_frame(&mut self, state: &mut ProjUnwind, a: Val, b: Val) -> Res<bool> {
        let bare_a = match self.heap.cell(a) {
            Cell::Proj { value, .. } => Some(value),
            _ => None,
        };
        let bare_b = match self.heap.cell(b) {
            Cell::Proj { value, .. } => Some(value),
            _ => None,
        };
        let next_a = if let Some(inner) = bare_a
            && inner == state.stuck_a
        {
            a
        } else {
            self.whnf(a, Mode::Core)?
        };
        let next_b = if let Some(inner) = bare_b
            && inner == state.stuck_b
        {
            b
        } else {
            self.whnf(b, Mode::Core)?
        };
        if next_a != a || next_b != b {
            state.stuck_a = Val::NONE;
            state.stuck_b = Val::NONE;
            state.ty_a = None;
            state.ty_b = None;
            return self.conv(next_a, next_b);
        }
        if bare_a.is_some() {
            state.stuck_a = a;
        }
        if bare_b.is_some() {
            state.stuck_b = b;
        }
        let ta = self.proj_type_step(&mut state.ty_a, a)?;
        let is_prop = if state.last_prop.0 == ta {
            state.last_prop.1
        } else {
            let p = self.is_prop(ta)?;
            state.last_prop = (ta, p);
            p
        };
        if is_prop {
            let tb = self.proj_type_step(&mut state.ty_b, b)?;
            return self.conv(ta, tb);
        }
        let is_unit = if state.last_unit.0 == ta {
            state.last_unit.1
        } else {
            let u = self.unit_like(ta)?;
            state.last_unit = (ta, u);
            u
        };
        if is_unit {
            let tb = self.proj_type_step(&mut state.ty_b, b)?;
            return self.conv(ta, tb);
        }
        Ok(false)
    }

    fn congruent_proj(&mut self, a: Val, b: Val, mut cur_a: Val, mut cur_b: Val) -> Res<bool> {
        let mut frames = Vec::new();
        let result = (|| {
            self.push_child_frame(&mut frames, ConvProjFrame { a, b, start: 0 }, false)?;
            let mut ok = loop {
                if let Some(known) = self.known_pair(cur_a, cur_b) {
                    break known;
                }
                let (left, right) = (self.heap.head(cur_a), self.heap.head(cur_b));
                let (
                    Cell::Proj {
                        name,
                        idx,
                        value: next_a,
                    },
                    Cell::Proj {
                        name: other,
                        idx: at,
                        value: next_b,
                    },
                ) = (self.heap.cell(left), self.heap.cell(right))
                else {
                    break self.conv(cur_a, cur_b)?;
                };
                if name != other || idx != at {
                    break self.conv(cur_a, cur_b)?;
                }
                let start = self.steps;
                self.push_child_frame(
                    &mut frames,
                    ConvProjFrame {
                        a: cur_a,
                        b: cur_b,
                        start,
                    },
                    false,
                )?;
                self.tick()?;
                hit(Event::ConvCompare);
                cur_a = next_a;
                cur_b = next_b;
            };
            let mut state = ProjUnwind::new();
            while let Some(frame) = frames.last().copied() {
                if ok {
                    ok = self.spines(frame.a, frame.b, NAMELESS)?;
                }
                if frames.len() > 1 {
                    if !ok {
                        ok = self.retry_proj_frame(&mut state, frame.a, frame.b)?;
                    }
                    self.finish_pair(frame.a, frame.b, frame.start, Ok(ok));
                }
                let _ = self.pop_child_frame(&mut frames, false);
            }
            Ok(ok)
        })();
        self.drop_child_frames(&mut frames, false);
        result
    }

    fn offset(&mut self, a: Val, left: &Look, b: Val, right: &Look) -> Res<Option<bool>> {
        let counts = |look: &Look| {
            look.name == NAMELESS
                || self.is(look.name, Word::Succ)
                || self.is(look.name, Word::Zero)
        };
        if !self.certified(Word::Nat) || !counts(left) || !counts(right) {
            return Ok(None);
        }
        nat_offset::run(self, a, b)
    }

    fn text_equal(&mut self, literal: Val, other: Val, look: &Look) -> Res<bool> {
        if !self.is(look.name, Word::OfList) || !matches!(self.heap.cell(literal), Cell::Str(_)) {
            return Ok(false);
        }
        let text = self.literal_form(literal)?;
        self.spines(text, other, look.name)
    }

    fn eta(&mut self, a: Val, b: Val) -> Res<bool> {
        run_eta(self, a, b)
    }

    fn eta_field(&mut self, retry: EtaRetry) -> Res<Next> {
        let (a, b) = if retry.reverse() {
            (retry.left, retry.right)
        } else {
            (retry.right, retry.left)
        };
        let ctor = self.as_ctor(a).ok_or(Fail::Invalid)?;
        let total = ctor.params.saturating_add(ctor.fields);
        let past = retry.past().checked_sub(1).ok_or(Fail::Invalid)?;
        let idx = ctor
            .fields
            .checked_sub(1)
            .and_then(|last| last.checked_sub(index(past)))
            .ok_or(Fail::Invalid)?;
        let idx = u32::try_from(idx).map_err(|_| Fail::Invalid)?;
        let arg = self
            .heap
            .app_field(a, total, index(past))
            .ok_or(Fail::Invalid)?;
        let field = self.projection(ctor.induct, idx, b)?;
        Ok((Outcome::Tail(arg, field), Some(retry.with_past(past))))
    }

    fn struct_eta(&mut self, a: Val, b: Val, retry: EtaRetry) -> Res<Option<Next>> {
        let Some(ctor) = self.as_ctor(a) else {
            return Ok(None);
        };
        if !self
            .inductive(ctor.induct)
            .is_some_and(|i| i.traits.has(Traits::ETA))
        {
            return Ok(None);
        }
        let total = self.arity(a);
        self.walk(total)?;
        if total != ctor.params.saturating_add(ctor.fields) {
            return Ok(None);
        }
        let ty = self.infer(a)?;
        let other = self.infer(b)?;
        if !self.conv(ty, other)? {
            return Ok(None);
        }
        if ctor.fields == 0 {
            return Ok(Some((Outcome::Decided(true), None)));
        }
        let past = ctor.fields.saturating_sub(1);
        let past_u32 = u32::try_from(past)
            .ok()
            .filter(|&p| p <= ETA_PAST_MAX)
            .ok_or(Fail::Invalid)?;
        let arg = self.heap.app_field(a, total, past).ok_or(Fail::Invalid)?;
        let field = self.projection(ctor.induct, 0, b)?;
        Ok(Some((
            Outcome::Tail(arg, field),
            Some(retry.with_past(past_u32)),
        )))
    }

    fn partial_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        if !self.v320 {
            return Ok(false);
        }
        let Some((name, _)) = self.head_const(a) else {
            return Ok(false);
        };
        let wanted = match self.constant(name).map(|c| c.kind) {
            Some(Kind::Constructor(ctor))
                if self
                    .inductive(ctor.induct)
                    .is_some_and(|i| i.traits.has(Traits::ETA)) =>
            {
                ctor.params.saturating_add(ctor.fields)
            }
            Some(Kind::Recursor(at)) => {
                let rec = self.recursor(at).ok_or(Fail::Invalid)?;
                if !(rec.eta || rec.k) || rec.rules.is_empty() {
                    return Ok(false);
                }
                rec.major.saturating_add(1)
            }
            _ => return Ok(false),
        };
        run_partial_eta(self, a, b, wanted)
    }

    fn unit_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        let ty = self.infer(a)?;
        if !self.unit_like(ty)? {
            return Ok(false);
        }
        let other = self.infer(b)?;
        self.conv(ty, other)
    }

    fn unit_like(&mut self, ty: Val) -> Res<bool> {
        let known = self.caches.get(Side::Unit, ty);
        if known != Val::NONE {
            return Ok(known == Val(2));
        }
        let value = self.nested(|core, _| core.unit_step(ty))?;
        self.caches
            .set(Side::Unit, ty, Val(if value { 2 } else { 1 }));
        Ok(value)
    }

    fn unit_step(&mut self, mut cur: Val) -> Res<bool> {
        const MAX_MEMO: usize = 4096;
        let mut seen = Vec::new();
        let value = loop {
            self.tick()?;
            let at = self.whnf(cur, Mode::Full)?;
            if !self.v320 || !matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
                break self.unit_inductive(at)?;
            }
            let domain = self.domain(at)?;
            let local = self.open_with(&[at], domain)?;
            cur = self.codomain(at, local)?;
            let known = self.caches.get(Side::Unit, cur);
            if known != Val::NONE {
                break known == Val(2);
            }
            if self.caches.enabled(6) && seen.len() < MAX_MEMO {
                seen.push(cur);
            }
        };
        for inner in seen.into_iter().rev() {
            self.caches
                .set(Side::Unit, inner, Val(if value { 2 } else { 1 }));
        }
        Ok(value)
    }
}

impl nat_offset::Host for Core<'_> {
    fn zero(&self, at: Val) -> bool {
        self.nat_literal(at)
            .map_or_else(|| self.is_word(at, Word::Zero), Nat::is_zero)
    }
    fn nat_literal(&self, at: Val) -> Option<&Nat> {
        Self::nat_literal(self, at)
    }
    fn succ_arg(&self, at: Val) -> Option<Val> {
        Self::succ_arg(self, at)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn nat_value(&mut self, value: Nat) -> Res<Val> {
        Self::nat_value(self, value)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
}

impl arg_probe::Host for Core<'_> {
    fn parts(&self) -> (&Heap<'_>, u64) {
        (&self.heap, self.ceiling.saturating_sub(self.steps))
    }
    fn spend(&mut self, cost: u64) -> Res<()> {
        Self::spend(self, cost)
    }
    fn attempt(&mut self, b: u64, f: impl FnOnce(&mut Self) -> Res<bool>) -> Res<Option<bool>> {
        Self::attempt(self, b, f)
    }
}

impl<'a> binder_cache::Host<'a> for Core<'a> {
    fn parts(
        &mut self,
    ) -> (
        &mut Heap<'a>,
        &super::recall::Fixed,
        (&super::table::Memo, &super::table::Memo),
        (bool, bool, u64),
    ) {
        let c = &self.caches;
        let mode = (c.enabled(4), c.pending.is_none(), c.recall.evictions);
        (&mut self.heap, &self.fixed, (&c.rooted, &c.conv), mode)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn eval(&mut self, term: super::term::TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
}

impl<'a> EtaEnv<'a> for Core<'a> {
    fn heap(&self) -> &Heap<'a> {
        &self.heap
    }
    fn heap_mut(&mut self) -> &mut Heap<'a> {
        &mut self.heap
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn pay(&mut self, count: usize) -> Res<()> {
        Self::pay(self, count)
    }
    fn infer(&mut self, at: Val) -> Res<Val> {
        Self::infer(self, at)
    }
    fn as_pi(&mut self, at: Val) -> Res<Option<Val>> {
        Self::as_pi(self, at)
    }
    fn eval(&mut self, term: super::term::TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn domain(&mut self, at: Val) -> Res<Val> {
        Self::domain(self, at)
    }
    fn codomain(&mut self, at: Val, value: Val) -> Res<Val> {
        Self::codomain(self, at, value)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
    fn applied(&mut self, target: Val, arg: Val) -> Res<Val> {
        Self::applied(self, target, arg)
    }
}

#[cfg(test)]
mod app_step_dag_test;
#[cfg(test)]
mod conv_dag_test;
#[cfg(test)]
mod conv_eta_test;
#[cfg(test)]
mod conv_lazy_delta_test;
#[cfg(test)]
mod conv_nat_offset_test;
#[cfg(test)]
mod conv_piof_test;
#[cfg(test)]
mod struct_eta_test;
#[cfg(test)]
mod unit_eta_test;
