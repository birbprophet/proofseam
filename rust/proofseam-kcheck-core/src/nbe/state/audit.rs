use alloc::vec::Vec;
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::super::constant::{Form, Kind};
use super::super::fail::Res;
use super::super::machine::{Next, Pick};
use super::super::recall::{Fixed, QuoteMap, WarmBinders};
use super::super::term::{Node, TermId};
use super::super::value::{Scope, Val};
#[cfg(test)]
use super::FLAG_KEEN;
use super::{Caches, Core, FLAG_SHADOW, QUOTE_MAP_LIMIT, Switches};
use crate::level::{LevelId, NameId};
use crate::limits::{DEFAULT_MAX_DEPTH, Limits};

const AUDIT_STEPS: u64 = 1 << 16;
const AUDIT_CEILING: u64 = 1 << 40;
const AUDIT_DEPTH: u32 = DEFAULT_MAX_DEPTH;
const DENSE: u64 = 1 << 10;

static STRIDE: AtomicU64 = AtomicU64::new(97);

#[derive(Debug)]
struct Meter {
    hits: AtomicU64,
    held: AtomicU64,
    open: AtomicU64,
}

impl Meter {
    const fn new() -> Self {
        Self {
            hits: AtomicU64::new(0),
            held: AtomicU64::new(0),
            open: AtomicU64::new(0),
        }
    }
}

macro_rules! sites {
    ($($name:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum Site { $($name),* }

        const ALL: &[(Site, &str)] = &[$((Site::$name, $text)),*];

        fn meter(site: Site) -> &'static Meter {
            match site {
                $(Site::$name => {
                    static METER: Meter = Meter::new();
                    &METER
                })*
            }
        }
    };
}

sites! {
    RecallValue = "recall value",
    RecallType = "recall type",
    Sights = "checked site cache",
    Ranked = "level memo",
    InnerBody = "inner memo body",
    InnerFit = "inner memo fit",
    Goal = "goal memo",
    Inferred = "inferred value type",
    InferPi = "infer pi memo",
    Binder = "binder cache",
    Projection = "proj cache",
    CasesFn = "recursor-headed fusion",
    CtorFn = "constructor-headed fusion",
    ProjFn = "projection-bodied fusion",
    Body = "other binder fusion",
    Field = "constructor field fusion",
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Tally {
    pub name: &'static str,
    pub hits: u64,
    pub held: u64,
    pub open: u64,
}

pub fn totals() -> impl Iterator<Item = Tally> {
    ALL.iter().map(|&(site, name)| {
        let meter = meter(site);
        Tally {
            name,
            hits: meter.hits.load(Relaxed),
            held: meter.held.load(Relaxed),
            open: meter.open.load(Relaxed),
        }
    })
}

pub fn every(stride: u64) {
    STRIDE.store(stride.max(1), Relaxed);
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::nbe) enum Weight {
    Holds,
    Open,
    Broken,
}

impl Weight {
    fn of(found: Res<bool>) -> Self {
        match found {
            Ok(true) => Self::Holds,
            Err(code) if code.fail(0).exhausted() => Self::Open,
            Ok(false) | Err(_) => Self::Broken,
        }
    }
}

pub(in crate::nbe) enum Claim<'s> {
    Inferred(Val, Val),
    Value(TermId, &'s Scope, Val),
    Typed(TermId, &'s Scope, Val, Val),
    Body(TermId, &'s Scope),
    Fit((TermId, &'s Scope), (TermId, &'s Scope)),
    Goal(TermId, &'s Scope, Val),
    Sort(TermId, &'s Scope, LevelId),
    LevelEq(LevelId, LevelId, bool),
    LevelImax(LevelId, LevelId, LevelId),
    Pair((TermId, TermId), &'s (Scope, Scope), bool),
    Projection {
        name: NameId,
        idx: u32,
        subject: Val,
        ty: Val,
        found: Res<Val>,
    },
    Field(TermId, &'s Scope, Pick, Val),
    Fused {
        value: TermId,
        root: u32,
        base: usize,
        pick: Option<Pick>,
        args: &'s [Val],
        next: &'s Next,
    },
    Selected {
        at: Val,
        value: TermId,
        root: u32,
        head: Val,
    },
}

impl fmt::Debug for Claim<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inferred(at, ty) => write!(f, "{at:?} inferred as {ty:?}"),
            Self::Value(term, _, value) => write!(f, "{term:?} has value {value:?}"),
            Self::Typed(term, _, ty, value) => write!(f, "{term:?} has {value:?} of {ty:?}"),
            Self::Body(term, _) => write!(f, "{term:?} checks"),
            Self::Fit((term, _), (goal, _)) => write!(f, "{term:?} fits {goal:?}"),
            Self::Goal(term, _, goal) => write!(f, "{term:?} has type {goal:?}"),
            Self::Sort(term, _, level) => write!(f, "{term:?} lives in {level:?}"),
            Self::LevelEq(a, b, equal) => write!(f, "{a:?} = {b:?} is {equal}"),
            Self::LevelImax(a, b, out) => write!(f, "imax({a:?}, {b:?}) is {out:?}"),
            Self::Pair(pair, _, equal) => write!(f, "{pair:?} equal {equal}"),
            Self::Projection {
                name,
                idx,
                subject,
                found,
                ..
            } => write!(f, "{name:?}.{idx} of {subject:?} has type {found:?}"),
            Self::Field(term, _, pick, field) => write!(f, "{term:?} {pick:?} is {field:?}"),
            Self::Fused { value, args, .. } => write!(f, "{value:?} applied to {args:?}"),
            Self::Selected { at, head, .. } => write!(f, "{at:?} selects {head:?}"),
        }
    }
}

impl Core<'_> {
    pub(in crate::nbe) fn shadow(&self) -> Option<Self> {
        let max_depth = self.limits.max_depth.min(AUDIT_DEPTH);
        let depth = self.depth.checked_add(self.elided_depth)?;
        if depth > max_depth {
            return None;
        }
        let mut caches = Caches::new(Switches::NONE);
        if self.caches.pending.is_some() {
            caches.pending = Some(Vec::new());
        }
        let mut heap = self.heap.clone();
        heap.warm_binders = WarmBinders::default();
        let mut levels = self.levels.clone();
        levels.refuel(AUDIT_STEPS);
        Some(Self {
            wear: self.wear,
            heap,
            levels,
            caches,
            fixed: Fixed::default(),
            library: self.library,
            names: self.names,
            tables: self.tables,
            own: self.own.clone(),
            visible: self.visible,
            certified: self.certified,
            args: self.args.clone(),
            trail: Vec::new(),
            spine: self.spine.clone(),
            fault: self.fault,
            var_types: self.var_types.clone(),
            limits: Limits {
                max_steps: AUDIT_CEILING,
                max_depth,
                ..self.limits
            },
            v320: self.v320,
            steps: 0,
            ceiling: AUDIT_STEPS,
            speculating: true,
            wasted: 0,
            depth,
            elided_depth: 0,
            outer_eval_frames: self.outer_eval_frames,
            retreats: self.retreats,
            fresh_level: self.fresh_level,
            flags: self.flags | FLAG_SHADOW,
            list_buffer: Vec::new(),
            quote_map: QuoteMap::new(QUOTE_MAP_LIMIT),
            import_cache: QuoteMap::new(QUOTE_MAP_LIMIT),
            proj_pool: Vec::new(),
        })
    }

    fn due(&self, site: Site) -> bool {
        if self.flags & FLAG_SHADOW != 0 {
            return false;
        }
        #[cfg(test)]
        if self.flags & FLAG_KEEN != 0 {
            return true;
        }
        let at = meter(site).hits.fetch_add(1, Relaxed);
        at < DENSE || at.is_multiple_of(STRIDE.load(Relaxed))
    }

    #[cold]
    #[inline(never)]
    pub(in crate::nbe) fn audit(&self, site: Site, claim: &Claim<'_>) {
        if self.due(site) {
            self.judge(site, claim);
        }
    }

    #[cold]
    #[inline(never)]
    pub(in crate::nbe) fn audit_typed(
        &self,
        site: Site,
        term: TermId,
        scope: &Scope,
        ty: Val,
        value: Val,
    ) {
        self.audit(site, &Claim::Typed(term, scope, ty, value));
    }

    #[cold]
    #[inline(never)]
    pub(in crate::nbe) fn judge(&self, site: Site, claim: &Claim<'_>) {
        let found = self.weigh(claim);
        let meter = meter(site);
        let slot = if found == Weight::Holds {
            &meter.held
        } else {
            &meter.open
        };
        slot.fetch_add(1, Relaxed);
        assert!(
            found != Weight::Broken,
            "cache audit: {site:?} disagrees with uncached evaluation: {claim:?}"
        );
    }

    #[inline(never)]
    pub(in crate::nbe) fn weigh(&self, claim: &Claim<'_>) -> Weight {
        self.shadow()
            .map_or(Weight::Open, |mut shadow| Weight::of(shadow.verify(claim)))
    }

    pub(in crate::nbe) fn fused(&self, form: Form, base: usize) -> Option<(Site, Vec<Val>)> {
        let from = self.args.len().checked_sub(usize::from(form.binders))?;
        if form.binders == 0 || from < base {
            return None;
        }
        let site = match self.node(form.body) {
            Node::Proj { .. } => Site::ProjFn,
            _ => match self.constant(form.head).map(|found| found.kind) {
                Some(Kind::Recursor(_)) => Site::CasesFn,
                Some(Kind::Constructor(_)) => Site::CtorFn,
                _ => Site::Body,
            },
        };
        self.due(site)
            .then(|| (site, self.args.get(base..).unwrap_or_default().to_vec()))
    }

    fn agree(&mut self, a: Val, b: Val) -> Res<bool> {
        if a == b { Ok(true) } else { self.conv(a, b) }
    }

    fn unfused(&mut self, value: TermId, root: u32, base: usize) -> Res<Val> {
        let frame = self.heap.root_frame(root)?;
        let head = self.descend(value, frame, base, None, Form::plain(value))?;
        self.wrap(head.value(), base)
    }

    fn checks(&mut self, term: TermId, scope: &Scope, goal: Val) -> Res<bool> {
        self.check_goal(term, scope, goal, false).map(|_| true)
    }

    fn verify(&mut self, claim: &Claim<'_>) -> Res<bool> {
        match *claim {
            Claim::Inferred(at, ty) => {
                let found = self.infer(at)?;
                self.agree(found, ty)
            }
            Claim::Value(term, scope, value) => {
                let found = self.eval(term, scope)?;
                self.agree(found, value)
            }
            Claim::Typed(term, scope, ty, value) => {
                let found = self.check(term, scope, value != Val::NONE)?;
                Ok(self.agree(found.ty, ty)?
                    && (value == Val::NONE || self.agree(found.value, value)?))
            }
            Claim::Body(term, scope) => self.check(term, scope, false).map(|_| true),
            Claim::Fit((term, scope), (goal, frame)) => {
                let goal = self.eval(goal, frame)?;
                self.checks(term, scope, goal)
            }
            Claim::Goal(term, scope, goal) => self.checks(term, scope, goal),
            Claim::Sort(term, scope, level) => {
                let value = self.eval(term, scope)?;
                let found = self.sort_of(value)?;
                self.levels_equal(found, level)
            }
            Claim::LevelEq(a, b, equal) => self.levels_equal(a, b).map(|found| found == equal),
            Claim::LevelImax(domain, level, out) => {
                let found = self.level_imax(domain, level)?;
                self.levels_equal(found, out)
            }
            Claim::Pair((left, right), (own, other), equal) => {
                let (left, right) = (self.eval(left, own)?, self.eval(right, other)?);
                self.conv(left, right).map(|found| found == equal)
            }
            Claim::Projection {
                name,
                idx,
                subject,
                ty,
                found,
            } => match (found, self.projected_type(name, idx, subject, ty)) {
                (Ok(found), Ok(wanted)) => self.agree(found, wanted),
                (_, Err(code)) | (Err(code), _) if code.fail(0).exhausted() => Err(code),
                (found, wanted) => Ok(found.is_err() && wanted.is_err()),
            },
            Claim::Field(term, scope, pick, field) => {
                let whole = self.eval(term, scope)?;
                self.picks(whole, pick, field)
            }
            Claim::Fused {
                value,
                root,
                base,
                pick,
                args,
                next,
            } => {
                let found = match *next {
                    Next::Head(head) => self.wrap(head, base)?,
                    Next::Field(field) => field,
                };
                self.args.truncate(base);
                self.args.extend_from_slice(args);
                let whole = self.unfused(value, root, base)?;
                match (next, pick) {
                    (Next::Field(_), Some(pick)) => self.picks(whole, pick, found),
                    (Next::Field(_), None) => Ok(false),
                    (Next::Head(_), _) => self.agree(found, whole),
                }
            }
            Claim::Selected {
                at,
                value,
                root,
                head,
            } => {
                let base = self.args.len();
                self.spread(at)?;
                let whole = self.unfused(value, root, base)?;
                self.agree(head, whole)
            }
        }
    }

    fn picks(&mut self, whole: Val, pick: Pick, field: Val) -> Res<bool> {
        let Some(found) = self.field(pick.name, whole, pick.idx)? else {
            return Ok(false);
        };
        self.agree(found, field)
    }
}

#[cfg(test)]
mod audit_test;
