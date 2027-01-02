use alloc::format;
use alloc::vec::Vec;
use core::fmt::Debug;

use super::fail::{Code, Fail, Res};
use super::model::script::{LIMITS, Level, Made, Random, Script, Session, Setup, Shape};
use super::recall::{Key, QuoteMap, WIDE};
use super::state::{Core, Side, Switches};
use super::table::{Memo, index, pair};
use super::term::{Node, TermId};
use super::value::{Cell, Scope, Val};
use super::words::Word;
use crate::error::KernelError;
use crate::expr::{ExportId, ExprId};
use crate::level::LevelId;
use crate::limits::Limits;
use crate::nat::Nat;

struct MonotoneCliffs {
    all: Limits,
    none: Limits,
}

impl MonotoneCliffs {
    fn compare<T: Debug + Eq>(
        label: &str,
        fixture: impl Fn(Limits, Switches) -> Res<T>,
        expected: &T,
    ) -> Self {
        let measure = |on| {
            let run = |limits| fixture(limits, on);
            let cliff = |high: u64, error: Code, limit: &dyn Fn(u64) -> Limits| {
                let accepts = |cap| match run(limit(cap)) {
                    Ok(found) => {
                        assert_eq!(&found, expected, "{label} {on:?} {:?}", limit(cap));
                        true
                    }
                    Err(code) => {
                        assert_eq!(code, error, "{label} {on:?} {:?}", limit(cap));
                        false
                    }
                };
                let (mut lo, mut hi) = (0_u64, high);
                while lo < hi {
                    let mid = lo.midpoint(hi);
                    if accepts(mid) {
                        hi = mid;
                    } else {
                        lo = mid.saturating_add(1);
                    }
                }
                assert!(accepts(lo), "{label} {on:?} no accepting {error:?} budget");
                assert!(
                    lo > 0 && !accepts(lo.saturating_sub(1)),
                    "{label} {on:?} {error:?} cliff {lo}"
                );
                lo
            };
            let steps = cliff(LIMITS.max_steps, Code::STEPS, &|max_steps| Limits {
                max_steps,
                ..LIMITS
            });
            let nodes = cliff(u64::from(LIMITS.max_nodes), Fail::Nodes.into(), &|n| {
                Limits {
                    max_nodes: u32::try_from(n).unwrap_or(u32::MAX),
                    ..LIMITS
                }
            });
            let depth = cliff(u64::from(LIMITS.max_depth), Code::DEPTH, &|n| Limits {
                max_depth: u32::try_from(n).unwrap_or(u32::MAX),
                ..LIMITS
            });
            Limits {
                max_steps: steps,
                max_nodes: u32::try_from(nodes).unwrap_or(u32::MAX),
                max_depth: u32::try_from(depth).unwrap_or(u32::MAX),
            }
        };
        let (all, none) = (measure(Switches::ALL), measure(Switches::NONE));
        assert!(
            all.max_steps <= none.max_steps
                && all.max_nodes <= none.max_nodes
                && all.max_depth <= none.max_depth,
            "{label} budget regression ALL {all:?} NONE {none:?}"
        );
        Self { all, none }
    }
}

#[derive(Default, Debug)]
struct CoverageTally {
    valid_checked: usize,
    rejected_controls: usize,
    step_savings: u64,
}

impl CoverageTally {
    fn record(&mut self, cliffs: &MonotoneCliffs) {
        self.valid_checked = self.valid_checked.saturating_add(1);
        self.step_savings = self
            .step_savings
            .saturating_add(cliffs.none.max_steps.saturating_sub(cliffs.all.max_steps));
    }

    fn control(&mut self, label: &str, run: impl Fn(Switches) -> Res<bool>) {
        for on in [Switches::ALL, Switches::NONE] {
            assert_eq!(run(on), Ok(false), "{label} {on:?} negative control");
        }
        self.rejected_controls = self.rejected_controls.saturating_add(1);
    }

    fn require(&self, min_valid: usize, min_rejected: usize) {
        assert!(
            self.valid_checked >= min_valid
                && self.rejected_controls >= min_rejected
                && self.step_savings > 0,
            "expected at least {min_valid} valid cases, {min_rejected} rejected controls and positive step savings, got {self:?}"
        );
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Domain {
    Conv,
    Goal,
    Body,
    InferPi,
    Eval,
    Quote,
}

struct SentinelCheck {
    domain: Domain,
    slots: u32,
    quotes: u32,
}

impl SentinelCheck {
    const MEMOS: u32 = (1 << 17) - 1;
    const CELLS: u32 = 1 << 18;

    const fn new(domain: Domain, grown: bool) -> Self {
        Self {
            domain,
            slots: match (grown, domain) {
                (false, _) => 1 << 8,
                (true, Domain::Goal | Domain::InferPi) => 1 << 18,
                (true, _) => 1 << 12,
            },
            quotes: if grown { 2048 } else { 64 },
        }
    }

    fn siblings(&self, core: &mut Core<'_>, mut visit: impl FnMut(&mut Memo, u32)) {
        let caches = &mut core.caches;
        for (owner, table, tag) in [
            (Domain::Conv, &mut caches.conv, 1),
            (Domain::Goal, &mut caches.fits, 2),
            (Domain::Body, &mut caches.bodies, 3),
        ] {
            if self.domain != owner {
                visit(table, tag);
            }
        }
    }

    const fn tagged(tag: u32, slot: u32) -> u32 {
        tag.wrapping_shl(24) | slot
    }

    const fn key(tag: u32, slot: u32) -> Key {
        Key {
            words: [Self::tagged(tag, slot); WIDE],
            used: 5,
            hash: slot.wrapping_mul(0x9e37_79b9),
            cell: Val::NONE,
        }
    }

    const fn cell(slot: u32) -> Key {
        Key {
            cell: Val(Self::tagged(4, slot)),
            ..Key::EMPTY
        }
    }

    fn fill(&self, core: &mut Core<'_>) {
        self.siblings(core, |memo, tag| {
            for slot in 0..Self::MEMOS {
                memo.set(pair(!tag, slot), pair(tag, slot));
            }
            assert_eq!(memo.held(), index(Self::MEMOS));
        });
        for slot in 0..self.slots {
            core.caches.recall(
                &Self::key(5, slot),
                Val(Self::tagged(6, slot)),
                Val(Self::tagged(7, slot)),
            );
            if self.domain != Domain::InferPi {
                core.caches.infer_pi.store(
                    &Self::key(8, slot),
                    LevelId(Self::tagged(9, slot)),
                    false,
                );
            }
        }
        if self.domain != Domain::InferPi {
            assert_eq!(core.caches.infer_pi.held(), index(self.slots));
        }
        for slot in 0..Self::CELLS {
            core.caches.recall(
                &Self::cell(slot.wrapping_mul(2)),
                Val(Self::tagged(10, slot)),
                Val(Self::tagged(11, slot)),
            );
        }
        assert_eq!(
            core.caches.recall.held(),
            index(Self::CELLS.saturating_add(self.slots))
        );
        core.quote_map = QuoteMap::new(if self.quotes == 64 { 64 } else { 4096 });
        for slot in 0..self.quotes {
            core.caches.set(
                Side::Quote,
                Val(4096_u32.wrapping_add(slot.wrapping_mul(2))),
                Val(Self::tagged(12, slot)),
            );
            core.quote_map
                .note(TermId(slot), u32::MAX, TermId(Self::tagged(13, slot)));
        }
        assert_eq!(core.quote_map.held(), index(self.quotes));
    }

    fn verify(&self, core: &mut Core<'_>) {
        self.siblings(core, |memo, tag| {
            assert!(
                memo.held() >= index(Self::MEMOS),
                "{:?} changed memo {tag}",
                self.domain
            );
            for slot in 0..Self::MEMOS {
                assert_eq!(
                    memo.get(pair(!tag, slot)),
                    Some(pair(tag, slot)),
                    "{:?} evicted {tag}/{slot}",
                    self.domain
                );
            }
            assert_eq!(memo.get(pair(!tag, Self::MEMOS)), None);
        });
        for slot in 0..self.slots {
            let near = Self::key(5, slot);
            let pi = Self::key(8, slot);
            let found = core.caches.recalled(&near);
            assert_eq!(
                (found.value, found.ty),
                (Val(Self::tagged(6, slot)), Val(Self::tagged(7, slot))),
                "near {slot}"
            );
            let absent = core.caches.recalled(&pi);
            assert_eq!(
                (absent.value, absent.ty),
                (Val::NONE, Val::NONE),
                "near collision {slot}"
            );
            assert_eq!(
                core.caches.infer_pi.find(&near),
                None,
                "infer_pi collision {slot}"
            );
            if self.domain != Domain::InferPi {
                assert_eq!(
                    core.caches.infer_pi.find(&pi),
                    Some(LevelId(Self::tagged(9, slot))),
                    "infer_pi {slot}"
                );
            }
        }
        for slot in 0..Self::CELLS {
            let key = slot.wrapping_mul(2);
            let found = core.caches.recalled(&Self::cell(key));
            assert_eq!(
                (found.value, found.ty),
                (Val(Self::tagged(10, slot)), Val(Self::tagged(11, slot))),
                "recalled {slot}"
            );
            let absent = core.caches.recalled(&Self::cell(key | 1));
            assert_eq!((absent.value, absent.ty), (Val::NONE, Val::NONE));
        }
        for slot in 0..self.quotes {
            let key = 4096_u32.wrapping_add(slot.wrapping_mul(2));
            assert_eq!(
                core.caches.get(Side::Quote, Val(key)),
                Val(Self::tagged(12, slot))
            );
            assert_eq!(core.caches.get(Side::Quote, Val(key | 1)), Val::NONE);
            if self.domain != Domain::Quote {
                assert_eq!(
                    core.quote_map.find(TermId(slot), u32::MAX),
                    Some(TermId(Self::tagged(13, slot)))
                );
                assert_eq!(core.quote_map.find(TermId(slot), u32::MAX - 1), None);
            }
        }
    }
}

fn exercise(
    base: &Core<'_>,
    label: &str,
    domain: Domain,
    work: impl Fn(&mut Core<'_>, bool) -> Res<bool>,
) {
    let fresh = |limits, on| {
        let mut core = Core::new(base.tables, base.library, limits, on, base.v320, None);
        core.look_back(base.visible);
        core
    };
    let mut tally = CoverageTally::default();
    let cliffs = MonotoneCliffs::compare(
        label,
        |limits, on| work(&mut fresh(limits, on), false),
        &true,
    );
    tally.record(&cliffs);
    tally.control(label, |on| work(&mut fresh(LIMITS, on), true));
    tally.require(1, 1);
    for bad in [false, true] {
        let sentinels = SentinelCheck::new(domain, !bad);
        let mut core = fresh(if bad { LIMITS } else { cliffs.all }, Switches::ALL);
        sentinels.fill(&mut core);
        assert_eq!(
            work(&mut core, bad),
            Ok(!bad),
            "{label} saturated, bad={bad}"
        );
        sentinels.verify(&mut core);
    }
}

fn with_script(script: &Script, work: impl FnOnce(&Core<'_>)) -> Made<()> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| work(core))
        .map_err(|e| format!("{e:?}"))
}

fn term(core: &Core<'_>, id: u32) -> Res<TermId> {
    core.tables
        .resolve_export(ExportId(id))
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| Fail::Invalid.into())
}

fn sorts(script: &mut Script) -> Made<(u32, u32)> {
    let zero = script.level(Level::Zero);
    let one = script.level(Level::Succ(zero));
    Ok((
        script.shape(Shape::Sort(zero))?,
        script.shape(Shape::Sort(one))?,
    ))
}

#[test]
fn chained_conversions_preserve_cliffs_and_reject_changed_tails() -> Made<()> {
    let mut script = Script::parse(include_str!("model/families.tape"))?;
    script.read("(def Alias () Type Nat) (def Alias2 () Type Alias)")?;
    let (prop, ty) = sorts(&mut script)?;
    let nat = script.shape(Shape::Const("Nat".into(), Vec::new()))?;
    let alias = script.shape(Shape::Const("Alias".into(), Vec::new()))?;
    let alias2 = script.shape(Shape::Const("Alias2".into(), Vec::new()))?;
    let succ = script.shape(Shape::Const("Nat.succ".into(), Vec::new()))?;
    let four = script.shape(Shape::Nat(Nat::from_u64(4)))?;
    let five = script.shape(Shape::Nat(Nat::from_u64(5)))?;
    let six = script.shape(Shape::Nat(Nat::from_u64(6)))?;
    let next = script.shape(Shape::App(succ, four))?;
    let twice = script.shape(Shape::App(succ, next))?;
    let mut cases = Vec::from([
        ("nat_offset", next, five, twice, six, five),
        ("lazy_delta", alias, nat, alias2, nat, prop),
    ]);
    for label in ["Pi", "Lam"] {
        let binder = if label == "Pi" { Shape::Pi } else { Shape::Lam };
        let (mut left, mut right, mut wrong) = (alias, nat, prop);
        for _ in 0..10 {
            left = script.shape(binder(prop, left))?;
            right = script.shape(binder(prop, right))?;
            wrong = script.shape(binder(prop, wrong))?;
        }
        cases.push((
            label,
            left,
            right,
            script.shape(binder(ty, left))?,
            script.shape(binder(ty, right))?,
            script.shape(binder(ty, wrong))?,
        ));
    }
    with_script(&script, |base| {
        assert!(base.certified(Word::Nat));
        for (label, a, b, c, d, wrong) in cases {
            exercise(base, label, Domain::Conv, |core, bad| {
                let (left, right) = (term(core, a)?, term(core, b)?);
                assert!(core.equal(left, right)?, "{label} warmup failed");
                let first = core.open_term(term(core, c)?)?;
                let second = core.open_term(term(core, if bad { wrong } else { d })?)?;
                let equal = core.conv(first, second)?;
                let before = (core.steps, core.heap.size());
                assert_eq!(core.conv(first, second)?, equal);
                if core.caches.enabled(4) {
                    assert_eq!(
                        (core.steps, core.heap.size()),
                        before,
                        "{label} repeated conversion"
                    );
                }
                Ok(equal)
            });
        }
    })
}

#[test]
fn shared_inner_goals_and_bodies_preserve_cliffs() -> Made<()> {
    let mut script = Script::default();
    let (prop, ty) = sorts(&mut script)?;
    let (mut lam, mut pi, mut wrong) = (prop, ty, prop);
    let invalid = script.shape(Shape::Lam(prop, prop))?;
    let mut broken = script.shape(Shape::Lam(invalid, prop))?;
    for _ in 0..12 {
        lam = script.shape(Shape::Lam(prop, lam))?;
        pi = script.shape(Shape::Pi(prop, pi))?;
        wrong = script.shape(Shape::Pi(prop, wrong))?;
        broken = script.shape(Shape::Lam(prop, broken))?;
    }
    let warm = script.shape(Shape::Lam(ty, lam))?;
    let warm_goal = script.shape(Shape::Pi(ty, pi))?;
    let next = script.shape(Shape::Lam(prop, lam))?;
    let goal = script.shape(Shape::Pi(prop, pi))?;
    let wrong_goal = script.shape(Shape::Pi(prop, wrong))?;
    let wrong_body = script.shape(Shape::Lam(prop, broken))?;
    with_script(&script, |base| {
        exercise(base, "check_against", Domain::Goal, |core, bad| {
            let expected = core.open_term(term(core, warm_goal)?)?;
            core.check_goal(term(core, warm)?, &Scope::empty(), expected, false)?;
            let expected = core.open_term(term(core, if bad { wrong_goal } else { goal })?)?;
            let before = core.heap.size();
            let result = core.check_goal(term(core, next)?, &Scope::empty(), expected, false);
            if result.is_ok() && core.caches.enabled(0) {
                assert!(core.caches.fits.held() > 0);
                assert_eq!(core.heap.size(), before);
            }
            match result {
                Err(code) if matches!(code.fail(0), Fail::Mismatch(_)) => Ok(false),
                other => other.map(|_| true),
            }
        });
        exercise(base, "check_body", Domain::Body, |core, bad| {
            core.check(term(core, warm)?, &Scope::empty(), false)?;
            if core.caches.enabled(0) {
                assert!(core.caches.bodies.held() > 0);
            }
            match core.check(
                term(core, if bad { wrong_body } else { next })?,
                &Scope::empty(),
                false,
            ) {
                Err(code) if matches!(code.fail(0), Fail::NotSort(_)) => Ok(false),
                other => other.map(|_| true),
            }
        });
    })
}

#[test]
fn shared_pi_inference_and_quotation_preserve_cliffs() -> Made<()> {
    let mut script = Script::default();
    let (prop, ty) = sorts(&mut script)?;
    let mut pi = prop;
    let mut wrong = script.shape(Shape::Lam(prop, prop))?;
    for _ in 0..10 {
        pi = script.shape(Shape::Pi(prop, pi))?;
        wrong = script.shape(Shape::Pi(prop, wrong))?;
    }
    for idx in [4, 2, 0] {
        let domain = script.shape(Shape::Var(idx))?;
        pi = script.shape(Shape::Pi(domain, pi))?;
        wrong = script.shape(Shape::Pi(domain, wrong))?;
    }
    let _ = script.shape(Shape::Pi(pi, pi))?;
    let mut lam = script.shape(Shape::Var(0))?;
    let mut changed = script.shape(Shape::Var(1))?;
    for _ in 0..10 {
        lam = script.shape(Shape::Lam(prop, lam))?;
        changed = script.shape(Shape::Lam(prop, changed))?;
    }
    with_script(&script, |base| {
        exercise(base, "infer_pi", Domain::InferPi, |core, bad| {
            let ty = core.open_term(term(core, ty)?)?;
            let mut scope = Scope::empty();
            for level in 0..3 {
                let local = core.heap.local(level, ty)?;
                scope = core.heap.bind(&scope, local)?;
            }
            let at = core.eval(term(core, pi)?, &scope)?;
            let sort = core.infer_pi(at)?;
            assert_eq!(sort, ty);
            let target = if bad {
                core.eval(term(core, wrong)?, &scope)?
            } else {
                at
            };
            let before = (core.steps, core.heap.size());
            match core.infer_pi(target) {
                Ok(found) => {
                    assert!(!bad, "infer_pi accepted a lambda as a sort");
                    if core.caches.enabled(0) {
                        assert!(core.caches.infer_pi.held() > 0);
                        assert_eq!((core.steps, core.heap.size()), before);
                    }
                    Ok(found == sort)
                }
                Err(code) if matches!(code.fail(0), Fail::NotSort(_)) => Ok(false),
                Err(code) => Err(code),
            }
        });
        exercise(base, "quote", Domain::Quote, |core, bad| {
            let at = core.open_term(term(core, lam)?)?;
            let quoted = core.quote(at)?;
            let target = if bad {
                core.open_term(term(core, changed)?)?
            } else {
                at
            };
            let before = (core.steps, core.heap.size());
            let again = core.quote(target)?;
            if core.caches.enabled(7) && !bad {
                assert_eq!((core.steps, core.heap.size()), before);
            }
            let mut body = quoted;
            for _ in 0..10 {
                let Node::Lam(_, inner, _) = core.node(body) else {
                    return Err(Fail::Invalid.into());
                };
                body = inner;
            }
            assert_eq!(core.node(body), Node::BVar(0));
            Ok(quoted == again)
        });
    })
}

#[test]
fn far_shared_let_and_projection_preserve_cliffs() -> Made<()> {
    let mut script = Script::default();
    let (prop, _) = sorts(&mut script)?;
    let bound = script.shape(Shape::Var(0))?;
    let mut value = script.shape(Shape::Var(35))?;
    for _ in 0..5 {
        value = script.shape(Shape::Let(prop, value, bound))?;
    }
    let projection = script.shape(Shape::Proj("Pair".into(), 0, value))?;
    let both = script.shape(Shape::Let(prop, value, projection))?;
    script.shape(Shape::Let(prop, projection, both))?;
    with_script(&script, |base| {
        for (label, id) in [("far let", value), ("far projection", projection)] {
            exercise(base, label, Domain::Eval, |core, bad| {
                let ty = core.open_term(term(core, prop)?)?;
                let mut scope = Scope::empty();
                for level in 0..36 {
                    let local = core.heap.local(level, ty)?;
                    scope = core.heap.bind(&scope, local)?;
                }
                let expr = term(core, id)?;
                let info = core.heap.terms.get(expr);
                assert!(
                    info.shared() && info.uses_far(),
                    "{label} must be shared and open"
                );
                let first = core.eval(expr, &scope)?;
                let leaf = if id == projection {
                    let Cell::Proj { idx: 0, value, .. } = core.heap.cell(first) else {
                        return Err(Fail::Invalid.into());
                    };
                    value
                } else {
                    first
                };
                assert_eq!(leaf, core.heap.lookup(&scope, 35)?);
                let before = (core.steps, core.heap.size());
                let target = if bad { Scope::empty() } else { scope };
                match core.eval(expr, &target) {
                    Ok(second) => {
                        assert!(!bad, "{label} accepted a loose variable");
                        if core.caches.enabled(7) {
                            assert!(core.caches.recall.soft_far.len > 0);
                            assert_eq!(
                                (core.steps, core.heap.size()),
                                (before.0.saturating_add(1), before.1)
                            );
                        }
                        Ok(second == first)
                    }
                    Err(code) if code == Fail::Loose.into() => Ok(false),
                    Err(code) => Err(code),
                }
            });
        }
    })
}

fn declaration_pair(seed: u64) -> Made<(Script, Script)> {
    let mut rng = Random::new(seed);
    let mut script = Script::parse("(axiom choose () (-> Type Type Type)) (def dag () Type Prop)")?;
    let (prop, ty) = sorts(&mut script)?;
    let choose = script.shape(Shape::Const("choose".into(), Vec::new()))?;
    let mut pool = Vec::from([prop]);
    let mut root = prop;
    for _ in 0..rng.below(5).saturating_add(4) {
        let other = rng.pick(&pool)?;
        let (left, right) = rng.pick(&[(root, other), (other, root), (root, root)])?;
        let partial = script.shape(Shape::App(choose, left))?;
        root = script.shape(Shape::App(partial, right))?;
        pool.push(root);
    }
    let partial = script.shape(Shape::App(choose, root))?;
    let good = script.shape(Shape::App(partial, root))?;
    let bad = script.shape(Shape::App(partial, ty))?;
    let set_root = |script: &mut Script, id| -> Made<()> {
        let Some(crate::env::Declaration::Definition { value, .. }) =
            script.items.last_mut().and_then(|item| item.first_mut())
        else {
            return Err("missing generated definition".into());
        };
        *value = ExprId(id);
        Ok(())
    };
    let mut tampered = script.clone();
    set_root(&mut script, good)?;
    set_root(&mut tampered, bad)?;
    Ok((script, tampered))
}

fn accepts_script(script: &Script, limits: Limits, switches: Switches) -> Res<bool> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    match Session::open(script, setup).and_then(|mut session| session.run(script)) {
        Ok(()) => Ok(true),
        Err(KernelError::TypeMismatch { .. }) => Ok(false),
        Err(KernelError::StepLimitExceeded) => Err(Code::STEPS),
        Err(KernelError::ArenaExhausted) => Err(Fail::Nodes.into()),
        Err(KernelError::DepthLimitExceeded) => Err(Code::DEPTH),
        Err(_) => Err(Fail::Invalid.into()),
    }
}

#[test]
fn seeded_declaration_dags_preserve_acceptance_and_all_three_cliffs() -> Made<()> {
    let mut tally = CoverageTally::default();
    for seed in 0..16 {
        let (valid, tampered) = declaration_pair(seed)?;
        let label = format!("declaration seed {seed}");
        let cliffs = MonotoneCliffs::compare(
            &label,
            |limits, on| accepts_script(&valid, limits, on),
            &true,
        );
        tally.record(&cliffs);
        tally.control(&label, |on| accepts_script(&tampered, LIMITS, on));
    }
    tally.require(16, 16);
    Ok(())
}
