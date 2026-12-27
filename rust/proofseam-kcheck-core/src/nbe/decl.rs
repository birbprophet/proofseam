mod fast_proof;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use self::fast_proof::{FAST_PROOF_BIT, try_accept};
use super::constant::Kind;
use super::fail::{Code, Fail, Res};
use super::library::Draft;
use super::state::Core;
use super::term::{Node, TermId};
use super::value::Scope;
use super::words::Word;
use crate::env::{QuotKind, ReducibilityHint};
use crate::level::{LevelId, NameId};

#[derive(Clone, Debug)]
pub(super) struct Header {
    pub(super) name: NameId,
    pub(super) params: Vec<NameId>,
    pub(super) ty: TermId,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Body {
    Axiom,
    Definition(TermId, ReducibilityHint),
    Theorem(TermId),
    Opaque(TermId),
    Quot(QuotKind),
}

fn charge_params(core: &mut Core<'_>, header: &Header) -> Res<()> {
    core.spend(u64::try_from(header.params.len()).unwrap_or(u64::MAX))
}

pub(super) fn check_params(core: &mut Core<'_>, header: &Header) -> Res<()> {
    charge_params(core, header)?;
    if header.params.len() <= 1 {
        return Ok(());
    }
    if header.params.len() <= 16 {
        for (at, &param) in header.params.iter().enumerate() {
            if header
                .params
                .get(..at)
                .is_some_and(|prefix| prefix.contains(&param))
            {
                core.fault = header.name.0;
                return Err(Fail::Repeated(param, core.fault).into());
            }
        }
        return Ok(());
    }
    let mut seen = BTreeSet::new();
    for &param in &header.params {
        if !seen.insert(param) {
            core.fault = header.name.0;
            return Err(Fail::Repeated(param, core.fault).into());
        }
    }
    Ok(())
}

fn rank(hint: ReducibilityHint) -> u64 {
    match hint {
        ReducibilityHint::Opaque => 0,
        ReducibilityHint::Regular(height) => super::table::pair(1, height),
        ReducibilityHint::Abbrev => u64::MAX,
    }
}

pub(super) fn begin(core: &mut Core<'_>) {
    core.steps = 0;
    core.ceiling = core.limits.max_steps;
    core.wasted = 0;
    core.depth = 0;
    core.retreats = 0;
    core.fresh_level = 0;
    core.levels.refuel(core.limits.max_steps);
    core.begin();
}

pub(super) fn check_header(core: &mut Core<'_>, header: &Header) -> Res<LevelId> {
    if core.constant(header.name).is_some() {
        return Err(Fail::Duplicate(header.name).into());
    }
    check_params(core, header)?;
    check_scope(core, header, header.ty)?;
    core.sort_term(header.ty)
}

pub(super) fn check_scope(core: &mut Core<'_>, header: &Header, term: TermId) -> Res<()> {
    charge_params(core, header)?;
    let closed = core.heap.terms.get(term).closed();
    if !closed || core.heap.terms.level(term) != 0 {
        return Err(Fail::Loose.into());
    }
    if !core.heap.terms.params_declared(term, &header.params) {
        return Err(Fail::Undeclared(header.name).into());
    }
    Ok(())
}

pub(super) fn admit(core: &mut Core<'_>, header: &Header, body: Body) -> Res<()> {
    begin(core);
    let sort = check_header(core, header)?;
    match body {
        Body::Axiom => check_axiom(core, header),
        Body::Quot(kind) => check_quot(core, header, kind),
        Body::Definition(value, _) | Body::Opaque(value) => check_value(core, header, value),
        Body::Theorem(value) => {
            if !core.level_zero(sort)? {
                return Err(Fail::NotProp(header.name).into());
            }
            check_theorem(core, header, value)
        }
    }
}

pub(super) fn kind_of(draft: &mut Draft<'_>, body: Body) -> Kind {
    match body {
        Body::Axiom => Kind::Axiom,
        Body::Quot(kind) => Kind::Quot(kind),
        Body::Definition(value, hint) => Kind::Definition {
            value,
            rank: rank(hint),
            native: None,
            method: method_arity(draft, value),
        },
        Body::Theorem(value) => Kind::Theorem { value },
        Body::Opaque(_) => Kind::Opaque,
    }
}

fn method_arity(draft: &mut Draft<'_>, value: TermId) -> usize {
    let mut body = value;
    let mut count = 0_usize;
    while let Node::Lam(_, inner) = draft.node(body) {
        body = inner;
        count = count.saturating_add(1);
    }
    match draft.node(body) {
        Node::Proj { value, .. } if draft.node(value) == Node::BVar(0) => count,
        _ => 0,
    }
}

fn check_value(core: &mut Core<'_>, header: &Header, value: TermId) -> Res<()> {
    check_scope(core, header, value)?;
    let expected = core.open_term(header.ty)?;
    core.check_goal(value, &Scope::empty(), expected, false)?;
    Ok(())
}

#[derive(Clone, Copy)]
struct TheoremSave {
    steps: u64,
    ceiling: u64,
    wasted: u64,
    depth: u32,
    retreats: u32,
    fresh_level: u32,
    vars_len: usize,
    args_len: usize,
    trail_len: usize,
    spine_len: usize,
}

impl TheoremSave {
    const fn capture(core: &Core<'_>) -> Self {
        Self {
            steps: core.steps,
            ceiling: core.ceiling,
            wasted: core.wasted,
            depth: core.depth,
            retreats: core.retreats,
            fresh_level: core.fresh_level,
            vars_len: core.heap.vars_len(),
            args_len: core.args.len(),
            trail_len: core.trail.len(),
            spine_len: core.spine.len(),
        }
    }

    fn restore(self, core: &mut Core<'_>) {
        core.steps = self.steps;
        core.ceiling = self.ceiling;
        core.wasted = self.wasted;
        core.depth = self.depth;
        core.retreats = self.retreats;
        core.fresh_level = self.fresh_level;
        core.args.truncate(self.args_len);
        core.trail.truncate(self.trail_len);
        core.spine.truncate(self.spine_len);
        core.heap.truncate_vars(self.vars_len);
        core.levels.refuel(core.limits.max_steps);
    }
}

fn check_theorem(core: &mut Core<'_>, header: &Header, value: TermId) -> Res<()> {
    check_scope(core, header, value)?;
    if core.caches.enabled(FAST_PROOF_BIT) && core.caches.pending.is_none() {
        let saved = TheoremSave::capture(core);
        if try_accept(core, header.ty, value) {
            return Ok(());
        }
        saved.restore(core);
        let attempt = core
            .open_term(header.ty)
            .and_then(|expected| core.check_goal(value, &Scope::empty(), expected, false));
        match attempt {
            Ok(_) => return Ok(()),
            Err(err) if err != Code::from(Fail::Nodes) => return Err(err),
            Err(_) => {
                core.steps = 0;
                core.ceiling = core.limits.max_steps;
                core.wasted = 0;
                core.depth = 0;
                core.retreats = 0;
                core.fresh_level = 0;
                core.args.clear();
                core.trail.clear();
                core.spine.clear();
                core.heap.truncate_vars(0);
                core.levels.refuel(core.limits.max_steps);
                core.reset();
                let _ = check_header(core, header)?;
            }
        }
    }
    let expected = core.open_term(header.ty)?;
    core.check_goal(value, &Scope::empty(), expected, false)?;
    Ok(())
}

fn has_quot(core: &Core<'_>, word: Word, kind: QuotKind) -> bool {
    matches!(core.constant(core.word(word)).map(|c| c.kind), Some(Kind::Quot(k)) if k == kind)
}

fn check_quot(core: &mut Core<'_>, header: &Header, kind: QuotKind) -> Res<()> {
    let invalid = Err(Fail::Quot(header.name).into());
    let (word, count) = match kind {
        QuotKind::Type => (Word::Quot, 1),
        QuotKind::Ctor => (Word::QuotMk, 1),
        QuotKind::Lift => (Word::QuotLift, 2),
        QuotKind::Ind => (Word::QuotInd, 1),
    };
    let ready = match kind {
        QuotKind::Type => true,
        QuotKind::Ctor => has_quot(core, Word::Quot, QuotKind::Type),
        QuotKind::Ind => {
            has_quot(core, Word::Quot, QuotKind::Type)
                && has_quot(core, Word::QuotMk, QuotKind::Ctor)
        }
        QuotKind::Lift => {
            has_quot(core, Word::Quot, QuotKind::Type)
                && has_quot(core, Word::QuotMk, QuotKind::Ctor)
                && core.certified(Word::Eq)
        }
    };
    if !core.is(header.name, word) || header.params.len() != count || !ready {
        return invalid;
    }
    let u = param(core, header, 0)?;
    let sort = core.make(Node::Sort(u))?;
    let prop = core.make(Node::Sort(core.levels.zero()))?;
    let alpha = core.var(sort)?;
    let first = core.var(alpha)?;
    let second = core.var(alpha)?;
    let relation = core.bound(&[first, second], prop, false)?;
    let rel = core.var(relation)?;
    if kind == QuotKind::Type {
        let mut results = Vec::from([u]);
        if core.v320 {
            results.push(raised(core, u)?);
        }
        for level in results {
            let result = core.make(Node::Sort(level))?;
            let expected = core.bound(&[alpha, rel], result, false)?;
            if core.equal(header.ty, expected)? {
                return Ok(());
            }
        }
        return invalid;
    }
    let quot = core.con(core.word(Word::Quot), &[u])?;
    let quot = core.apps(quot, &[alpha, rel])?;
    let mk = core.con(core.word(Word::QuotMk), &[u])?;
    let mk = core.apps(mk, &[alpha, rel])?;
    let expected = match kind {
        QuotKind::Type => return invalid,
        QuotKind::Ctor => core.bound(&[alpha, rel, first], quot, false)?,
        QuotKind::Lift => {
            let v = param(core, header, 1)?;
            let target = core.make(Node::Sort(v))?;
            let beta = core.var(target)?;
            let function = core.bound(&[first], beta, false)?;
            let apply = core.var(function)?;
            let related = core.apps(rel, &[first, second])?;
            let related = core.var(related)?;
            let left = core.app(apply, first)?;
            let right = core.app(apply, second)?;
            let eq = core.con(core.word(Word::Eq), &[v])?;
            let eq = core.apps(eq, &[beta, left, right])?;
            let respects = core.bound(&[first, second, related], eq, false)?;
            let respects = core.var(respects)?;
            let q = core.var(quot)?;
            core.bound(&[alpha, rel, beta, apply, respects, q], beta, false)?
        }
        QuotKind::Ind => {
            let q = core.var(quot)?;
            let motive = core.bound(&[q], prop, false)?;
            let beta = core.var(motive)?;
            let made = core.app(mk, first)?;
            let step = core.app(beta, made)?;
            let step = core.bound(&[first], step, false)?;
            let step = core.var(step)?;
            let goal = core.app(beta, q)?;
            core.bound(&[alpha, rel, beta, step, q], goal, false)?
        }
    };
    if core.equal(header.ty, expected)? {
        return Ok(());
    }
    invalid
}

fn raised(core: &mut Core<'_>, u: LevelId) -> Res<LevelId> {
    let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    core.levels.max(one, u).ok_or_else(|| Fail::Nodes.into())
}

fn param(core: &mut Core<'_>, header: &Header, at: usize) -> Res<LevelId> {
    let name = *header.params.get(at).ok_or(Fail::Invalid)?;
    core.levels.param(name).ok_or_else(|| Fail::Nodes.into())
}

fn check_axiom(core: &mut Core<'_>, header: &Header) -> Res<()> {
    let invalid = Err(Fail::Standard(header.name).into());
    let count = header.params.len();
    let expected = if core.is(header.name, Word::Propext) {
        if count != 0 || !core.certified(Word::Iff) || !core.certified(Word::Eq) {
            return invalid;
        }
        let zero = core.levels.zero();
        let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        let prop = core.make(Node::Sort(zero))?;
        let a = core.var(prop)?;
        let b = core.var(prop)?;
        let iff = core.word_app(Word::Iff, &[a, b])?;
        let h = core.var(iff)?;
        let eq = core.con(core.word(Word::Eq), &[one])?;
        let goal = core.apps(eq, &[prop, a, b])?;
        Vec::from([core.bound(&[a, b, h], goal, false)?])
    } else if core.is(header.name, Word::Choice) {
        if count != 1 || !core.certified(Word::Nonempty) {
            return invalid;
        }
        let u = param(core, header, 0)?;
        let sort = core.make(Node::Sort(u))?;
        let alpha = core.var(sort)?;
        let some = core.con(core.word(Word::Nonempty), &[u])?;
        let some = core.app(some, alpha)?;
        let h = core.var(some)?;
        Vec::from([core.bound(&[alpha, h], alpha, false)?])
    } else if core.is(header.name, Word::Sound) {
        if count != 1
            || !core.certified(Word::Eq)
            || !has_quot(core, Word::Quot, QuotKind::Type)
            || !has_quot(core, Word::QuotMk, QuotKind::Ctor)
        {
            return invalid;
        }
        sound_types(core, header)?
    } else {
        return Ok(());
    };
    for ty in expected {
        if core.equal(header.ty, ty)? {
            return Ok(());
        }
    }
    invalid
}

fn sound_types(core: &mut Core<'_>, header: &Header) -> Res<Vec<TermId>> {
    let u = param(core, header, 0)?;
    let sort = core.make(Node::Sort(u))?;
    let prop = core.make(Node::Sort(core.levels.zero()))?;
    let alpha = core.var(sort)?;
    let a = core.var(alpha)?;
    let b = core.var(alpha)?;
    let relation = core.bound(&[a, b], prop, false)?;
    let rel = core.var(relation)?;
    let related = core.apps(rel, &[a, b])?;
    let h = core.var(related)?;
    let quot = core.con(core.word(Word::Quot), &[u])?;
    let quot = core.apps(quot, &[alpha, rel])?;
    let mk = core.con(core.word(Word::QuotMk), &[u])?;
    let left = core.apps(mk, &[alpha, rel, a])?;
    let right = core.apps(mk, &[alpha, rel, b])?;
    let mut levels = Vec::from([u]);
    if core.v320 {
        levels.push(raised(core, u)?);
    }
    let mut types = Vec::new();
    for level in levels {
        let eq = core.con(core.word(Word::Eq), &[level])?;
        let goal = core.apps(eq, &[quot, left, right])?;
        types.push(core.bound(&[alpha, rel, a, b, h], goal, false)?);
    }
    Ok(types)
}
