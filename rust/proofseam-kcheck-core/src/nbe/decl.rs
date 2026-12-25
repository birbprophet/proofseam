use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::primitive::certify_native;
use super::state::{Constant, Core, Kind, Native, Proof, Word};
use super::table::index;
use super::term::{Node, TermId};
use super::value::{Cell, Scope};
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

fn charge_params(core: &mut Core, header: &Header) -> Res<()> {
    core.spend(u64::try_from(header.params.len()).unwrap_or(u64::MAX))
}

pub(super) fn check_params(core: &mut Core, header: &Header) -> Res<()> {
    charge_params(core, header)?;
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

pub(super) fn begin(core: &mut Core) {
    core.steps = 0;
    core.ceiling = core.limits.max_steps;
    core.wasted = 0;
    core.depth = 0;
    core.retreats = 0;
    core.fresh_level = 0;
    core.levels.refuel(core.limits.max_steps);
    if !core.persist || core.heap.size() > super::state::EPOCH {
        core.reset();
    }
}

pub(super) fn check_header(core: &mut Core, header: &Header) -> Res<LevelId> {
    if core.constant(header.name).is_some() {
        return Err(Fail::Duplicate(header.name).into());
    }
    check_params(core, header)?;
    check_scope(core, header, header.ty)?;
    core.sort_term(header.ty)
}

pub(super) fn check_scope(core: &mut Core, header: &Header, term: TermId) -> Res<()> {
    charge_params(core, header)?;
    let info = core.heap.terms.get(term);
    if !info.closed() || info.has_local() {
        return Err(Fail::Loose.into());
    }
    if !core.heap.terms.params_declared(term, &header.params) {
        return Err(Fail::Undeclared(header.name).into());
    }
    Ok(())
}

pub(super) fn add(core: &mut Core, header: &Header, kind: Kind) -> Res<()> {
    let (skip, proof) = proof_shape(core, header.ty)?;
    let params = core.params_id(&header.params)?;
    core.declare(
        header.name,
        Constant {
            params,
            arity: header.params.len(),
            ty: header.ty,
            kind,
            proof,
            skip,
        },
    )
}

fn proof_shape(core: &mut Core, ty: TermId) -> Res<(u64, Proof)> {
    let mut skip = 0_u64;
    let mut bit = 1_u64;
    let vars = core.heap.vars_len();
    let (mut term, mut scope) = (ty, Scope::empty());
    while let Node::Pi(domain, body) = core.node(term) {
        let domain = core.eval(domain, &scope)?;
        if bit != 0 && core.is_prop(domain)? {
            skip |= bit;
        }
        bit = bit.wrapping_shl(1);
        let local = core.binder_local(term, &scope, body, domain)?;
        scope = core.heap.deepen(&scope, local)?;
        term = body;
    }
    let mut at = core.eval(term, &scope)?;
    core.heap.vars.truncate(vars);
    while matches!(core.heap.cell(at), Cell::Pi { .. }) {
        let domain = core.domain(at)?;
        if bit != 0 && core.is_prop(domain)? {
            skip |= bit;
        }
        bit = bit.wrapping_shl(1);
        let local = core.open_with(&[at], domain)?;
        at = core.codomain(at, local)?;
    }
    let sort = core.sort_of(at)?;
    let proof = if core.level_zero(sort)? {
        Proof::Always
    } else if core.levels.is_nonzero(sort) {
        Proof::Never
    } else {
        Proof::Maybe
    };
    Ok((skip, proof))
}

pub(super) fn admit(core: &mut Core, header: &Header, body: Body) -> Res<()> {
    begin(core);
    let sort = check_header(core, header)?;
    let kind = match body {
        Body::Axiom => {
            check_axiom(core, header)?;
            Kind::Axiom
        }
        Body::Quot(kind) => {
            check_quot(core, header, kind)?;
            Kind::Quot(kind)
        }
        Body::Definition(value, hint) => {
            check_value(core, header, value)?;
            Kind::Definition {
                value,
                rank: rank(hint),
                native: None,
                method: method_arity(core, value),
            }
        }
        Body::Theorem(value) => {
            if !core.level_zero(sort)? {
                return Err(Fail::NotProp(header.name).into());
            }
            check_value(core, header, value)?;
            Kind::Theorem { value }
        }
        Body::Opaque(value) => {
            check_value(core, header, value)?;
            Kind::Opaque
        }
    };
    add(core, header, kind)?;
    if let Body::Definition(value, _) = body
        && let Some((word, native)) = certify_native(core, header, value)
    {
        core.certify(word);
        if let Some(native) = native {
            set_native(core, header.name, native)?;
        }
        core.reset();
    }
    Ok(())
}

fn method_arity(core: &Core, value: TermId) -> usize {
    let mut body = value;
    let mut count = 0_usize;
    while let Node::Lam(_, inner) = core.node(body) {
        body = inner;
        count = count.saturating_add(1);
    }
    match core.node(body) {
        Node::Proj { value, .. } if core.node(value) == Node::BVar(0) => count,
        _ => 0,
    }
}

fn set_native(core: &mut Core, name: NameId, found: Native) -> Res<()> {
    let &at = core.by_name.get(index(name.0)).ok_or(Fail::Invalid)?;
    let at = index(at.checked_sub(1).ok_or(Fail::Invalid)?);
    let constant = core.constants.get_mut(at).ok_or(Fail::Invalid)?;
    if let Kind::Definition { native, .. } = &mut constant.kind {
        *native = Some(found);
    }
    Ok(())
}

fn check_value(core: &mut Core, header: &Header, value: TermId) -> Res<()> {
    check_scope(core, header, value)?;
    let expected = core.open_term(header.ty)?;
    core.check_goal(value, &Scope::empty(), expected, false)?;
    Ok(())
}

fn has_quot(core: &Core, word: Word, kind: QuotKind) -> bool {
    matches!(core.constant(core.word(word)).map(|c| c.kind), Some(Kind::Quot(k)) if k == kind)
}

fn check_quot(core: &mut Core, header: &Header, kind: QuotKind) -> Res<()> {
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

fn raised(core: &mut Core, u: LevelId) -> Res<LevelId> {
    let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    core.levels.max(one, u).ok_or_else(|| Fail::Nodes.into())
}

fn param(core: &mut Core, header: &Header, at: usize) -> Res<LevelId> {
    let name = *header.params.get(at).ok_or(Fail::Invalid)?;
    core.levels.param(name).ok_or_else(|| Fail::Nodes.into())
}

fn check_axiom(core: &mut Core, header: &Header) -> Res<()> {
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

fn sound_types(core: &mut Core, header: &Header) -> Res<Vec<TermId>> {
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
