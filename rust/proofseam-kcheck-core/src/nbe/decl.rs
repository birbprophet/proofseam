use alloc::vec::Vec;

use super::term::{Node, TermId};
use super::{Constant, Core, Fail, Kind, Native, Proof, Res, Word};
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

pub(super) fn check_params(header: &Header) -> Res<()> {
    for (at, param) in header.params.iter().enumerate() {
        if header
            .params
            .iter()
            .skip(at.saturating_add(1))
            .any(|p| p == param)
        {
            return Err(Fail::Duplicate(*param));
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

impl Core {
    pub(super) fn begin(&mut self) {
        self.steps = 0;
        self.ceiling = self.limits.max_steps;
        self.depth = 0;
        self.fresh_level = 0;
        self.levels.refuel(self.limits.max_steps);
        if !self.persist || self.heap.size() > super::EPOCH {
            self.reset();
        }
    }

    pub(super) fn check_header(&mut self, header: &Header) -> Res<LevelId> {
        if self.constant(header.name).is_some() {
            return Err(Fail::Duplicate(header.name));
        }
        check_params(header)?;
        self.check_scope(header, header.ty)?;
        let at = self.open_term(header.ty)?;
        self.sort_of(at, true)
    }

    pub(super) fn check_scope(&self, header: &Header, term: TermId) -> Res<()> {
        let info = self.heap.terms.get(term);
        if !info.closed() || info.has_local() {
            return Err(Fail::Loose);
        }
        if !self.heap.terms.params_declared(term, &header.params) {
            return Err(Fail::Undeclared(header.name));
        }
        Ok(())
    }

    pub(super) fn add(&mut self, header: &Header, kind: Kind) -> Res<()> {
        let (skip, proof) = self.proof_shape(header.ty)?;
        let params = self.params_id(&header.params)?;
        self.declare(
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

    fn proof_shape(&mut self, ty: TermId) -> Res<(u64, Proof)> {
        let mut at = self.open_term(ty)?;
        let mut skip = 0_u64;
        let mut bit = 1_u64;
        while at.as_local().is_none()
            && let Node::Pi(domain, body) = self.node(at.term)
        {
            let domain = self.heap.close(domain, at.env)?;
            if bit != 0 && self.is_prop(domain)? {
                skip |= bit;
            }
            bit = bit.wrapping_shl(1);
            let env = self.open(at.env, body, domain)?;
            at = self.heap.close(body, env)?;
        }
        let sort = self.sort_of(at, false)?;
        let proof = if self.level_zero(sort)? {
            Proof::Always
        } else if self.levels.is_nonzero(sort) {
            Proof::Never
        } else {
            Proof::Maybe
        };
        Ok((skip, proof))
    }

    pub(super) fn admit(&mut self, header: &Header, body: Body) -> Res<()> {
        self.begin();
        let sort = self.check_header(header)?;
        let kind = match body {
            Body::Axiom => {
                self.check_axiom(header)?;
                Kind::Axiom
            }
            Body::Quot(kind) => {
                self.check_quot(header, kind)?;
                Kind::Quot(kind)
            }
            Body::Definition(value, hint) => {
                self.check_value(header, value)?;
                Kind::Definition {
                    value,
                    rank: rank(hint),
                    native: None,
                    method: self.method_arity(value),
                }
            }
            Body::Theorem(value) => {
                if !self.level_zero(sort)? {
                    return Err(Fail::NotProp(header.name));
                }
                self.check_value(header, value)?;
                Kind::Theorem { value }
            }
            Body::Opaque(value) => {
                self.check_value(header, value)?;
                Kind::Opaque
            }
        };
        self.add(header, kind)?;
        if let Body::Definition(value, _) = body
            && let Some((word, native)) = self.certify_native(header, value)
        {
            self.certify(word);
            if let Some(native) = native {
                self.set_native(header.name, native)?;
            }
            self.reset();
        }
        Ok(())
    }

    fn method_arity(&self, value: TermId) -> usize {
        let mut body = value;
        let mut count = 0_usize;
        while let Node::Lam(_, inner) = self.node(body) {
            body = inner;
            count = count.saturating_add(1);
        }
        match self.node(body) {
            Node::Proj { value, .. } if self.node(value) == Node::BVar(0) => count,
            _ => 0,
        }
    }

    fn set_native(&mut self, name: NameId, found: Native) -> Res<()> {
        let &at = self
            .by_name
            .get(super::index(name.0))
            .ok_or(Fail::Invalid)?;
        let at = super::index(at.checked_sub(1).ok_or(Fail::Invalid)?);
        let constant = self.constants.get_mut(at).ok_or(Fail::Invalid)?;
        if let Kind::Definition { native, .. } = &mut constant.kind {
            *native = Some(found);
        }
        Ok(())
    }

    fn check_value(&mut self, header: &Header, value: TermId) -> Res<()> {
        self.check_scope(header, value)?;
        let at = self.open_term(value)?;
        let expected = self.open_term(header.ty)?;
        self.check(at, expected)
    }

    fn has_quot(&self, word: Word, kind: QuotKind) -> bool {
        matches!(self.constant(self.word(word)).map(|c| c.kind), Some(Kind::Quot(k)) if k == kind)
    }

    fn check_quot(&mut self, header: &Header, kind: QuotKind) -> Res<()> {
        let invalid = Err(Fail::Quot(header.name));
        let (word, count) = match kind {
            QuotKind::Type => (Word::Quot, 1),
            QuotKind::Ctor => (Word::QuotMk, 1),
            QuotKind::Lift => (Word::QuotLift, 2),
            QuotKind::Ind => (Word::QuotInd, 1),
        };
        let ready = match kind {
            QuotKind::Type => true,
            QuotKind::Ctor => self.has_quot(Word::Quot, QuotKind::Type),
            QuotKind::Ind => {
                self.has_quot(Word::Quot, QuotKind::Type)
                    && self.has_quot(Word::QuotMk, QuotKind::Ctor)
            }
            QuotKind::Lift => {
                self.has_quot(Word::Quot, QuotKind::Type)
                    && self.has_quot(Word::QuotMk, QuotKind::Ctor)
                    && self.certified(Word::Eq)
            }
        };
        if !self.is(header.name, word) || header.params.len() != count || !ready {
            return invalid;
        }
        let u = self.param(header, 0)?;
        let sort = self.make(Node::Sort(u))?;
        let prop = self.make(Node::Sort(self.levels.zero()))?;
        let alpha = self.var(sort)?;
        let first = self.var(alpha)?;
        let second = self.var(alpha)?;
        let relation = self.bound(&[first, second], prop, false)?;
        let rel = self.var(relation)?;
        if kind == QuotKind::Type {
            let mut results = Vec::from([u]);
            if self.v320 {
                results.push(self.raised(u)?);
            }
            for level in results {
                let result = self.make(Node::Sort(level))?;
                let expected = self.bound(&[alpha, rel], result, false)?;
                if self.equal(header.ty, expected)? {
                    return Ok(());
                }
            }
            return invalid;
        }
        let quot = self.con(self.word(Word::Quot), &[u])?;
        let quot = self.apps(quot, &[alpha, rel])?;
        let mk = self.con(self.word(Word::QuotMk), &[u])?;
        let mk = self.apps(mk, &[alpha, rel])?;
        let expected = match kind {
            QuotKind::Type => return invalid,
            QuotKind::Ctor => self.bound(&[alpha, rel, first], quot, false)?,
            QuotKind::Lift => {
                let v = self.param(header, 1)?;
                let target = self.make(Node::Sort(v))?;
                let beta = self.var(target)?;
                let function = self.bound(&[first], beta, false)?;
                let apply = self.var(function)?;
                let related = self.apps(rel, &[first, second])?;
                let related = self.var(related)?;
                let left = self.app(apply, first)?;
                let right = self.app(apply, second)?;
                let eq = self.con(self.word(Word::Eq), &[v])?;
                let eq = self.apps(eq, &[beta, left, right])?;
                let respects = self.bound(&[first, second, related], eq, false)?;
                let respects = self.var(respects)?;
                let q = self.var(quot)?;
                self.bound(&[alpha, rel, beta, apply, respects, q], beta, false)?
            }
            QuotKind::Ind => {
                let q = self.var(quot)?;
                let motive = self.bound(&[q], prop, false)?;
                let beta = self.var(motive)?;
                let made = self.app(mk, first)?;
                let step = self.app(beta, made)?;
                let step = self.bound(&[first], step, false)?;
                let step = self.var(step)?;
                let goal = self.app(beta, q)?;
                self.bound(&[alpha, rel, beta, step, q], goal, false)?
            }
        };
        if self.equal(header.ty, expected)? {
            return Ok(());
        }
        invalid
    }

    fn raised(&mut self, u: LevelId) -> Res<LevelId> {
        let one = self.levels.succ(self.levels.zero()).ok_or(Fail::Nodes)?;
        self.levels.max(one, u).ok_or(Fail::Nodes)
    }

    fn param(&mut self, header: &Header, at: usize) -> Res<LevelId> {
        let name = *header.params.get(at).ok_or(Fail::Invalid)?;
        self.levels.param(name).ok_or(Fail::Nodes)
    }

    fn check_axiom(&mut self, header: &Header) -> Res<()> {
        let invalid = Err(Fail::Standard(header.name));
        let count = header.params.len();
        let expected = if self.is(header.name, Word::Propext) {
            if count != 0 || !self.certified(Word::Iff) || !self.certified(Word::Eq) {
                return invalid;
            }
            let zero = self.levels.zero();
            let one = self.levels.succ(zero).ok_or(Fail::Nodes)?;
            let prop = self.make(Node::Sort(zero))?;
            let a = self.var(prop)?;
            let b = self.var(prop)?;
            let iff = self.word_app(Word::Iff, &[a, b])?;
            let h = self.var(iff)?;
            let eq = self.con(self.word(Word::Eq), &[one])?;
            let goal = self.apps(eq, &[prop, a, b])?;
            Vec::from([self.bound(&[a, b, h], goal, false)?])
        } else if self.is(header.name, Word::Choice) {
            if count != 1 || !self.certified(Word::Nonempty) {
                return invalid;
            }
            let u = self.param(header, 0)?;
            let sort = self.make(Node::Sort(u))?;
            let alpha = self.var(sort)?;
            let some = self.con(self.word(Word::Nonempty), &[u])?;
            let some = self.app(some, alpha)?;
            let h = self.var(some)?;
            Vec::from([self.bound(&[alpha, h], alpha, false)?])
        } else if self.is(header.name, Word::Sound) {
            if count != 1
                || !self.certified(Word::Eq)
                || !self.has_quot(Word::Quot, QuotKind::Type)
                || !self.has_quot(Word::QuotMk, QuotKind::Ctor)
            {
                return invalid;
            }
            self.sound_types(header)?
        } else {
            return Ok(());
        };
        for ty in expected {
            if self.equal(header.ty, ty)? {
                return Ok(());
            }
        }
        invalid
    }

    fn sound_types(&mut self, header: &Header) -> Res<Vec<TermId>> {
        let u = self.param(header, 0)?;
        let sort = self.make(Node::Sort(u))?;
        let prop = self.make(Node::Sort(self.levels.zero()))?;
        let alpha = self.var(sort)?;
        let a = self.var(alpha)?;
        let b = self.var(alpha)?;
        let relation = self.bound(&[a, b], prop, false)?;
        let rel = self.var(relation)?;
        let related = self.apps(rel, &[a, b])?;
        let h = self.var(related)?;
        let quot = self.con(self.word(Word::Quot), &[u])?;
        let quot = self.apps(quot, &[alpha, rel])?;
        let mk = self.con(self.word(Word::QuotMk), &[u])?;
        let left = self.apps(mk, &[alpha, rel, a])?;
        let right = self.apps(mk, &[alpha, rel, b])?;
        let mut levels = Vec::from([u]);
        if self.v320 {
            levels.push(self.raised(u)?);
        }
        let mut types = Vec::new();
        for level in levels {
            let eq = self.con(self.word(Word::Eq), &[level])?;
            let goal = self.apps(eq, &[quot, left, right])?;
            types.push(self.bound(&[alpha, rel, a, b, h], goal, false)?);
        }
        Ok(types)
    }
}
