use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use super::constant::{Constant, Inductive, Kind, Native, Proof, Recursor};
use super::fail::{Code, Fail, Res};
use super::source::Source;
use super::stack::Stack;
use super::table::index;
use super::term::{Node, TermId};
use super::words::{WORDS, Word};
use crate::level::{Level, LevelArena, LevelId, NameId};

const MOST_VISITS: u32 = 64;
const MANY: usize = 1 << 12;
const FEW: usize = 1 << 6;
const ABSENT: Node = Node::BVar(u32::MAX);

#[derive(Clone, Debug)]
pub struct Library {
    pub(super) constants: Stack<Constant, MANY>,
    pub(super) by_name: Stack<u32, MANY>,
    pub(super) inductives: Stack<Inductive, FEW>,
    pub(super) recursors: Stack<Recursor, FEW>,
    pub(super) calls: Stack<TermId, MANY>,
    param_lists: BTreeMap<Vec<NameId>, u32>,
    param_names: Vec<Vec<NameId>>,
    pub(super) known: Vec<NameId>,
    last_word: Option<NameId>,
    certified: Vec<usize>,
    latest: Certified,
}

impl Library {
    pub(super) fn new(known: Vec<NameId>) -> Self {
        Self {
            constants: Stack::new(),
            by_name: Stack::new(),
            inductives: Stack::new(),
            recursors: Stack::new(),
            calls: Stack::new(),
            param_lists: BTreeMap::new(),
            param_names: Vec::new(),
            last_word: known.iter().max().copied(),
            known,
            certified: vec![usize::MAX; WORDS.len()],
            latest: Certified {
                words: 0,
                from: 0,
                until: usize::MAX,
            },
        }
    }

    pub(super) const fn share(&mut self) {
        self.constants.share();
        self.by_name.share();
        self.inductives.share();
        self.recursors.share();
        self.calls.share();
    }

    pub(super) fn word(&self, word: Word) -> NameId {
        self.known
            .get(index(word.at()))
            .copied()
            .unwrap_or(NameId(u32::MAX))
    }

    pub(super) fn is_word(&self, name: NameId) -> bool {
        Some(name) <= self.last_word && self.known.contains(&name)
    }

    #[inline]
    pub(super) fn place(&self, name: NameId) -> Option<usize> {
        let &at = self.by_name.get(index(name.0))?;
        Some(index(at.checked_sub(1)?))
    }

    pub(super) fn params_id(&self, names: &[NameId]) -> Res<u32> {
        let known = self.param_lists.get(names).copied();
        known.ok_or_else(|| Fail::Invalid.into())
    }

    pub(super) fn note_params(&mut self, names: &[NameId]) -> Res<u32> {
        if let Some(&id) = self.param_lists.get(names) {
            return Ok(id);
        }
        let id = u32::try_from(self.param_names.len()).map_err(|_| Fail::Nodes)?;
        self.param_names.push(names.to_vec());
        self.param_lists.insert(names.to_vec(), id);
        Ok(id)
    }

    pub(super) fn params(&self, id: u32) -> Res<&[NameId]> {
        let names = self.param_names.get(index(id)).ok_or(Fail::Invalid)?;
        Ok(names)
    }

    #[cfg(test)]
    pub(super) const fn params_len(&self) -> usize {
        self.param_names.len()
    }

    pub(super) fn certify(&mut self, word: Word) {
        if let Some(slot) = self.certified.get_mut(index(word.at())) {
            *slot = self.constants.len();
        }
        self.latest = self.certified_at(self.constants.len());
    }

    pub(super) fn certified_before(&self, visible: usize) -> Certified {
        if visible >= self.latest.from {
            return self.latest;
        }
        self.certified_at(visible)
    }

    fn certified_at(&self, visible: usize) -> Certified {
        let mut found = Certified {
            words: 0,
            from: 0,
            until: usize::MAX,
        };
        for (at, &since) in (0_u32..).zip(&self.certified) {
            if since <= visible {
                found.words |= 1_u64.wrapping_shl(at);
                found.from = found.from.max(since);
            } else {
                found.until = found.until.min(since);
            }
        }
        found
    }

    pub(super) fn grant(&mut self, name: NameId, found: Native) {
        if let Some(at) = self.place(name)
            && let Some(constant) = self.constants.alter(at)
            && let Kind::Definition { native, .. } = &mut constant.kind
        {
            *native = Some(found);
        }
    }

    fn name(&mut self, name: NameId, at: usize) -> Res<()> {
        let id = u32::try_from(at.saturating_add(1)).map_err(|_| Fail::Nodes)?;
        let slot = index(name.0);
        while self.by_name.len() <= slot {
            self.by_name.push(0);
        }
        *self.by_name.alter(slot).ok_or(Fail::Invalid)? = id;
        Ok(())
    }

    pub(super) fn add(&mut self, name: NameId, constant: Constant) -> Res<()> {
        self.name(name, self.constants.len())?;
        self.constants.push(constant);
        Ok(())
    }

    pub(super) fn absorb(&mut self, own: Own) -> Res<()> {
        let start = self.constants.len();
        for (name, at) in own.by_name {
            self.name(name, start.saturating_add(at))?;
        }
        self.constants.extend(own.constants);
        self.inductives.extend(own.inductives);
        self.recursors.extend(own.recursors);
        self.calls.extend(own.calls);
        Ok(())
    }

    fn calls(&self, own: &Own, (start, count): (usize, usize)) -> Option<Vec<TermId>> {
        let at = start..start.checked_add(count)?;
        at.map(|at| self.call(own, at)).collect()
    }

    pub(super) fn call(&self, own: &Own, at: usize) -> Option<TermId> {
        self.calls.over(&own.calls, at).copied()
    }

    pub(super) fn holds(&self, own: &Own, from: usize) -> bool {
        own.by_name.iter().all(|(&name, &at)| {
            let place = from.saturating_add(at);
            let (Some(made), Some(known)) = (own.constants.get(at), self.constants.get(place))
            else {
                return false;
            };
            let same = match (made.kind, known.kind) {
                (Kind::Inductive(made), Kind::Inductive(known)) => {
                    let made = index(made).checked_sub(self.inductives.len());
                    made.and_then(|at| own.inductives.get(at))
                        .is_some_and(|made| self.inductives.get(index(known)) == Some(made))
                }
                (Kind::Recursor(made), Kind::Recursor(known)) => {
                    let made = index(made).checked_sub(self.recursors.len());
                    let made = made.and_then(|at| own.recursors.get(at));
                    made.zip(self.recursors.get(index(known)))
                        .is_some_and(|(made, known)| self.same_recursor(own, made, known))
                }
                (Kind::Constructor(made), Kind::Constructor(known)) => made == known,
                _ => false,
            };
            same && self.place(name) == Some(place)
                && (made.params, made.arity, made.ty) == (known.params, known.arity, known.ty)
                && (made.proof, made.skip) == (known.proof, known.skip)
        })
    }

    fn same_recursor(&self, own: &Own, made: &Recursor, known: &Recursor) -> bool {
        let plain = (made.prefix, made.major, made.params, made.k, made.induct)
            == (
                known.prefix,
                known.major,
                known.params,
                known.k,
                known.induct,
            );
        plain
            && (made.eta, made.proof) == (known.eta, known.proof)
            && made.rules.len() == known.rules.len()
            && made.rules.iter().zip(&known.rules).all(|(made, known)| {
                (made.ctor, made.fields, made.minor) == (known.ctor, known.fields, known.minor)
                    && self.calls(own, made.calls).is_some()
                    && self.calls(own, made.calls) == self.calls(own, known.calls)
            })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Certified {
    pub(super) words: u64,
    pub(super) from: usize,
    pub(super) until: usize,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Own {
    pub(super) constants: Vec<Constant>,
    pub(super) by_name: BTreeMap<NameId, usize>,
    pub(super) inductives: Vec<Inductive>,
    pub(super) recursors: Vec<Recursor>,
    pub(super) calls: Vec<TermId>,
}

impl Own {
    pub(super) fn add(&mut self, name: NameId, constant: Constant) {
        self.by_name.insert(name, self.constants.len());
        self.constants.push(constant);
    }

    pub(super) fn clear(&mut self) {
        self.constants.clear();
        self.by_name.clear();
        self.inductives.clear();
        self.recursors.clear();
        self.calls.clear();
    }

    #[cold]
    #[inline(never)]
    pub(super) fn constant(&self, name: NameId) -> Option<&Constant> {
        self.constants.get(*self.by_name.get(&name)?)
    }

    pub(super) fn constant_mut(&mut self, name: NameId) -> Option<&mut Constant> {
        self.constants.get_mut(*self.by_name.get(&name)?)
    }
}

#[derive(Debug)]
pub(super) struct Meter<'a> {
    pub(super) steps: &'a mut u64,
    pub(super) ceiling: u64,
}

impl Meter<'_> {
    pub(super) const fn spend(&mut self, cost: u64) {
        *self.steps = self.steps.saturating_add(cost);
    }

    pub(super) const fn spent(&self) -> bool {
        *self.steps > self.ceiling
    }
}

pub(super) struct Draft<'a> {
    pub(super) library: &'a Library,
    pub(super) visible: usize,
    pub(super) own: &'a mut Own,
    pub(super) source: &'a Source,
    pub(super) levels: &'a LevelArena,
    pub(super) meter: Meter<'a>,
}

impl Draft<'_> {
    pub(super) fn node(&mut self, at: TermId) -> Node {
        self.meter.spend(1);
        if self.meter.spent() {
            return ABSENT;
        }
        let found = self.source.base().get(at.0);
        found.map_or(ABSENT, |term| term.node)
    }

    pub(super) const fn affordable(&self) -> Res<()> {
        if self.meter.spent() {
            return Err(Code::STEPS);
        }
        Ok(())
    }

    pub(super) fn owns(&self, at: TermId) -> bool {
        self.source.owns(at)
    }

    pub(super) fn constant(&self, name: NameId) -> Option<&Constant> {
        match self.library.place(name) {
            Some(at) if at < self.visible => self.library.constants.get(at),
            _ => self.own.constant(name),
        }
    }

    pub(super) fn inductive(&self, name: NameId) -> Option<&Inductive> {
        let Kind::Inductive(at) = self.constant(name)?.kind else {
            return None;
        };
        let known = &self.library.inductives;
        known.over(&self.own.inductives, index(at))
    }

    pub(super) fn made(&mut self, params: &[NameId], ty: TermId, kind: Kind) -> Res<Constant> {
        let value = match kind {
            Kind::Definition { value, .. } | Kind::Theorem { value } => value,
            _ => ty,
        };
        if !self.owns(ty) || !self.owns(value) {
            return Err(Fail::Invalid.into());
        }
        let (skip, proof) = if matches!(kind, Kind::Theorem { .. }) {
            (0, Proof::Always)
        } else {
            self.proofs(ty)
        };
        self.affordable()?;
        Ok(Constant {
            params: self.library.params_id(params)?,
            arity: params.len(),
            ty,
            kind,
            proof,
            skip,
        })
    }

    fn proofs(&mut self, ty: TermId) -> (u64, Proof) {
        let mut binders = Vec::new();
        let (mut skip, mut bit) = (0_u64, 1_u64);
        let mut term = ty;
        while let Node::Pi(domain, body) = self.node(term) {
            if bit != 0 && self.inhabits_prop(domain, &mut binders) == Proof::Always {
                skip |= bit;
            }
            bit = bit.wrapping_shl(1);
            binders.push(domain);
            term = body;
        }
        let proof = self.inhabits_prop(term, &mut binders);
        (skip, proof)
    }

    fn inhabits_prop(&mut self, ty: TermId, binders: &mut Vec<TermId>) -> Proof {
        let depth = binders.len();
        let mut term = ty;
        while let Node::Pi(domain, body) = self.node(term) {
            binders.push(domain);
            term = body;
        }
        let found = self.tail_in_prop(term, binders);
        binders.truncate(depth);
        found
    }

    fn tail_in_prop(&mut self, term: TermId, binders: &[TermId]) -> Proof {
        let (mut head, mut count) = (term, 0_usize);
        while let Node::App(f, _) = self.node(head) {
            count = count.saturating_add(1);
            head = f;
        }
        match self.node(head) {
            Node::Sort(_) if count == 0 => Proof::Never,
            Node::Const { name, levels } => {
                let Some(&constant) = self.constant(name) else {
                    return Proof::Maybe;
                };
                let Some(level) = self.sort_after(constant.ty, count) else {
                    return Proof::Maybe;
                };
                let library = self.library;
                let names = library.params(constant.params).unwrap_or_default();
                self.level_proof(level, Some((names, levels)), &mut 0)
            }
            Node::BVar(idx) => {
                let place = binders.len().checked_sub(index(idx).saturating_add(1));
                let Some(level) = place
                    .and_then(|at| binders.get(at))
                    .and_then(|&ty| self.sort_after(ty, count))
                else {
                    return Proof::Maybe;
                };
                self.level_proof(level, None, &mut 0)
            }
            _ => Proof::Maybe,
        }
    }

    fn sort_after(&mut self, ty: TermId, count: usize) -> Option<LevelId> {
        let mut term = ty;
        for _ in 0..count {
            let Node::Pi(_, body) = self.node(term) else {
                return None;
            };
            term = body;
        }
        match self.node(term) {
            Node::Sort(level) => Some(level),
            _ => None,
        }
    }

    fn level_proof(
        &mut self,
        level: LevelId,
        bound: Option<(&[NameId], u32)>,
        visits: &mut u32,
    ) -> Proof {
        *visits = visits.saturating_add(1);
        if self.levels.is_always_zero(level) {
            return Proof::Always;
        }
        if self.levels.is_nonzero(level) {
            return Proof::Never;
        }
        if *visits > MOST_VISITS {
            return Proof::Maybe;
        }
        match self.levels.get(level) {
            Some(Level::Param(name)) => {
                let Some((names, list)) = bound else {
                    return Proof::Maybe;
                };
                self.meter
                    .spend(u64::try_from(names.len()).unwrap_or(u64::MAX));
                let place = names.iter().position(|&own| own == name);
                let args = self.source.meta().levels(list);
                match place.and_then(|at| args.get(at)) {
                    Some(&arg) if args.len() == names.len() => self.level_proof(arg, None, visits),
                    _ => Proof::Maybe,
                }
            }
            Some(Level::Max(a, b)) => {
                let first = self.level_proof(a, bound, visits);
                let second = self.level_proof(b, bound, visits);
                match (first, second) {
                    (Proof::Never, _) | (_, Proof::Never) => Proof::Never,
                    (Proof::Always, Proof::Always) => Proof::Always,
                    _ => Proof::Maybe,
                }
            }
            Some(Level::IMax(_, b)) => self.level_proof(b, bound, visits),
            _ => Proof::Maybe,
        }
    }
}
