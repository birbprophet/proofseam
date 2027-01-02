#[cfg(test)]
#[path = "library_proofs_test.rs"]
mod library_proofs_test;

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use super::constant::{Constant, Form, Inductive, Kind, Native, Proof, Recursor};
use super::fail::{Code, Fail, Res};
use super::source::Source;
use super::table::{index, stacked};
use super::term::{Node, Term, TermId};
use super::words::{WORDS, Word};
use crate::env::QuotKind;
use crate::level::{Level, LevelArena, LevelId, NameId};

const MOST_VISITS: u32 = 64;
const ABSENT: Node = Node::BVar(u32::MAX);

type Domains = BTreeMap<TermId, (Proof, u64)>;

#[derive(Clone, Copy, Debug)]
struct Target {
    depth: usize,
    sort: Option<LevelId>,
}

pub(super) struct Made {
    constant: Constant,
    target: Option<Target>,
    domains: Domains,
}

const MASK_WORDS: usize = 1 << 7;

#[derive(Clone, Debug)]
pub struct Library {
    masked: [u64; MASK_WORDS],
    domains: Domains,
    pub(super) constants: Vec<Constant>,
    targets: Vec<Option<Target>>,
    pub(super) by_name: Vec<u32>,
    pub(super) inductives: Vec<Inductive>,
    pub(super) recursors: Vec<Recursor>,
    pub(super) calls: Vec<TermId>,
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
            masked: [0; MASK_WORDS],
            constants: Vec::new(),
            targets: Vec::new(),
            domains: Domains::new(),
            by_name: Vec::new(),
            inductives: Vec::new(),
            recursors: Vec::new(),
            calls: Vec::new(),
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

    #[inline]
    pub(super) fn may_mask(&self, name: NameId) -> bool {
        let at = index(name.0.wrapping_shr(6)) & MASK_WORDS.wrapping_sub(1);
        self.masked
            .get(at)
            .is_some_and(|word| word.wrapping_shr(name.0) & 1 != 0)
    }

    fn note_mask(&mut self, name: NameId, constant: &Constant) {
        let at = index(name.0.wrapping_shr(6)) & MASK_WORDS.wrapping_sub(1);
        if constant.pmask != 0
            && let Some(word) = self.masked.get_mut(at)
        {
            *word |= 1_u64.wrapping_shl(name.0);
        }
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
            && let Some(constant) = self.constants.get_mut(at)
            && let Kind::Definition { native, .. } = &mut constant.kind
        {
            *native = Some(found);
        }
    }

    fn name(&mut self, name: NameId, at: usize) -> Res<bool> {
        let id = u32::try_from(at.saturating_add(1)).map_err(|_| Fail::Nodes)?;
        let slot = index(name.0);
        if self.by_name.len() <= slot {
            self.by_name.resize(slot.saturating_add(1), 0);
        }
        let entry = self.by_name.get_mut(slot).ok_or(Fail::Invalid)?;
        let fresh = *entry == 0;
        if !fresh {
            self.domains.clear();
        }
        *entry = id;
        Ok(fresh)
    }

    pub(super) fn add(&mut self, name: NameId, made: Made) -> Res<()> {
        if self.name(name, self.constants.len())? {
            self.domains.extend(made.domains);
        }
        self.note_mask(name, &made.constant);
        self.targets.push(made.target);
        self.constants.push(made.constant);
        Ok(())
    }

    pub(super) fn absorb(&mut self, own: Own) -> Res<()> {
        let start = self.constants.len();
        for (name, at) in own.by_name {
            self.name(name, start.saturating_add(at))?;
            if let Some(constant) = own.constants.get(at) {
                self.note_mask(name, constant);
            }
        }
        self.constants.extend(own.constants);
        self.targets.extend(own.targets);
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
        stacked(&self.calls, &own.calls, at).copied()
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
                && (made.proof, made.skip, made.pmask) == (known.proof, known.skip, known.pmask)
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
    targets: Vec<Option<Target>>,
    pub(super) by_name: BTreeMap<NameId, usize>,
    pub(super) inductives: Vec<Inductive>,
    pub(super) recursors: Vec<Recursor>,
    pub(super) calls: Vec<TermId>,
}

impl Own {
    pub(super) fn add(&mut self, name: NameId, made: Made) {
        drop(made.domains);
        self.by_name.insert(name, self.constants.len());
        self.targets.push(made.target);
        self.constants.push(made.constant);
    }

    pub(super) fn clear(&mut self) {
        self.constants.clear();
        self.targets.clear();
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
        found.map_or(ABSENT, Term::node)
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
        stacked(&self.library.inductives, &self.own.inductives, index(at))
    }

    pub(super) fn made(&mut self, params: &[NameId], ty: TermId, kind: Kind) -> Res<Made> {
        let value = match kind {
            Kind::Definition { value, .. } | Kind::Theorem { value } => value,
            _ => ty,
        };
        if !self.owns(ty) || !self.owns(value) {
            return Err(Fail::Invalid.into());
        }
        let mut domains = Domains::new();
        let (skip, pmask, proof, target) = if matches!(kind, Kind::Theorem { .. }) {
            (0, 0, Proof::Always, None)
        } else {
            let (skip, non_dep, proof, target) = self.proofs(ty, &mut domains);
            (skip, self.erasure_mask(kind, non_dep), proof, target)
        };
        self.affordable()?;
        Ok(Made {
            target,
            domains,
            constant: Constant {
                params: self.library.params_id(params)?,
                arity: params.len(),
                ty,
                kind,
                proof,
                skip,
                pmask,
                form: Form::of(self.source, value),
            },
        })
    }

    fn erasure_mask(&self, kind: Kind, non_dep: u64) -> u64 {
        if non_dep == 0 {
            return 0;
        }
        match kind {
            Kind::Axiom | Kind::Opaque => non_dep,
            Kind::Quot(QuotKind::Lift) => non_dep & !0x28_u64,
            Kind::Definition { value, .. } => {
                let mut dead = 0_u64;
                let mut bit = 1_u64;
                let mut cur = value;
                while bit != 0
                    && let Some(term) = self.source.base().get(cur.0)
                    && let Node::Lam(_, inner, _) = term.node()
                {
                    if self
                        .source
                        .base()
                        .get(inner.0)
                        .is_some_and(|body| !body.uses_bound())
                    {
                        dead |= bit;
                    }
                    bit = bit.wrapping_shl(1);
                    cur = inner;
                }
                non_dep & dead
            }
            Kind::Pending
            | Kind::Theorem { .. }
            | Kind::Quot(_)
            | Kind::Inductive(_)
            | Kind::Constructor(_)
            | Kind::Recursor(_) => 0,
        }
    }

    fn proofs(&mut self, ty: TermId, domains: &mut Domains) -> (u64, u64, Proof, Option<Target>) {
        let mut binders = Vec::new();
        let (mut skip, mut non_dep, mut bit) = (0_u64, 0_u64, 1_u64);
        let mut term = ty;
        let tail = loop {
            let node = self.node(term);
            let Node::Pi(domain, body, _) = node else {
                break node;
            };
            if bit != 0 && self.inhabits_prop(domain, &mut binders, domains) == Proof::Always {
                skip |= bit;
                if self
                    .source
                    .base()
                    .get(body.0)
                    .is_some_and(|inner| !inner.uses_bound())
                {
                    non_dep |= bit;
                }
            }
            bit = bit.wrapping_shl(1);
            binders.push(domain);
            term = body;
        };
        let sort = match tail {
            Node::Sort(level) => Some(level),
            _ => None,
        };
        let target = Target {
            depth: binders.len(),
            sort,
        };
        let proof = self.inhabits_prop(term, &mut binders, domains);
        (skip, non_dep, proof, Some(target))
    }

    fn inhabits_prop(
        &mut self,
        ty: TermId,
        binders: &mut Vec<TermId>,
        domains: &mut Domains,
    ) -> Proof {
        let cacheable = self.visible == self.library.constants.len()
            && self.own.constants.is_empty()
            && self.source.base().get(ty.0).is_some_and(Term::closed);
        if cacheable
            && let Some(&(proof, cost)) = domains.get(&ty).or_else(|| self.library.domains.get(&ty))
            && self.meter.steps.saturating_add(cost) <= self.meter.ceiling
        {
            self.meter.spend(cost);
            return proof;
        }
        let start = *self.meter.steps;
        let depth = binders.len();
        let mut term = ty;
        while let Node::Pi(domain, body, _) = self.node(term) {
            binders.push(domain);
            term = body;
        }
        let found = self.tail_in_prop(term, binders);
        binders.truncate(depth);
        if cacheable
            && let Some(proof) = found
            && !self.meter.spent()
        {
            domains.insert(ty, (proof, self.meter.steps.saturating_sub(start)));
        }
        found.unwrap_or(Proof::Maybe)
    }

    fn tail_in_prop(&mut self, term: TermId, binders: &[TermId]) -> Option<Proof> {
        let (mut head, mut count) = (term, 0_usize);
        while let Node::App(f, _, _) = self.node(head) {
            count = count.saturating_add(1);
            head = f;
        }
        Some(match self.node(head) {
            Node::Sort(_) if count == 0 => Proof::Never,
            Node::Const { name, levels } => {
                let constant = *self.constant(name)?;
                let Some(level) = self.constant_sort(name, constant.ty, count) else {
                    return Some(Proof::Maybe);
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
                    return Some(Proof::Maybe);
                };
                self.level_proof(level, None, &mut 0)
            }
            _ => Proof::Maybe,
        })
    }

    fn constant_sort(&mut self, name: NameId, ty: TermId, count: usize) -> Option<LevelId> {
        let target = match self.library.place(name) {
            Some(at) if at < self.visible => self.library.targets.get(at),
            _ => self.own.targets.get(*self.own.by_name.get(&name)?),
        };
        let Some(&Some(target)) = target else {
            return self.sort_after(ty, count);
        };
        let cost = u64::try_from(count.min(target.depth))
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        if self.meter.steps.saturating_add(cost) > self.meter.ceiling {
            return self.sort_after(ty, count);
        }
        self.meter.spend(cost);
        if count == target.depth {
            target.sort
        } else {
            None
        }
    }

    fn sort_after(&mut self, ty: TermId, count: usize) -> Option<LevelId> {
        let mut term = ty;
        for _ in 0..count {
            let Node::Pi(_, body, _) = self.node(term) else {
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
