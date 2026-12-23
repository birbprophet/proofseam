use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::decl::{Header, check_params};
use super::state::{
    Core, Ctor, Fail, Inductive, Kind, Proof, Reason, Recursor, Res, Rule, Traits, Word,
};
use super::table::index;
use super::term::{Node, TermId};
use crate::env::InductiveFlags;
use crate::level::{LevelId, NameId, NameTable};

#[derive(Clone, Debug)]
pub(super) struct TypeDecl {
    pub(super) header: Header,
    pub(super) params: u32,
    pub(super) indices: u32,
    pub(super) nested: u32,
    pub(super) all: Vec<NameId>,
    pub(super) ctors: Vec<NameId>,
    pub(super) recursive: bool,
    pub(super) reflexive: bool,
    pub(super) flags: InductiveFlags,
}

#[derive(Clone, Debug)]
pub(super) struct CtorDecl {
    pub(super) header: Header,
    pub(super) induct: NameId,
    pub(super) cidx: u32,
    pub(super) params: u32,
    pub(super) fields: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RuleDecl {
    pub(super) ctor: NameId,
    pub(super) fields: u32,
    pub(super) rhs: TermId,
}

#[derive(Clone, Debug)]
pub(super) struct RecDecl {
    pub(super) header: Header,
    pub(super) all: Vec<NameId>,
    pub(super) params: u32,
    pub(super) indices: u32,
    pub(super) motives: u32,
    pub(super) minors: u32,
    pub(super) rules: Vec<RuleDecl>,
    pub(super) k: bool,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Block {
    pub(super) types: Vec<TypeDecl>,
    pub(super) ctors: Vec<CtorDecl>,
    pub(super) recs: Vec<RecDecl>,
}

struct Case {
    name: NameId,
    fields: Vec<TermId>,
    sorts: Vec<LevelId>,
    mentions: bool,
    result: Vec<TermId>,
    value: TermId,
    calls: Vec<Call>,
    singleton: bool,
}

struct Call {
    target: usize,
    binders: Vec<TermId>,
    args: Vec<TermId>,
}

struct Member {
    name: NameId,
    base: TermId,
    indices: Vec<TermId>,
    cases: Vec<Case>,
}

struct Family<'a> {
    block: &'a Block,
    pending: Vec<NameId>,
    params: Vec<TermId>,
    level: LevelId,
    members: Vec<Member>,
}

#[derive(Clone, Copy)]
struct Shape {
    v320: bool,
    traits: Traits,
}

impl Shape {
    const fn large(self) -> bool {
        self.traits.has(Traits::LARGE)
    }

    const fn ruled(self) -> bool {
        !self.v320 || self.large()
    }
}

const fn declared(flags: InductiveFlags) -> Traits {
    match flags {
        InductiveFlags::V310 => Traits(0),
        InductiveFlags::V320 {
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
        } => Traits(0)
            .with(Traits::IMPREDICATIVE, is_impredicative)
            .with(Traits::K, is_k)
            .with(Traits::PROJECTIONS, has_projections)
            .with(Traits::ETA, has_eta)
            .with(Traits::LARGE, has_large_elim),
    }
}

fn require(valid: bool, reason: Reason) -> Res<()> {
    if valid {
        Ok(())
    } else {
        Err(Fail::Inductive(reason).into())
    }
}

fn count(n: usize) -> Res<u32> {
    u32::try_from(n).map_err(|_| Fail::Nodes.into())
}

impl Core {
    pub(super) fn admit_family(&mut self, names: &mut NameTable, block: &Block) -> Res<()> {
        self.begin();
        self.caches.begin_pending();
        self.declared = self.constants.len();
        let certified = self.check_family(names, block);
        self.declared = usize::MAX;
        self.caches.end_pending();
        if let Some(word) = certified? {
            self.certify(word);
            self.reset();
        }
        Ok(())
    }

    fn check_family(&mut self, names: &mut NameTable, block: &Block) -> Res<Option<Word>> {
        let first = block
            .types
            .first()
            .ok_or(Fail::Inductive(Reason::EmptyFamily))?;
        let fresh: BTreeSet<NameId> = block
            .types
            .iter()
            .map(|t| t.header.name)
            .chain(block.ctors.iter().map(|c| c.header.name))
            .chain(block.recs.iter().map(|r| r.header.name))
            .collect();
        let total = block
            .types
            .len()
            .saturating_add(block.ctors.len())
            .saturating_add(block.recs.len());
        require(fresh.len() == total, Reason::DuplicateDeclaration)?;
        for decl in &block.types {
            self.check_header(&decl.header)?;
        }
        for decl in &block.types {
            self.add(&decl.header, Kind::Pending)?;
        }
        let mut family = self.open_family(block, first)?;
        let mut constructors = Vec::new();
        for decl in &block.ctors {
            self.check_header(&decl.header)?;
            constructors.push(Ctor {
                induct: decl.induct,
                cidx: decl.cidx,
                params: index(decl.params),
                fields: index(decl.fields),
            });
        }
        for (decl, &ctor) in block.ctors.iter().zip(&constructors) {
            self.add(&decl.header, Kind::Constructor(ctor))?;
        }
        let recursive = family.cases(self)?;
        let shape = family.shape(self, recursive)?;
        let word = family.primitive(self)?;
        family.recursors(self, names, shape)?;
        self.install(block, shape)?;
        Ok(word)
    }

    fn install(&mut self, block: &Block, shape: Shape) -> Res<()> {
        for (at, decl) in block.types.iter().enumerate() {
            let traits = match decl.flags {
                InductiveFlags::V320 { .. } => declared(decl.flags),
                InductiveFlags::V310 => Traits((shape.traits.0 | Traits::ETA.0) ^ Traits::ETA.0)
                    .with(Traits::ETA, shape.traits.has(Traits::ETA) && at == 0)
                    .with(
                        Traits::PROJECTIONS,
                        decl.ctors.len() == 1 && decl.indices == 0,
                    ),
            };
            let mut result = decl.header.ty;
            while let Node::Pi(_, body) = self.node(result) {
                result = body;
            }
            let sort = match self.node(result) {
                Node::Sort(level) => Some(level),
                _ => None,
            };
            let proof = match sort {
                Some(level) if self.levels.is_always_zero(level) => Proof::Always,
                Some(level) if self.levels.is_nonzero(level) => Proof::Never,
                _ => Proof::Maybe,
            };
            let info = Inductive {
                params: index(decl.params),
                indices: index(decl.indices),
                ctors: decl.ctors.clone(),
                all: decl.all.clone(),
                traits: traits.with(Traits::GUARDED, !shape.v320 && proof != Proof::Never),
                proof,
            };
            let id = count(self.inductives.len())?;
            self.inductives.push(info);
            let slot = *self
                .by_name
                .get(index(decl.header.name.0))
                .ok_or(Fail::Invalid)?;
            self.constants
                .get_mut(index(slot.checked_sub(1).ok_or(Fail::Invalid)?))
                .ok_or(Fail::Invalid)?
                .kind = Kind::Inductive(id);
        }
        for decl in &block.recs {
            let prefix = index(decl.params)
                .saturating_add(index(decl.motives))
                .saturating_add(index(decl.minors));
            let induct = self.major_name(decl)?;
            let (eta, proof) = self.inductive(induct).map_or((false, Proof::Maybe), |i| {
                (i.traits.has(Traits::ETA), i.proof)
            });
            let id = count(self.recursors.len())?;
            let mut rules = Vec::with_capacity(decl.rules.len());
            for rule in &decl.rules {
                rules.push(self.compile_rule(rule, prefix)?);
            }
            self.recursors.push(Recursor {
                prefix,
                major: prefix.saturating_add(index(decl.indices)),
                params: index(decl.params),
                rules,
                k: decl.k,
                induct,
                eta,
                proof,
            });
            self.add(&decl.header, Kind::Recursor(id))?;
        }
        Ok(())
    }

    fn compile_rule(&mut self, rule: &RuleDecl, prefix: usize) -> Res<Rule> {
        let fields = index(rule.fields);
        let total = prefix.saturating_add(fields);
        let mut body = rule.rhs;
        for _ in 0..total {
            let Node::Lam(_, inner) = self.node(body) else {
                return Err(Fail::Invalid.into());
            };
            body = inner;
        }
        let (head, args) = self.unwind(body);
        let Node::BVar(minor) = self.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let (plain, calls) = args.split_at_checked(fields).ok_or(Fail::Invalid)?;
        for (var, idx) in plain.iter().rev().zip(0..) {
            if self.node(*var) != Node::BVar(idx) {
                return Err(Fail::Invalid.into());
            }
        }
        let start = self.calls.len();
        if !calls.iter().all(|&call| self.heap.terms.owns(call)) {
            return Err(Fail::Invalid.into());
        }
        self.calls.extend(calls);
        Ok(Rule {
            ctor: rule.ctor,
            fields,
            minor: total
                .checked_sub(index(minor))
                .and_then(|at| at.checked_sub(1))
                .filter(|&at| at < prefix)
                .ok_or(Fail::Invalid)?,
            calls: (start, calls.len()),
        })
    }

    fn major_name(&self, decl: &RecDecl) -> Res<NameId> {
        let skip = decl
            .params
            .saturating_add(decl.motives)
            .saturating_add(decl.minors)
            .saturating_add(decl.indices);
        let mut ty = decl.header.ty;
        for _ in 0..skip {
            let Node::Pi(_, body) = self.node(ty) else {
                return Err(Fail::Invalid.into());
            };
            ty = body;
        }
        let Node::Pi(domain, _) = self.node(ty) else {
            return Err(Fail::Invalid.into());
        };
        match self.node(self.unwind(domain).0) {
            Node::Const { name, .. } => Ok(name),
            _ => Err(Fail::Invalid.into()),
        }
    }

    fn open_family<'a>(&mut self, block: &'a Block, first: &TypeDecl) -> Res<Family<'a>> {
        let (params, _) = {
            let ty = self.imported(first.header.ty)?;
            self.telescope(ty, first.params)?
        };
        let mut levels = Vec::new();
        for &name in &first.header.params {
            levels.push(self.levels.param(name).ok_or(Fail::Nodes)?);
        }
        let all: Vec<NameId> = block.types.iter().map(|t| t.header.name).collect();
        let mut result = None;
        let mut members = Vec::new();
        let mut constructors = block.ctors.iter();
        for decl in &block.types {
            require(
                decl.all == all
                    && decl.header.params == first.header.params
                    && decl.params == first.params
                    && decl.nested == first.nested,
                Reason::InconsistentMutualFamily,
            )?;
            let head = self.con(decl.header.name, &levels)?;
            let base = self.apps(head, &params)?;
            self.type_of(base)?;
            let tail = self.declared_type(base)?;
            let (indices, sort) = self.telescope(tail, decl.indices)?;
            let Node::Sort(level) = self.node(sort) else {
                return Err(Fail::Inductive(Reason::InvalidIndexTelescope).into());
            };
            require(
                self.levels_equal(*result.get_or_insert(level), level)?,
                Reason::InconsistentResultUniverses,
            )?;
            for (at, &name) in decl.ctors.iter().enumerate() {
                let ctor = constructors
                    .next()
                    .ok_or(Fail::Inductive(Reason::MissingConstructor))?;
                require(
                    ctor.header.name == name
                        && ctor.induct == decl.header.name
                        && ctor.cidx == count(at)?
                        && ctor.params == decl.params
                        && ctor.header.params == decl.header.params,
                    Reason::ConstructorMetadataMismatch,
                )?;
            }
            members.push(Member {
                name: decl.header.name,
                base,
                indices,
                cases: Vec::new(),
            });
        }
        require(constructors.next().is_none(), Reason::ExtraConstructor)?;
        Ok(Family {
            block,
            pending: all,
            params,
            level: result.ok_or(Fail::Invalid)?,
            members,
        })
    }

    fn telescope(&mut self, mut ty: TermId, arity: u32) -> Res<(Vec<TermId>, TermId)> {
        let mut vars = Vec::new();
        for _ in 0..arity {
            self.tick()?;
            ty = self.reduce(ty)?;
            let Node::Pi(domain, body) = self.node(ty) else {
                return Err(Fail::Inductive(Reason::TruncatedTelescope).into());
            };
            let var = self.binder(domain)?;
            vars.push(var);
            ty = self.instantiated(body, var)?;
        }
        Ok((vars, self.reduce(ty)?))
    }

    fn binder(&mut self, mut domain: TermId) -> Res<TermId> {
        loop {
            let (head, args) = self.unwind(domain);
            let Node::Const { name, .. } = self.node(head) else {
                break;
            };
            let inner = match args.as_slice() {
                [inner] if self.is(name, Word::OutParam) || self.is(name, Word::SemiOutParam) => {
                    *inner
                }
                [inner, _] if self.is(name, Word::OptParam) || self.is(name, Word::AutoParam) => {
                    *inner
                }
                _ => break,
            };
            if !self.equal(domain, inner)? {
                break;
            }
            domain = inner;
        }
        self.var(domain)
    }

    fn mentions(&mut self, root: TermId, names: &[NameId]) -> Res<bool> {
        let mut todo = Vec::from([root]);
        let mut seen = BTreeSet::new();
        while let Some(term) = todo.pop() {
            if !seen.insert(term) {
                continue;
            }
            self.tick()?;
            match self.node(term) {
                Node::Const { name, .. } => {
                    if names.contains(&name) {
                        return Ok(true);
                    }
                }
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
                Node::Let(a, b, c) => todo.extend([a, b, c]),
                Node::Proj { value, .. } => todo.push(value),
                Node::BVar(_)
                | Node::FVar { .. }
                | Node::Sort(_)
                | Node::Nat(_)
                | Node::Str(_)
                | Node::Bytes(_) => {}
            }
        }
        Ok(false)
    }

    fn exact(&mut self, actual: TermId, expected: TermId, reason: Reason) -> Res<()> {
        let mut todo = Vec::from([(actual, expected)]);
        let mut seen = BTreeSet::new();
        while let Some((a, b)) = todo.pop() {
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            self.tick()?;
            match (self.node(a), self.node(b)) {
                (Node::Lam(first, second), Node::Lam(third, last))
                | (Node::Pi(first, second), Node::Pi(third, last))
                | (Node::App(first, second), Node::App(third, last)) => {
                    todo.extend([(first, third), (second, last)]);
                }
                (Node::Let(ty, value, body), Node::Let(other, bound, inner)) => {
                    todo.extend([(ty, other), (value, bound), (body, inner)]);
                }
                (Node::Sort(u), Node::Sort(v)) => require(self.levels_equal(u, v)?, reason)?,
                (
                    Node::Const { name, levels },
                    Node::Const {
                        name: other,
                        levels: others,
                    },
                ) => require(name == other && self.lists_equal(levels, others)?, reason)?,
                (
                    Node::Proj { name, idx, value },
                    Node::Proj {
                        name: other,
                        idx: at,
                        value: inner,
                    },
                ) if name == other && idx == at => todo.push((value, inner)),
                _ => return Err(Fail::Inductive(reason).into()),
            }
        }
        Ok(())
    }
}

impl Family<'_> {
    fn free(&self, core: &mut Core, term: TermId) -> Res<()> {
        require(
            !core.mentions(term, &self.pending)?,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        )
    }

    fn split(&self, core: &mut Core, term: TermId) -> Res<(TermId, Vec<TermId>)> {
        let (head, args) = core.unwind(term);
        let Node::Const { name, .. } = core.node(head) else {
            return Err(Fail::Inductive(Reason::ExpectedInductiveApplication).into());
        };
        let params = if self.pending.contains(&name) {
            self.params.len()
        } else if let Some(info) = core.inductive(name) {
            info.params
        } else {
            return Err(
                Fail::Inductive(Reason::NonPositiveOccurrenceUnderUnknownTypeFormer).into(),
            );
        };
        let (params, indices) = args
            .split_at_checked(params)
            .ok_or(Fail::Inductive(Reason::MissingParameters))?;
        for &arg in indices {
            self.free(core, arg)?;
        }
        Ok((core.apps(head, params)?, indices.to_vec()))
    }

    fn cases(&mut self, core: &mut Core) -> Res<bool> {
        let roots = self.block.types.len();
        let mut at = 0;
        let mut recursive = false;
        let mut reflexive = false;
        while at < self.members.len() {
            let member = self.members.get(at).ok_or(Fail::Invalid)?;
            let (name, base) = (member.name, member.base);
            let ctors = match self.block.types.get(at) {
                Some(decl) => decl.ctors.clone(),
                None => core.inductive(name).ok_or(Fail::Invalid)?.ctors.clone(),
            };
            let mut cases = Vec::new();
            for ctor in ctors {
                let case = self.case(core, base, ctor)?;
                recursive |= !case.calls.is_empty();
                reflexive |= case.calls.iter().any(|call| !call.binders.is_empty());
                cases.push(case);
            }
            self.members.get_mut(at).ok_or(Fail::Invalid)?.cases = cases;
            at = at.saturating_add(1);
        }
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(self.members.len().saturating_sub(roots))? == nested,
            Reason::NestedFamilyCountMismatch,
        )?;
        for decl in &self.block.types {
            require(decl.recursive == recursive, Reason::IncorrectRecursiveFlag)?;
            require(
                decl.flags != InductiveFlags::V310 || decl.reflexive == reflexive,
                Reason::IncorrectReflexiveFlag,
            )?;
        }
        Ok(recursive)
    }

    fn case(&mut self, core: &mut Core, base: TermId, ctor: NameId) -> Res<Case> {
        let (head, params) = core.unwind(base);
        let Node::Const { levels, .. } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid.into());
        };
        let head = core.con(ctor, &levels)?;
        let applied = core.apps(head, &params)?;
        let mut ty = core.declared_type(head)?;
        for &param in &params {
            let pi = core.reduce(ty)?;
            let Node::Pi(domain, body) = core.node(pi) else {
                return Err(Fail::Inductive(Reason::ConstructorMissingParameter).into());
            };
            let expected = core.type_of(param)?;
            require(
                core.equal(domain, expected)?,
                Reason::ConstructorParameterTypeMismatch,
            )?;
            ty = core.instantiated(body, param)?;
        }
        let (fields, target) = core.telescope(ty, count(shape.fields)?)?;
        let (target, result) = self.split(core, target)?;
        require(
            target == base,
            Reason::WrongConstructorResultOrNonuniformParameters,
        )?;
        let mut case = Case {
            name: ctor,
            sorts: Vec::new(),
            mentions: false,
            result,
            value: core.apps(applied, &fields)?,
            calls: Vec::new(),
            singleton: true,
            fields,
        };
        for at in 0..case.fields.len() {
            let field = *case.fields.get(at).ok_or(Fail::Invalid)?;
            let domain = core.var_type(field)?;
            self.discover(core, domain)?;
            let sort = core.sort_term(domain)?;
            case.singleton &= core.level_zero(sort)? || case.result.contains(&field);
            case.sorts.push(sort);
            if core.mentions(domain, &self.pending)? {
                case.mentions = true;
                let call = self.call(core, field, domain)?;
                case.calls.push(call);
            }
        }
        Ok(case)
    }

    fn call(&mut self, core: &mut Core, field: TermId, domain: TermId) -> Res<Call> {
        let mut binders = Vec::new();
        let mut ty = core.reduce(domain)?;
        while let Node::Pi(domain, body) = core.node(ty) {
            self.free(core, domain)?;
            let var = core.binder(domain)?;
            binders.push(var);
            let next = core.instantiated(body, var)?;
            ty = core.reduce(next)?;
        }
        let (base, mut args) = self.split(core, ty)?;
        let target = match self.members.iter().position(|m| m.base == base) {
            Some(at) => at,
            None => self.nested(core, base)?,
        };
        require(
            self.members.get(target).ok_or(Fail::Invalid)?.indices.len() == args.len(),
            Reason::RecursiveIndexCountMismatch,
        )?;
        args.push(core.apps(field, &binders)?);
        Ok(Call {
            target,
            binders,
            args,
        })
    }

    fn discover(&mut self, core: &mut Core, root: TermId) -> Res<()> {
        let mut todo = Vec::from([root]);
        let mut seen = BTreeSet::new();
        while let Some(term) = todo.pop() {
            if !seen.insert(term) {
                continue;
            }
            core.tick()?;
            match core.node(term) {
                Node::App(..) => {
                    let (head, args) = core.unwind(term);
                    if let Node::Const { name, .. } = core.node(head)
                        && let Some(params) = core.inductive(name).map(|i| i.params)
                        && let Some(params) = args.get(..params)
                    {
                        let mut found = false;
                        for &param in params {
                            found |= core.mentions(param, &self.pending)?;
                        }
                        if found {
                            let base = core.apps(head, params)?;
                            self.nested(core, base)?;
                            continue;
                        }
                    }
                    todo.extend(args.iter().rev());
                    todo.push(head);
                }
                Node::Lam(ty, body) | Node::Pi(ty, body) => todo.extend([body, ty]),
                Node::Let(ty, value, body) => todo.extend([body, value, ty]),
                Node::Proj { value, .. } => todo.push(value),
                _ => {}
            }
        }
        Ok(())
    }

    fn nested(&mut self, core: &mut Core, base: TermId) -> Res<usize> {
        let (head, params) = core.unwind(base);
        let Node::Const { name, levels } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let info = core
            .inductive(name)
            .ok_or(Fail::Inductive(Reason::NonuniformRecursiveApplication))?;
        require(
            info.params == params.len(),
            Reason::NestedFamilyParameterMismatch,
        )?;
        let mut target = None;
        for sibling in info.all.clone() {
            let info = core
                .inductive(sibling)
                .ok_or(Fail::Inductive(Reason::NestedMemberNotInductive))?;
            require(
                info.params == params.len(),
                Reason::NestedFamilyParameterMismatch,
            )?;
            let indices = count(info.indices)?;
            let head = core.con(sibling, &levels)?;
            let base = core.apps(head, &params)?;
            let at = match self.members.iter().position(|m| m.base == base) {
                Some(at) => at,
                None => self.add_nested(core, sibling, base, indices)?,
            };
            if sibling == name {
                target = Some(at);
            }
        }
        target.ok_or_else(|| Fail::Inductive(Reason::NestedMemberMissing).into())
    }

    fn add_nested(
        &mut self,
        core: &mut Core,
        name: NameId,
        base: TermId,
        indices: u32,
    ) -> Res<usize> {
        let at = self.members.len();
        let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(extra)? <= nested && at < self.block.recs.len(),
            Reason::UnexpectedNestedInductive,
        )?;
        let closed = core.bound(&self.params, base, true)?;
        require(
            !core.heap.terms.get(closed).has_local(),
            Reason::NestedParameterCapturesALocalField,
        )?;
        core.type_of(base)?;
        let tail = core.declared_type(base)?;
        let (indices, sort) = core.telescope(tail, indices)?;
        for &var in &indices {
            let domain = core.var_type(var)?;
            self.free(core, domain)?;
        }
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Invalid.into());
        };
        require(
            core.levels_equal(level, self.level)?,
            Reason::NestedUniverseMismatch,
        )?;
        self.members.push(Member {
            name,
            base,
            indices,
            cases: Vec::new(),
        });
        Ok(at)
    }

    const fn singleton(&self) -> bool {
        match self.members.as_slice() {
            [member] => match member.cases.as_slice() {
                [] => true,
                [case] => case.singleton,
                _ => false,
            },
            _ => false,
        }
    }

    fn predicative(&self, core: &mut Core) -> Res<bool> {
        for case in self.members.iter().flat_map(|m| &m.cases) {
            for &sort in &case.sorts {
                if !core.level_leq(sort, self.level)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn shape(&self, core: &mut Core, recursive: bool) -> Res<Shape> {
        let first = self.block.types.first().ok_or(Fail::Invalid)?;
        let zero = core.level_zero(self.level)?;
        let nonzero = core.levels.is_nonzero(self.level);
        let predicative = self.predicative(core)?;
        require(
            predicative || zero,
            Reason::FieldUniverseExceedsInductiveUniverse,
        )?;
        let single = self.members.len() == 1;
        let member = self.members.first().ok_or(Fail::Invalid)?;
        let empty = matches!(member.cases.as_slice(), [case] if case.fields.is_empty());
        if first.flags == InductiveFlags::V310 {
            require(
                nonzero || zero || self.singleton(),
                Reason::UniverseMaySpecializeToProp,
            )?;
            require(
                self.block
                    .types
                    .iter()
                    .all(|t| t.flags == InductiveFlags::V310),
                Reason::MixedInductiveFlagFormats,
            )?;
            return Ok(Shape {
                v320: false,
                traits: Traits(0)
                    .with(Traits::LARGE, nonzero || self.singleton())
                    .with(Traits::K, single && zero && empty)
                    .with(
                        Traits::ETA,
                        self.block.types.len() == 1
                            && member.cases.len() == 1
                            && member.indices.is_empty()
                            && !recursive
                            && predicative,
                    )
                    .with(Traits::IMPREDICATIVE, !predicative),
            });
        }
        let mut shared = None;
        for (at, decl) in self.block.types.iter().enumerate() {
            let InductiveFlags::V320 {
                is_impredicative: impredicative,
                is_k: k,
                has_projections: projections,
                has_eta: eta,
                has_large_elim: large,
            } = decl.flags
            else {
                return Err(Fail::Inductive(Reason::MixedInductiveFlagFormats).into());
            };
            let own = self.members.get(at).ok_or(Fail::Invalid)?;
            require(!impredicative || zero, Reason::IncorrectImpredicativityFlag)?;
            require(
                impredicative || predicative,
                Reason::FieldUniverseExceedsInductiveUniverse,
            )?;
            require(
                !projections || (own.cases.len() == 1 && own.indices.is_empty() && !impredicative),
                Reason::IncorrectProjectionsFlag,
            )?;
            require(
                !eta || (projections && !own.cases.iter().any(|c| c.mentions) && !recursive),
                Reason::IncorrectEtaFlag,
            )?;
            require(!k || (single && zero && empty), Reason::IncorrectKLikeFlag)?;
            require(
                !large
                    || nonzero
                    || (single && !impredicative && (own.cases.is_empty() || eta || k)),
                Reason::IncorrectLargeEliminationFlag,
            )?;
            let traits = declared(decl.flags);
            let known = *shared.get_or_insert(traits);
            require(
                [Traits::LARGE, Traits::IMPREDICATIVE, Traits::K]
                    .into_iter()
                    .all(|one| known.has(one) == traits.has(one)),
                Reason::InconsistentMutualFlags,
            )?;
        }
        let traits = shared.ok_or(Fail::Invalid)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?.traits;
            require(!own.has(Traits::K), Reason::IncorrectNestedKLikeFlag)?;
            require(
                own.has(Traits::LARGE) || !traits.has(Traits::LARGE),
                Reason::IncorrectNestedLargeEliminationFlag,
            )?;
            require(
                !(traits.has(Traits::IMPREDICATIVE) && own.has(Traits::PROJECTIONS)),
                Reason::IncorrectNestedProjectionsFlag,
            )?;
            require(
                !own.has(Traits::IMPREDICATIVE) || traits.has(Traits::IMPREDICATIVE),
                Reason::IncorrectNestedImpredicativityFlag,
            )?;
        }
        Ok(Shape { v320: true, traits })
    }

    fn primitive(&self, core: &mut Core) -> Res<Option<Word>> {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        for member in self.members.iter().take(self.block.types.len()) {
            let nat = core.is(member.name, Word::Nat);
            if !nat && !core.is(member.name, Word::Bool) {
                continue;
            }
            let [first, second] = member.cases.as_slice() else {
                return Err(Fail::Inductive(Reason::InvalidPrimitiveConstructors).into());
            };
            let plain = self.members.len() == 1
                && self.params.is_empty()
                && member.indices.is_empty()
                && self
                    .block
                    .types
                    .first()
                    .is_some_and(|t| t.header.params.is_empty())
                && core.levels_equal(self.level, one)?
                && first.fields.is_empty();
            let shaped = if nat {
                core.is(first.name, Word::Zero)
                    && core.is(second.name, Word::Succ)
                    && matches!(second.fields.as_slice(), [n] if core.var_type(*n)? == member.base)
            } else {
                core.is(first.name, Word::False)
                    && core.is(second.name, Word::True)
                    && second.fields.is_empty()
            };
            require(plain && shaped, Reason::InvalidPrimitiveFamily)?;
            return Ok(Some(if nat { Word::Nat } else { Word::Bool }));
        }
        let [member] = self.members.as_slice() else {
            return Ok(None);
        };
        let [case] = member.cases.as_slice() else {
            return Ok(None);
        };
        if !core.level_zero(self.level)? {
            return Ok(None);
        }
        let types: Vec<TermId> = self
            .params
            .iter()
            .chain(&member.indices)
            .chain(&case.fields)
            .map(|&var| core.var_type(var))
            .collect::<Res<_>>()?;
        let params = &self.block.types.first().ok_or(Fail::Invalid)?.header.params;
        let sort = match params.as_slice() {
            [] => core.levels.zero(),
            [u] => core.levels.param(*u).ok_or(Fail::Nodes)?,
            _ => return Ok(None),
        };
        let universe = core.make(Node::Sort(sort))?;
        let counts = (
            params.len(),
            self.params.len(),
            member.indices.len(),
            case.fields.len(),
        );
        if core.is(member.name, Word::Eq) && counts == (1, 2, 1, 0) {
            let ([alpha, a], [first, second, third]) = (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let valid = *first == universe
                && second == alpha
                && third == alpha
                && core.is(case.name, Word::EqRefl)
                && case.result == [*a];
            return Ok(valid.then_some(Word::Eq));
        }
        if core.is(member.name, Word::Nonempty) && counts == (1, 1, 0, 1) {
            let valid = types == [universe, *self.params.first().ok_or(Fail::Invalid)?];
            return Ok(valid.then_some(Word::Nonempty));
        }
        if core.is(member.name, Word::Iff) && counts == (0, 2, 0, 2) {
            let ([a, b], [first, second, forward, backward]) =
                (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let left = core.var(*a)?;
            let left = core.bound(&[left], *b, false)?;
            let right = core.var(*b)?;
            let right = core.bound(&[right], *a, false)?;
            let valid = *first == universe
                && *second == universe
                && core.equal(*forward, left)?
                && core.equal(*backward, right)?;
            return Ok(valid.then_some(Word::Iff));
        }
        Ok(None)
    }

    fn major_type(
        core: &mut Core,
        member: &Member,
        motive: Option<TermId>,
        sort: TermId,
    ) -> Res<TermId> {
        let ty = core.apps(member.base, &member.indices)?;
        let major = core.var(ty)?;
        let mut vars = member.indices.clone();
        vars.push(major);
        let body = match motive {
            Some(motive) => core.apps(motive, &vars)?,
            None => sort,
        };
        core.bound(&vars, body, false)
    }

    fn recursors(&self, core: &mut Core, names: &mut NameTable, shape: Shape) -> Res<()> {
        let block = self.block;
        let first = block.types.first().ok_or(Fail::Invalid)?;
        let recs = block.recs.first();
        let universes = &recs
            .ok_or(Fail::Inductive(Reason::MissingRecursors))?
            .header
            .params;
        require(
            universes.get(usize::from(shape.large())..) == Some(first.header.params.as_slice()),
            Reason::ForbiddenLargeEliminationOrWrongEliminationLevel,
        )?;
        let mut levels = Vec::new();
        for &name in universes {
            levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
        }
        let elim = if shape.large() {
            *levels.first().ok_or(Fail::Invalid)?
        } else {
            core.levels.zero()
        };
        let sort = core.make(Node::Sort(elim))?;
        let mut motives = Vec::new();
        for member in &self.members {
            let ty = Self::major_type(core, member, None, sort)?;
            motives.push(core.var(ty)?);
        }
        let mut minors = Vec::new();
        for (member, &motive) in self.members.iter().zip(&motives) {
            for case in &member.cases {
                let mut vars = case.fields.clone();
                for call in &case.calls {
                    let ty = call.apply(core, &motives, false)?;
                    vars.push(core.var(ty)?);
                }
                let body = core.apps(motive, &case.result)?;
                let body = core.app(body, case.value)?;
                let ty = core.bound(&vars, body, false)?;
                minors.push(core.var(ty)?);
            }
        }
        let mut prefix = self.params.clone();
        prefix.extend(&motives);
        prefix.extend(&minors);
        let rec_names = self.rec_names(names)?;
        let mut functions = Vec::new();
        for &name in &rec_names {
            let head = core.con(name, &levels)?;
            functions.push(core.apps(head, &prefix)?);
        }
        require(
            block.recs.len() == self.members.len(),
            Reason::MissingOrExtraRecursor,
        )?;
        let mut rest = minors.as_slice();
        for ((member, &motive), name) in self.members.iter().zip(&motives).zip(rec_names) {
            let decl = block
                .recs
                .iter()
                .find(|r| r.header.name == name)
                .ok_or(Fail::Inductive(Reason::IncorrectRecursorName))?;
            require(
                core.constant(name).is_none()
                    && decl.header.params == *universes
                    && decl.all == first.all
                    && decl.params == first.params
                    && index(decl.indices) == member.indices.len()
                    && index(decl.motives) == motives.len()
                    && index(decl.minors) == minors.len()
                    && decl.k == shape.traits.has(Traits::K),
                Reason::RecursorMetadataMismatch,
            )?;
            check_params(&decl.header)?;
            core.check_scope(&decl.header, decl.header.ty)?;
            let tail = Self::major_type(core, member, Some(motive), sort)?;
            let ty = core.bound(&prefix, tail, false)?;
            let own = core.imported(decl.header.ty)?;
            core.exact(own, ty, Reason::RecursorSignatureMismatch)?;
            let (own, others) = rest
                .split_at_checked(member.cases.len())
                .ok_or(Fail::Invalid)?;
            rest = others;
            let ruled = if shape.ruled() { member.cases.len() } else { 0 };
            require(decl.rules.len() == ruled, Reason::RecursorRuleCountMismatch)?;
            for ((rule, case), &minor) in decl.rules.iter().zip(&member.cases).zip(own) {
                core.check_scope(&decl.header, rule.rhs)?;
                case.check_rule(core, rule, minor, &prefix, &functions)?;
            }
        }
        Ok(())
    }

    fn rec_names(&self, names: &mut NameTable) -> Res<Vec<NameId>> {
        let first = self.block.types.first().ok_or(Fail::Invalid)?.header.name;
        let first = String::from(names.get(first).ok_or(Fail::Invalid)?);
        let mut found = Vec::new();
        for (at, member) in self.members.iter().enumerate() {
            let text = if at < self.block.types.len() {
                format!("{}.rec", names.get(member.name).ok_or(Fail::Invalid)?)
            } else {
                let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
                format!("{first}.rec_{extra}")
            };
            found.push(names.intern(&text).ok_or(Fail::Nodes)?);
        }
        Ok(found)
    }
}

impl Case {
    fn check_rule(
        &self,
        core: &mut Core,
        rule: &RuleDecl,
        minor: TermId,
        prefix: &[TermId],
        functions: &[TermId],
    ) -> Res<()> {
        require(
            rule.ctor == self.name && index(rule.fields) == self.fields.len(),
            Reason::RuleConstructorOrArityMismatch,
        )?;
        let mut body = core.apps(minor, &self.fields)?;
        for call in &self.calls {
            let arg = call.apply(core, functions, true)?;
            body = core.app(body, arg)?;
        }
        let vars = [prefix, &self.fields].concat();
        let rhs = core.bound(&vars, body, true)?;
        let own = core.imported(rule.rhs)?;
        core.exact(own, rhs, Reason::RecursorRuleMismatch)
    }
}

impl Call {
    fn apply(&self, core: &mut Core, functions: &[TermId], lambda: bool) -> Res<TermId> {
        let head = *functions.get(self.target).ok_or(Fail::Invalid)?;
        let body = core.apps(head, &self.args)?;
        core.bound(&self.binders, body, lambda)
    }
}
