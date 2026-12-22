use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::decl::{Header, check_params};
use super::table::index;
use super::term::{Node, TermId};
use super::{Core, Ctor, Fail, Inductive, Kind, Proof, Recursor, Res, Rule, Word};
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
    large: bool,
    k: bool,
    eta: bool,
    impredicative: bool,
}

const fn require(valid: bool, reason: &'static str) -> Res<()> {
    if valid {
        Ok(())
    } else {
        Err(Fail::Inductive(reason))
    }
}

fn count(n: usize) -> Res<u32> {
    u32::try_from(n).map_err(|_| Fail::Nodes)
}

impl Core {
    pub(super) fn admit_family(&mut self, names: &mut NameTable, block: &Block) -> Res<()> {
        self.begin();
        core::mem::swap(&mut self.caches, &mut self.spare);
        self.caches.clear();
        self.declared = self.constants.len();
        let certified = self.check_family(names, block);
        self.declared = usize::MAX;
        self.caches.clear();
        core::mem::swap(&mut self.caches, &mut self.spare);
        if let Some(word) = certified? {
            self.certify(word);
            self.reset();
        }
        Ok(())
    }

    fn check_family(&mut self, names: &mut NameTable, block: &Block) -> Res<Option<Word>> {
        let first = block.types.first().ok_or(Fail::Inductive("empty family"))?;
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
        require(fresh.len() == total, "duplicate declaration")?;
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
            let flags = match decl.flags {
                InductiveFlags::V320 {
                    is_impredicative,
                    is_k,
                    has_projections,
                    has_eta,
                    ..
                } => (is_impredicative, is_k, has_projections, has_eta),
                InductiveFlags::V310 => (
                    shape.impredicative,
                    shape.k,
                    decl.ctors.len() == 1 && decl.indices == 0,
                    shape.eta && at == 0,
                ),
            };
            let (impredicative, k, projections, eta) = flags;
            let mut result = decl.header.ty;
            while let Node::Pi(_, body) = self.node(result) {
                result = body;
            }
            let sort = match self.node(result) {
                Node::Sort(level) => Some(level),
                _ => None,
            };
            let info = Inductive {
                params: index(decl.params),
                indices: index(decl.indices),
                ctors: decl.ctors.clone(),
                all: decl.all.clone(),
                projections,
                guarded: !shape.v320 && !sort.is_some_and(|l| self.levels.is_nonzero(l)),
                eta,
                impredicative,
                k,
                proof: match sort {
                    Some(level) if self.levels.is_always_zero(level) => Proof::Always,
                    Some(level) if self.levels.is_nonzero(level) => Proof::Never,
                    _ => Proof::Maybe,
                },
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
            let (eta, proof) = self
                .inductive(induct)
                .map_or((false, Proof::Maybe), |i| (i.eta, i.proof));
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
                eta: eta && decl.motives == 1,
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
                return Err(Fail::Invalid);
            };
            body = inner;
        }
        let (head, args) = self.unwind(body);
        let Node::BVar(minor) = self.node(head) else {
            return Err(Fail::Invalid);
        };
        let (plain, calls) = args.split_at_checked(fields).ok_or(Fail::Invalid)?;
        for (var, idx) in plain.iter().rev().zip(0..) {
            if self.node(*var) != Node::BVar(idx) {
                return Err(Fail::Invalid);
            }
        }
        let start = self.calls.len();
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
                return Err(Fail::Invalid);
            };
            ty = body;
        }
        let Node::Pi(domain, _) = self.node(ty) else {
            return Err(Fail::Invalid);
        };
        match self.node(self.unwind(domain).0) {
            Node::Const { name, .. } => Ok(name),
            _ => Err(Fail::Invalid),
        }
    }

    fn open_family<'a>(&mut self, block: &'a Block, first: &TypeDecl) -> Res<Family<'a>> {
        let (params, _) = self.telescope(first.header.ty, first.params)?;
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
                "inconsistent mutual family",
            )?;
            let head = self.con(decl.header.name, &levels)?;
            let base = self.apps(head, &params)?;
            let tail = self.type_of(base, true)?;
            let (indices, sort) = self.telescope(tail, decl.indices)?;
            let Node::Sort(level) = self.node(sort) else {
                return Err(Fail::Inductive("invalid index telescope"));
            };
            require(
                self.levels_equal(*result.get_or_insert(level), level)?,
                "inconsistent result universes",
            )?;
            for (at, &name) in decl.ctors.iter().enumerate() {
                let ctor = constructors
                    .next()
                    .ok_or(Fail::Inductive("missing constructor"))?;
                require(
                    ctor.header.name == name
                        && ctor.induct == decl.header.name
                        && ctor.cidx == count(at)?
                        && ctor.params == decl.params
                        && ctor.header.params == decl.header.params,
                    "constructor metadata mismatch",
                )?;
            }
            members.push(Member {
                name: decl.header.name,
                base,
                indices,
                cases: Vec::new(),
            });
        }
        require(constructors.next().is_none(), "extra constructor")?;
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
                return Err(Fail::Inductive("truncated telescope"));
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
                Node::TypeOf(_) => return Err(Fail::Invalid),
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

    fn exact(&mut self, actual: TermId, expected: TermId, reason: &'static str) -> Res<()> {
        let mut todo = Vec::from([(actual, expected)]);
        let mut seen = BTreeSet::new();
        while let Some((a, b)) = todo.pop() {
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            self.tick()?;
            match (self.node(a), self.node(b)) {
                (Node::Lam(t, u), Node::Lam(v, w))
                | (Node::Pi(t, u), Node::Pi(v, w))
                | (Node::App(t, u), Node::App(v, w)) => todo.extend([(t, v), (u, w)]),
                (Node::Let(t, u, v), Node::Let(x, y, z)) => todo.extend([(t, x), (u, y), (v, z)]),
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
                _ => return Err(Fail::Inductive(reason)),
            }
        }
        Ok(())
    }
}

impl Family<'_> {
    fn free(&self, core: &mut Core, term: TermId) -> Res<()> {
        require(
            !core.mentions(term, &self.pending)?,
            "non-positive occurrence in domain or index",
        )
    }

    fn split(&self, core: &mut Core, term: TermId) -> Res<(TermId, Vec<TermId>)> {
        let (head, args) = core.unwind(term);
        let Node::Const { name, .. } = core.node(head) else {
            return Err(Fail::Inductive("expected inductive application"));
        };
        let params = if self.pending.contains(&name) {
            self.params.len()
        } else if let Some(info) = core.inductive(name) {
            info.params
        } else {
            return Err(Fail::Inductive(
                "non-positive occurrence under unknown type former",
            ));
        };
        let (params, indices) = args
            .split_at_checked(params)
            .ok_or(Fail::Inductive("missing parameters"))?;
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
            "nested family count mismatch",
        )?;
        for decl in &self.block.types {
            require(decl.recursive == recursive, "incorrect recursive flag")?;
            require(
                decl.flags != InductiveFlags::V310 || decl.reflexive == reflexive,
                "incorrect reflexive flag",
            )?;
        }
        Ok(recursive)
    }

    fn case(&mut self, core: &mut Core, base: TermId, ctor: NameId) -> Res<Case> {
        let (head, params) = core.unwind(base);
        let Node::Const { levels, .. } = core.node(head) else {
            return Err(Fail::Invalid);
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid);
        };
        let head = core.con(ctor, &levels)?;
        let applied = core.apps(head, &params)?;
        let mut ty = core.type_of(head, false)?;
        for &param in &params {
            let pi = core.reduce(ty)?;
            let Node::Pi(domain, body) = core.node(pi) else {
                return Err(Fail::Inductive("constructor missing parameter"));
            };
            let expected = core.type_of(param, true)?;
            require(
                core.equal(domain, expected)?,
                "constructor parameter type mismatch",
            )?;
            ty = core.instantiated(body, param)?;
        }
        let (fields, target) = core.telescope(ty, count(shape.fields)?)?;
        let (target, result) = self.split(core, target)?;
        require(
            target == base,
            "wrong constructor result or nonuniform parameters",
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
            "recursive index count mismatch",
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
            return Err(Fail::Invalid);
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let info = core
            .inductive(name)
            .ok_or(Fail::Inductive("nonuniform recursive application"))?;
        require(
            info.params == params.len(),
            "nested family parameter mismatch",
        )?;
        let mut target = None;
        for sibling in info.all.clone() {
            let info = core
                .inductive(sibling)
                .ok_or(Fail::Inductive("nested member not inductive"))?;
            require(
                info.params == params.len(),
                "nested family parameter mismatch",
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
        target.ok_or(Fail::Inductive("nested member missing"))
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
            "unexpected nested inductive",
        )?;
        let closed = core.bound(&self.params, base, true)?;
        require(
            !core.heap.terms.get(closed).has_local(),
            "nested parameter captures a local field",
        )?;
        let tail = core.type_of(base, true)?;
        let (indices, sort) = core.telescope(tail, indices)?;
        for &var in &indices {
            let domain = core.var_type(var)?;
            self.free(core, domain)?;
        }
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Invalid);
        };
        require(
            core.levels_equal(level, self.level)?,
            "nested universe mismatch",
        )?;
        self.members.push(Member {
            name,
            base,
            indices,
            cases: Vec::new(),
        });
        Ok(at)
    }

    fn singleton(&self) -> bool {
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
            "field universe exceeds inductive universe",
        )?;
        let single = self.members.len() == 1;
        let member = self.members.first().ok_or(Fail::Invalid)?;
        let empty = matches!(member.cases.as_slice(), [case] if case.fields.is_empty());
        if first.flags == InductiveFlags::V310 {
            require(
                nonzero || zero || self.singleton(),
                "universe may specialize to Prop",
            )?;
            require(
                self.block
                    .types
                    .iter()
                    .all(|t| t.flags == InductiveFlags::V310),
                "mixed inductive flag formats",
            )?;
            return Ok(Shape {
                v320: false,
                large: nonzero || self.singleton(),
                k: single && zero && empty,
                eta: self.block.types.len() == 1
                    && member.cases.len() == 1
                    && member.indices.is_empty()
                    && !recursive
                    && predicative,
                impredicative: !predicative,
            });
        }
        let mut shape = None;
        for (at, decl) in self.block.types.iter().enumerate() {
            let InductiveFlags::V320 {
                is_impredicative: impredicative,
                is_k: k,
                has_projections: projections,
                has_eta: eta,
                has_large_elim: large,
            } = decl.flags
            else {
                return Err(Fail::Inductive("mixed inductive flag formats"));
            };
            let own = self.members.get(at).ok_or(Fail::Invalid)?;
            require(!impredicative || zero, "incorrect impredicativity flag")?;
            require(
                impredicative || predicative,
                "field universe exceeds inductive universe",
            )?;
            require(
                !projections || (own.cases.len() == 1 && own.indices.is_empty() && !impredicative),
                "incorrect projections flag",
            )?;
            require(
                !eta || (projections && !own.cases.iter().any(|c| c.mentions) && !recursive),
                "incorrect eta flag",
            )?;
            require(
                !k || (single && zero && !impredicative && empty),
                "incorrect K-like flag",
            )?;
            require(
                !large
                    || nonzero
                    || (single && !impredicative && (own.cases.is_empty() || eta || k)),
                "incorrect large-elimination flag",
            )?;
            let found = Shape {
                v320: true,
                large,
                k,
                eta,
                impredicative,
            };
            let known = *shape.get_or_insert(found);
            require(
                known.large == large && known.impredicative == impredicative && known.k == k,
                "inconsistent mutual flags",
            )?;
        }
        let shape = shape.ok_or(Fail::Invalid)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let info = core.inductive(member.name).ok_or(Fail::Invalid)?;
            require(!info.k, "incorrect nested K-like flag")?;
            require(
                !(shape.impredicative && info.projections),
                "incorrect nested projections flag",
            )?;
            require(
                !info.impredicative || shape.impredicative,
                "incorrect nested impredicativity flag",
            )?;
        }
        Ok(shape)
    }

    fn primitive(&self, core: &mut Core) -> Res<Option<Word>> {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        for member in self.members.iter().take(self.block.types.len()) {
            let nat = core.is(member.name, Word::Nat);
            if !nat && !core.is(member.name, Word::Bool) {
                continue;
            }
            let [first, second] = member.cases.as_slice() else {
                return Err(Fail::Inductive("invalid primitive constructors"));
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
            require(plain && shaped, "invalid primitive family")?;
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
        &self,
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
            .ok_or(Fail::Inductive("missing recursors"))?
            .header
            .params;
        require(
            universes.get(usize::from(shape.large)..) == Some(first.header.params.as_slice()),
            "forbidden large elimination or wrong elimination level",
        )?;
        let mut levels = Vec::new();
        for &name in universes {
            levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
        }
        let elim = if shape.large {
            *levels.first().ok_or(Fail::Invalid)?
        } else {
            core.levels.zero()
        };
        let sort = core.make(Node::Sort(elim))?;
        let mut motives = Vec::new();
        for member in &self.members {
            let ty = self.major_type(core, member, None, sort)?;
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
            "missing or extra recursor",
        )?;
        let mut next = 0;
        for ((member, &motive), name) in self.members.iter().zip(&motives).zip(rec_names) {
            let decl = block
                .recs
                .iter()
                .find(|r| r.header.name == name)
                .ok_or(Fail::Inductive("incorrect recursor name"))?;
            require(
                core.constant(name).is_none()
                    && decl.header.params == *universes
                    && decl.all == first.all
                    && decl.params == first.params
                    && index(decl.indices) == member.indices.len()
                    && index(decl.motives) == motives.len()
                    && index(decl.minors) == minors.len()
                    && decl.k == shape.k,
                "recursor metadata mismatch",
            )?;
            check_params(&decl.header)?;
            core.check_scope(&decl.header, decl.header.ty)?;
            let tail = self.major_type(core, member, Some(motive), sort)?;
            let ty = core.bound(&prefix, tail, false)?;
            core.exact(decl.header.ty, ty, "recursor signature mismatch")?;
            let ruled = !shape.v320 || shape.large;
            require(
                decl.rules.len() == if ruled { member.cases.len() } else { 0 },
                "recursor rule count mismatch",
            )?;
            for (at, case) in member.cases.iter().enumerate() {
                let minor = *minors.get(next).ok_or(Fail::Invalid)?;
                next = next.saturating_add(1);
                if !ruled {
                    continue;
                }
                let rule = decl.rules.get(at).ok_or(Fail::Invalid)?;
                require(
                    rule.ctor == case.name && index(rule.fields) == case.fields.len(),
                    "rule constructor or arity mismatch",
                )?;
                core.check_scope(&decl.header, rule.rhs)?;
                let mut body = core.apps(minor, &case.fields)?;
                for call in &case.calls {
                    let arg = call.apply(core, &functions, true)?;
                    body = core.app(body, arg)?;
                }
                let mut vars = prefix.clone();
                vars.extend(&case.fields);
                let rhs = core.bound(&vars, body, true)?;
                core.exact(rule.rhs, rhs, "recursor rule mismatch")?;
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

impl Call {
    fn apply(&self, core: &mut Core, functions: &[TermId], lambda: bool) -> Res<TermId> {
        let head = *functions.get(self.target).ok_or(Fail::Invalid)?;
        let body = core.apps(head, &self.args)?;
        core.bound(&self.binders, body, lambda)
    }
}
