use alloc::collections::BTreeSet;
use alloc::format;
use alloc::vec::Vec;

use super::constant::{Ctor, Inductive, Kind, Proof, Recursor, Rule, Traits};
use super::decl::{Header, check_params};
use super::decl::{begin, check_header, check_scope};
use super::fail::{Fail, Reason, Res};
use super::library::{Draft, Library};
use super::state::Core;
use super::table::index;
use super::term::{Node, TermId};
use super::words::Word;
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
    called: Vec<NameId>,
}

impl Block {
    pub(super) fn name_recs(&mut self, names: &NameTable) {
        let text = |name| names.get(name).unwrap_or_default();
        let known = |text: &str| names.lookup(text).unwrap_or(NameId(u32::MAX));
        let types = self.types.iter().map(|decl| text(decl.header.name));
        let own = types.clone().map(|name| known(&format!("{name}.rec")));
        let first = types.clone().next().unwrap_or_default();
        let nested = 1..=self.recs.len();
        let nested = nested.map(|extra| known(&format!("{first}.rec_{extra}")));
        self.called = own.chain(nested).collect();
    }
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

fn same_mutual_flags(first: Traits, own: Traits) -> Res<()> {
    for (one, reason) in [
        (Traits::IMPREDICATIVE, Reason::IncorrectImpredicativityFlag),
        (Traits::K, Reason::IncorrectKLikeFlag),
        (Traits::LARGE, Reason::IncorrectLargeEliminationFlag),
    ] {
        require(first.has(one) == own.has(one), reason)?;
    }
    Ok(())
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

fn special(library: &Library, name: NameId) -> bool {
    [Word::Nat, Word::Bool, Word::Eq, Word::Iff, Word::Nonempty]
        .into_iter()
        .any(|word| library.word(word) == name)
}

fn names(block: &Block) -> impl Iterator<Item = NameId> {
    let types = block.types.iter().map(|decl| decl.header.name);
    let ctors = block.ctors.iter().map(|decl| decl.header.name);
    let recs = block.recs.iter().map(|decl| decl.header.name);
    types.chain(ctors).chain(recs)
}

const fn size(block: &Block) -> usize {
    block
        .types
        .len()
        .saturating_add(block.ctors.len())
        .saturating_add(block.recs.len())
}

pub(super) fn foretell(draft: &mut Draft<'_>, block: &Block, v320: bool) -> Res<bool> {
    let fresh: BTreeSet<NameId> = names(block).collect();
    let plain = v320
        && !block.types.is_empty()
        && fresh.len() == size(block)
        && block.types.iter().all(|decl| {
            decl.flags != InductiveFlags::V310 && !special(draft.library, decl.header.name)
        })
        && fresh.iter().all(|&name| draft.constant(name).is_none());
    if !plain {
        return Ok(false);
    }
    for decl in &block.types {
        add(draft, &decl.header, Kind::Pending)?;
    }
    for decl in &block.ctors {
        add(draft, &decl.header, Kind::Constructor(decl.shape()))?;
    }
    let shape = Shape {
        v320,
        traits: Traits(0),
    };
    install(draft, block, shape)?;
    Ok(true)
}

fn add(draft: &mut Draft<'_>, header: &Header, kind: Kind) -> Res<()> {
    let constant = draft.made(&header.params, header.ty, kind)?;
    draft.own.add(header.name, constant);
    Ok(())
}

impl CtorDecl {
    fn shape(&self) -> Ctor {
        Ctor {
            induct: self.induct,
            cidx: self.cidx,
            params: index(self.params),
            fields: index(self.fields),
        }
    }
}

pub(super) fn admit_family(core: &mut Core<'_>, block: &Block) -> Res<Option<Word>> {
    begin(core);
    core.caches.begin_pending();
    let certified = check_family(core, block);
    core.caches.end_pending();
    certified
}

fn check_family(core: &mut Core<'_>, block: &Block) -> Res<Option<Word>> {
    let first = block
        .types
        .first()
        .ok_or(Fail::Inductive(Reason::EmptyFamily))?;
    let fresh: BTreeSet<NameId> = names(block).collect();
    require(fresh.len() == size(block), Reason::DuplicateDeclaration)?;
    for decl in &block.types {
        check_header(core, &decl.header)?;
    }
    for decl in &block.types {
        add(&mut core.draft(), &decl.header, Kind::Pending)?;
    }
    let mut family = open_family(core, block, first)?;
    for decl in &block.ctors {
        check_header(core, &decl.header)?;
    }
    for decl in &block.ctors {
        let kind = Kind::Constructor(decl.shape());
        add(&mut core.draft(), &decl.header, kind)?;
    }
    let recursive = family.cases(core)?;
    let shape = family.shape(core, recursive)?;
    let word = family.primitive(core)?;
    family.recursors(core, shape)?;
    install(&mut core.draft(), block, shape)?;
    Ok(word)
}

fn install(draft: &mut Draft<'_>, block: &Block, shape: Shape) -> Res<()> {
    let compiled = compile(draft, block, shape);
    draft.affordable()?;
    compiled
}

fn compile(draft: &mut Draft<'_>, block: &Block, shape: Shape) -> Res<()> {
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
        while let Node::Pi(_, body) = draft.node(result) {
            result = body;
        }
        let sort = match draft.node(result) {
            Node::Sort(level) => Some(level),
            _ => None,
        };
        let proof = match sort {
            Some(level) if draft.levels.is_always_zero(level) => Proof::Always,
            Some(level) if draft.levels.is_nonzero(level) => Proof::Never,
            _ => Proof::Maybe,
        };
        let info = Inductive {
            params: index(decl.params),
            indices: index(decl.indices),
            ctors: decl.ctors.clone(),
            all: decl.all.clone(),
            traits: traits.with(Traits::GUARDED, !shape.v320 && proof != Proof::Never),
            v320: shape.v320,
            proof,
        };
        let below = draft.library.inductives.len();
        let id = count(below.saturating_add(draft.own.inductives.len()))?;
        draft.own.inductives.push(info);
        let constant = draft.own.constant_mut(decl.header.name);
        constant.ok_or(Fail::Invalid)?.kind = Kind::Inductive(id);
    }
    for decl in &block.recs {
        let prefix = index(decl.params)
            .saturating_add(index(decl.motives))
            .saturating_add(index(decl.minors));
        let induct = major_name(draft, decl)?;
        let (eta, proof) = draft.inductive(induct).map_or((false, Proof::Maybe), |i| {
            (i.traits.has(Traits::ETA), i.proof)
        });
        let below = draft.library.recursors.len();
        let id = count(below.saturating_add(draft.own.recursors.len()))?;
        let mut rules = Vec::with_capacity(decl.rules.len());
        for rule in &decl.rules {
            rules.push(compile_rule(draft, rule, prefix)?);
        }
        draft.own.recursors.push(Recursor {
            prefix,
            major: prefix.saturating_add(index(decl.indices)),
            params: index(decl.params),
            rules,
            k: decl.k,
            induct,
            eta,
            proof,
        });
        add(draft, &decl.header, Kind::Recursor(id))?;
    }
    Ok(())
}

fn compile_rule(draft: &mut Draft<'_>, rule: &RuleDecl, prefix: usize) -> Res<Rule> {
    let fields = index(rule.fields);
    let total = prefix.saturating_add(fields);
    let mut body = rule.rhs;
    for _ in 0..total {
        let Node::Lam(_, inner) = draft.node(body) else {
            return Err(Fail::Invalid.into());
        };
        body = inner;
    }
    let (head, args) = unwind(draft, body);
    let Node::BVar(minor) = draft.node(head) else {
        return Err(Fail::Invalid.into());
    };
    let (plain, calls) = args.split_at_checked(fields).ok_or(Fail::Invalid)?;
    for (var, idx) in plain.iter().rev().zip(0..) {
        if draft.node(*var) != Node::BVar(idx) {
            return Err(Fail::Invalid.into());
        }
    }
    let start = draft
        .library
        .calls
        .len()
        .saturating_add(draft.own.calls.len());
    if !calls.iter().all(|&call| draft.owns(call)) {
        return Err(Fail::Invalid.into());
    }
    draft.own.calls.extend(calls);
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

fn major_name(draft: &mut Draft<'_>, decl: &RecDecl) -> Res<NameId> {
    let skip = decl
        .params
        .saturating_add(decl.motives)
        .saturating_add(decl.minors)
        .saturating_add(decl.indices);
    let mut ty = decl.header.ty;
    for _ in 0..skip {
        let Node::Pi(_, body) = draft.node(ty) else {
            return Err(Fail::Invalid.into());
        };
        ty = body;
    }
    let Node::Pi(domain, _) = draft.node(ty) else {
        return Err(Fail::Invalid.into());
    };
    let (head, _) = unwind(draft, domain);
    match draft.node(head) {
        Node::Const { name, .. } => Ok(name),
        _ => Err(Fail::Invalid.into()),
    }
}

fn unwind(draft: &mut Draft<'_>, mut term: TermId) -> (TermId, Vec<TermId>) {
    let mut args = Vec::new();
    while let Node::App(f, x) = draft.node(term) {
        args.push(x);
        term = f;
    }
    args.reverse();
    (term, args)
}

fn open_family<'a>(core: &mut Core<'_>, block: &'a Block, first: &TypeDecl) -> Res<Family<'a>> {
    let (params, _) = {
        let ty = core.imported(first.header.ty)?;
        telescope(core, ty, first.params)?
    };
    let mut levels = Vec::new();
    for &name in &first.header.params {
        levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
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
        let head = core.con(decl.header.name, &levels)?;
        let base = core.apps(head, &params)?;
        core.type_of(base)?;
        let tail = core.declared_type(base)?;
        let (indices, sort) = telescope(core, tail, decl.indices)?;
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Inductive(Reason::InvalidIndexTelescope).into());
        };
        require(
            core.levels_equal(*result.get_or_insert(level), level)?,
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

fn telescope(core: &mut Core<'_>, mut ty: TermId, arity: u32) -> Res<(Vec<TermId>, TermId)> {
    let mut vars = Vec::new();
    for _ in 0..arity {
        core.tick()?;
        ty = core.reduce(ty)?;
        let Node::Pi(domain, body) = core.node(ty) else {
            return Err(Fail::Inductive(Reason::TruncatedTelescope).into());
        };
        let var = binder(core, domain)?;
        vars.push(var);
        ty = core.instantiated(body, var)?;
    }
    Ok((vars, core.reduce(ty)?))
}

fn binder(core: &mut Core<'_>, mut domain: TermId) -> Res<TermId> {
    loop {
        let (head, args) = core.unwind(domain);
        let Node::Const { name, .. } = core.node(head) else {
            break;
        };
        let inner = match args.as_slice() {
            [inner] if core.is(name, Word::OutParam) || core.is(name, Word::SemiOutParam) => *inner,
            [inner, _] if core.is(name, Word::OptParam) || core.is(name, Word::AutoParam) => *inner,
            _ => break,
        };
        if !core.equal(domain, inner)? {
            break;
        }
        domain = inner;
    }
    core.var(domain)
}

fn mentions(core: &mut Core<'_>, root: TermId, names: &[NameId]) -> Res<bool> {
    let mut todo = Vec::from([root]);
    let mut seen = BTreeSet::new();
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        core.tick()?;
        match core.node(term) {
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

fn exact(core: &mut Core<'_>, actual: TermId, expected: TermId, reason: Reason) -> Res<()> {
    let mut todo = Vec::from([(actual, expected)]);
    let mut seen = BTreeSet::new();
    while let Some((a, b)) = todo.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        core.tick()?;
        match (core.node(a), core.node(b)) {
            (Node::Lam(first, second), Node::Lam(third, last))
            | (Node::Pi(first, second), Node::Pi(third, last))
            | (Node::App(first, second), Node::App(third, last)) => {
                todo.extend([(first, third), (second, last)]);
            }
            (Node::Let(ty, value, body), Node::Let(other, bound, inner)) => {
                todo.extend([(ty, other), (value, bound), (body, inner)]);
            }
            (Node::Sort(u), Node::Sort(v)) => require(core.levels_equal(u, v)?, reason)?,
            (
                Node::Const { name, levels },
                Node::Const {
                    name: other,
                    levels: others,
                },
            ) => require(name == other && core.lists_equal(levels, others)?, reason)?,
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

impl Family<'_> {
    fn free(&self, core: &mut Core<'_>, term: TermId) -> Res<()> {
        require(
            !mentions(core, term, &self.pending)?,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        )
    }

    fn split(&self, core: &mut Core<'_>, term: TermId) -> Res<(TermId, Vec<TermId>)> {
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

    fn cases(&mut self, core: &mut Core<'_>) -> Res<bool> {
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
            let (agrees, reason) = if decl.flags == InductiveFlags::V310 {
                (decl.reflexive == reflexive, Reason::IncorrectRecursionFlags)
            } else {
                (true, Reason::IncorrectRecursiveFlag)
            };
            require(decl.recursive == recursive && agrees, reason)?;
        }
        Ok(recursive)
    }

    fn case(&mut self, core: &mut Core<'_>, base: TermId, ctor: NameId) -> Res<Case> {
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
        let (fields, target) = telescope(core, ty, count(shape.fields)?)?;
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
            if mentions(core, domain, &self.pending)? {
                case.mentions = true;
                let call = self.call(core, field, domain)?;
                case.calls.push(call);
            }
        }
        Ok(case)
    }

    fn call(&mut self, core: &mut Core<'_>, field: TermId, domain: TermId) -> Res<Call> {
        let mut binders = Vec::new();
        let mut ty = core.reduce(domain)?;
        while let Node::Pi(domain, body) = core.node(ty) {
            self.free(core, domain)?;
            let var = binder(core, domain)?;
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

    fn discover(&mut self, core: &mut Core<'_>, root: TermId) -> Res<()> {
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
                            found |= mentions(core, param, &self.pending)?;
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

    fn nested(&mut self, core: &mut Core<'_>, base: TermId) -> Res<usize> {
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
        core: &mut Core<'_>,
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
            core.heap.terms.level(closed) == 0,
            Reason::NestedParameterCapturesALocalField,
        )?;
        core.type_of(base)?;
        let tail = core.declared_type(base)?;
        let (indices, sort) = telescope(core, tail, indices)?;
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

    fn predicative(&self, core: &mut Core<'_>) -> Res<bool> {
        for case in self.members.iter().flat_map(|m| &m.cases) {
            for &sort in &case.sorts {
                if !core.level_leq(sort, self.level)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn format(&self, core: &Core<'_>, first: &TypeDecl) -> Res<bool> {
        let v320 = first.flags != InductiveFlags::V310;
        require(v320 == core.v320, Reason::IncorrectFamilyFlagFormat)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?;
            require(own.v320 == v320, Reason::NestedMemberFlagFormat)?;
        }
        Ok(v320)
    }

    fn shape(&self, core: &mut Core<'_>, recursive: bool) -> Res<Shape> {
        let first = self.block.types.first().ok_or(Fail::Invalid)?;
        let v320 = self.format(core, first)?;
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
        if !v320 {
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
            same_mutual_flags(*shared.get_or_insert(traits), traits)?;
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

    fn primitive(&self, core: &mut Core<'_>) -> Res<Option<Word>> {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        for member in self.members.iter().take(self.block.types.len()) {
            let nat = core.is(member.name, Word::Nat);
            if !nat && !core.is(member.name, Word::Bool) {
                continue;
            }
            let plain = self.members.len() == 1
                && self.params.is_empty()
                && member.indices.is_empty()
                && self
                    .block
                    .types
                    .first()
                    .is_some_and(|t| t.header.params.is_empty())
                && core.levels_equal(self.level, one)?;
            require(plain, Reason::InvalidPrimitiveFamily)?;
            let [first, second] = member.cases.as_slice() else {
                return Err(Fail::Inductive(Reason::InvalidPrimitiveConstructors).into());
            };
            let shaped = if nat {
                core.is(first.name, Word::Zero)
                    && core.is(second.name, Word::Succ)
                    && matches!(second.fields.as_slice(), [n] if core.var_type(*n)? == member.base)
            } else {
                core.is(first.name, Word::False)
                    && core.is(second.name, Word::True)
                    && second.fields.is_empty()
            };
            require(
                first.fields.is_empty() && shaped,
                Reason::InvalidPrimitiveConstructors,
            )?;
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
        core: &mut Core<'_>,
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

    fn recursors(&self, core: &mut Core<'_>, shape: Shape) -> Res<()> {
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
        let rec_names = self.rec_names();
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
            check_params(core, &decl.header)?;
            check_scope(core, &decl.header, decl.header.ty)?;
            let tail = Self::major_type(core, member, Some(motive), sort)?;
            let ty = core.bound(&prefix, tail, false)?;
            let own = core.imported(decl.header.ty)?;
            exact(core, own, ty, Reason::RecursorSignatureMismatch)?;
            let (own, others) = rest
                .split_at_checked(member.cases.len())
                .ok_or(Fail::Invalid)?;
            rest = others;
            let ruled = if shape.ruled() { member.cases.len() } else { 0 };
            require(decl.rules.len() == ruled, Reason::RecursorMetadataMismatch)?;
            for ((rule, case), &minor) in decl.rules.iter().zip(&member.cases).zip(own) {
                check_scope(core, &decl.header, rule.rhs)?;
                case.check_rule(core, rule, minor, &prefix, &functions)?;
            }
        }
        Ok(())
    }

    fn rec_names(&self) -> Vec<NameId> {
        let called = self.block.called.iter().copied();
        let called = called.chain(core::iter::repeat(NameId(u32::MAX)));
        called.take(self.members.len()).collect()
    }
}

impl Case {
    fn check_rule(
        &self,
        core: &mut Core<'_>,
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
        exact(core, own, rhs, Reason::RecursorRuleMismatch)
    }
}

impl Call {
    fn apply(&self, core: &mut Core<'_>, functions: &[TermId], lambda: bool) -> Res<TermId> {
        let head = *functions.get(self.target).ok_or(Fail::Invalid)?;
        let body = core.apps(head, &self.args)?;
        core.bound(&self.binders, body, lambda)
    }
}
