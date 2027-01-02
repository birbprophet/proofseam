use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use super::decl::{Body, Header, admit, begin, kind_of, repeat};
use super::fail::{Code, Fail, Res};
use super::identity::Identity;
use super::inductive::{Block, CtorDecl, RecDecl, RuleDecl, TypeDecl, admit_family, foretell};
use super::library::{Draft, Library, Meter, Own};
use super::primitive::{native_word, satisfies};
use super::source::Source;
use super::state::{Core, Spare, Switches};
use super::table::{Kept, hash_triple, index, try_box, try_vec};
use super::tables::Tables;
use super::term::TermId;
use super::words::WORDS;
use crate::check::KernelError;
use crate::env::{Declaration, DeclarationHeader, EnvCounts, EnvError, ReducibilityHint, Safety};
use crate::expr::{ExportId, ExprId, Proof};
use crate::level::{NameId, NameTable};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

#[derive(Clone, Copy, Debug)]
pub struct Entry<'a> {
    pub name: NameId,
    pub params: &'a [NameId],
    pub ty: ExportId,
    pub value: ExportId,
    pub hints: Option<ReducibilityHint>,
}

#[derive(Debug)]
enum Task {
    Done,
    Single {
        name: NameId,
        params: u32,
        ty: TermId,
        body: Body,
    },
    Family(Box<[Block; 1]>),
}

#[derive(Debug)]
struct Item {
    visible: u32,
    terms: u32,
    task: Task,
}

pub struct Checker {
    library: Library,
    items: Vec<Item>,
    checked: usize,
    policy: AxiomPolicy,
    limits: Limits,
    switches: Switches,
    pub(super) v320: bool,
    identity: Identity,
    counts: EnvCounts,
    failed: bool,
    spare: Option<Box<[Spare; 1]>>,
    #[cfg(test)]
    pub(super) steps: u64,
}

type RepeatedDeclarations = [Option<(TermId, Body, u32)>];

pub struct Inspector<'a> {
    core: Core<'a>,
    items: &'a [Item],
    #[cfg(test)]
    replays: u32,
}

pub struct Worker<'a> {
    inspector: Inspector<'a>,
    owner: u64,
}

#[derive(Debug)]
pub struct Verified {
    owner: u64,
    items: Range<usize>,
}

const fn lists(decl: &Declaration) -> [usize; 3] {
    let params = decl.header().level_params.len();
    match decl {
        Declaration::Inductive { all, ctors, .. } => [params, all.len(), ctors.len()],
        Declaration::Recursor { all, rules, .. } => [params, all.len(), rules.len()],
        _ => [params, 0, 0],
    }
}

fn describe(names: &NameTable, fail: Fail) -> KernelError {
    let text = |name| String::from(names.get(name).unwrap_or_default());
    match fail {
        Fail::Steps | Fail::Budget => KernelError::StepLimitExceeded,
        Fail::Depth => KernelError::DepthLimitExceeded,
        Fail::Nodes => KernelError::ArenaExhausted,
        Fail::NatSize => KernelError::NatLimitExceeded,
        Fail::Invalid => KernelError::InvalidExpr,
        Fail::Loose => KernelError::LooseBVar { idx: 0 },
        Fail::Unknown(name) => KernelError::UnknownConst { name: text(name) },
        Fail::Arity(name, got) => KernelError::LevelParamCountMismatch {
            name: text(name),
            expected: 0,
            got: usize::try_from(got).unwrap_or(usize::MAX),
        },
        Fail::NotSort(at) => KernelError::ExpectedSort { expr: ExprId(at) },
        Fail::NotFunction(at) => KernelError::ExpectedFunction { expr: ExprId(at) },
        Fail::Mismatch(at) => KernelError::TypeMismatch {
            expected: ExprId(at),
            actual: ExprId(at),
        },
        Fail::Projection(name, idx) => KernelError::InvalidProjection {
            type_name: text(name),
            idx,
        },
        Fail::Inductive(reason) => KernelError::InvalidInductive(reason.text()),
        Fail::Duplicate(name) => {
            KernelError::Env(EnvError::DuplicateDeclaration { name: text(name) })
        }
        Fail::Repeated(param, decl) => KernelError::Env(EnvError::DuplicateLevelParam {
            decl: text(NameId(decl)),
            param: text(param),
        }),
        Fail::Undeclared(name) => KernelError::UndeclaredLevelParam { decl: text(name) },
        Fail::NotProp(name) => KernelError::TheoremNotProp { decl: text(name) },
        Fail::Quot(name) => KernelError::InvalidQuot { decl: text(name) },
        Fail::Standard(name) => KernelError::InvalidStandardAxiom { decl: text(name) },
    }
}

fn report(core: &Core<'_>, found: Code) -> KernelError {
    let fail = found.fail(core.fault);
    let mut error = describe(core.names, fail);
    if let (Fail::Arity(name, _), KernelError::LevelParamCountMismatch { expected, .. }) =
        (fail, &mut error)
    {
        *expected = core.constant(name).map_or(0, |found| found.arity);
    }
    error
}

impl Worker<'_> {
    pub fn verify(&mut self, batch: Range<usize>) -> Result<Verified, (usize, KernelError)> {
        self.inspector.inspect(batch.clone())?;
        Ok(Verified {
            owner: self.owner,
            items: batch,
        })
    }

    #[cfg(test)]
    pub(super) const fn replays(&self) -> u32 {
        self.inspector.replays
    }

    #[cfg(test)]
    pub(super) fn attempt(&mut self, kept: Kept) -> (u64, Result<(), KernelError>) {
        let batch = 0..self.inspector.items.len();
        let found = self.inspector.attempt(batch, kept);
        (self.inspector.core.steps, found.map_err(|(_, err)| err))
    }

    #[cfg(test)]
    pub(super) fn spent(
        &mut self,
        items: impl Iterator<Item = usize>,
    ) -> Vec<(u64, Result<(), KernelError>)> {
        let _ = self.verify(0..0);
        let checked = items.map(|at| {
            let found = self.inspector.check(at, &mut []);
            (self.inspector.core.steps, found)
        });
        checked.collect()
    }
}

impl Inspector<'_> {
    pub fn inspect(&mut self, batch: Range<usize>) -> Result<(), (usize, KernelError)> {
        let whole = self.core.switches();
        let found = self.staged(batch);
        if self.core.switches() != whole {
            self.core = self.core.switched(whole);
        }
        found
    }

    fn staged(&mut self, batch: Range<usize>) -> Result<(), (usize, KernelError)> {
        let [copies, slots, wide, vast] = [10, 11, 12, 13].map(|bit| self.core.caches.enabled(bit));
        let retries = [vast, wide, copies, copies && slots];
        for _ in retries.into_iter().filter(|&on| on) {
            match self.attempt(batch.clone(), Kept::Every) {
                Err((
                    _,
                    KernelError::StepLimitExceeded
                    | KernelError::DepthLimitExceeded
                    | KernelError::ArenaExhausted
                    | KernelError::NatLimitExceeded,
                )) => {}
                found => return found,
            }
            #[cfg(test)]
            {
                self.replays = self.replays.saturating_add(1);
            }
            self.core = self.core.afresh();
        }
        self.attempt(batch, Kept::Latest)
    }

    fn attempt(&mut self, mut batch: Range<usize>, kept: Kept) -> Result<(), (usize, KernelError)> {
        let before = |at: usize| {
            let item = at.checked_sub(1).and_then(|at| self.items.get(at));
            item.map_or(0, |item| index(item.terms))
        };
        self.core
            .renew(before(batch.start)..before(batch.end), kept);
        let size =
            if cfg!(feature = "verify-caches") || !self.core.caches.enabled(0) || batch.len() < 2 {
                0
            } else {
                batch.len().min(1 << 14).next_power_of_two()
            };
        let mut repeated = try_vec(size, None).ok_or((batch.start, KernelError::ArenaExhausted))?;
        batch.try_for_each(|at| self.check(at, &mut repeated).map_err(|err| (at, err)))
    }

    fn check(&mut self, at: usize, repeated: &mut RepeatedDeclarations) -> Result<(), KernelError> {
        let item = self.items.get(at).ok_or(KernelError::InvalidExpr)?;
        self.judge(item, repeated)
            .map_err(|code| report(&self.core, code))
    }

    fn judge(&mut self, item: &Item, repeated: &mut RepeatedDeclarations) -> Res<()> {
        let core = &mut self.core;
        if matches!(item.task, Task::Done) {
            return Ok(());
        }
        let visible = index(item.visible);
        let previous = core.visible;
        let words = core.certified.words;
        core.look_back(visible);
        if visible < previous || words != core.certified.words {
            repeated.fill(None);
        }
        match &item.task {
            Task::Done => Ok(()),
            &Task::Single {
                name,
                params,
                ty,
                body,
            } => {
                let names = core.library.params(params)?;
                let mut owned = Vec::new();
                owned
                    .try_reserve_exact(names.len())
                    .map_err(|_| Fail::Nodes)?;
                owned.extend_from_slice(names);
                let header = Header {
                    name,
                    params: owned,
                    ty,
                };
                let value = match body {
                    Body::Definition(value, _) | Body::Opaque(value) | Body::Theorem(value) => {
                        value
                    }
                    Body::Axiom | Body::Quot(_) => return admit(core, &header, body),
                };
                let slot =
                    index(hash_triple(ty.0, value.0, params)) & repeated.len().wrapping_sub(1);
                let Some(entry) = repeated.get_mut(slot) else {
                    return admit(core, &header, body);
                };
                let key = (ty, body, params);
                if *entry == Some(key) {
                    return repeat(core, &header, value);
                }
                admit(core, &header, body)?;
                *entry = Some(key);
                Ok(())
            }
            Task::Family(block) => {
                let [block] = block.as_ref();
                let certified = admit_family(core, block)?;
                let foretold = core.library.holds(&core.own, core.visible);
                if certified.is_some() || !foretold {
                    return Err(Fail::Invalid.into());
                }
                Ok(())
            }
        }
    }
}

impl Checker {
    pub fn new(
        tables: &mut Tables,
        policy: AxiomPolicy,
        limits: Limits,
        switches: Switches,
        v320: bool,
    ) -> Result<Self, KernelError> {
        let identity = Identity::fresh();
        if !tables.claim(&identity) {
            return Err(KernelError::InvalidExpr);
        }
        let mut known = Vec::new();
        for word in WORDS {
            let word = tables.names.intern(word);
            known.push(word.ok_or(KernelError::ArenaExhausted)?);
        }
        Ok(Self {
            library: Library::new(known),
            items: Vec::new(),
            checked: 0,
            policy,
            limits,
            switches,
            v320,
            identity,
            counts: EnvCounts::default(),
            failed: false,
            spare: None,
            #[cfg(test)]
            steps: 0,
        })
    }

    #[must_use]
    pub const fn counts(&self) -> EnvCounts {
        self.counts
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.items.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[must_use]
    pub fn batches(&self, from: usize, items: usize, terms: u32) -> Vec<Range<usize>> {
        let mut found = Vec::new();
        let (mut start, mut first) = (from, None);
        for (at, item) in self.items.iter().enumerate().skip(from) {
            let since = *first.get_or_insert(item.terms);
            let ended =
                at.saturating_sub(start) >= items || item.terms.saturating_sub(since) >= terms;
            if ended && at > start {
                found.push(start..at);
                (start, first) = (at, Some(item.terms));
            }
        }
        if start < self.items.len() {
            found.push(start..self.items.len());
        }
        found
    }

    #[must_use]
    pub const fn failed(&self) -> bool {
        self.failed
    }

    pub fn worker<'a>(&'a self, tables: &'a Tables) -> Result<Worker<'a>, KernelError> {
        self.worker_over(tables, None)
    }

    fn worker_over<'a>(
        &'a self,
        tables: &'a Tables,
        spare: Option<Box<[Spare; 1]>>,
    ) -> Result<Worker<'a>, KernelError> {
        if self.failed {
            return Err(KernelError::InvalidExpr);
        }
        Ok(Worker {
            inspector: self.inspector_over(tables, spare)?,
            owner: self.identity.key(),
        })
    }

    pub fn inspector<'a>(&'a self, tables: &'a Tables) -> Result<Inspector<'a>, KernelError> {
        self.inspector_over(tables, None)
    }

    fn inspector_over<'a>(
        &'a self,
        tables: &'a Tables,
        spare: Option<Box<[Spare; 1]>>,
    ) -> Result<Inspector<'a>, KernelError> {
        if !tables.belongs_to(&self.identity) {
            return Err(KernelError::InvalidExpr);
        }
        let (library, limits, on) = (&self.library, self.limits, self.switches);
        Ok(Inspector {
            core: Core::new(tables, library, limits, on, self.v320, spare),
            items: &self.items,
            #[cfg(test)]
            replays: 0,
        })
    }

    pub fn admit(
        &mut self,
        tables: &mut Tables,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        self.enlist(tables, declarations)?;
        self.check_rest(tables)
    }

    pub fn admit_entry(
        &mut self,
        tables: &mut Tables,
        entry: &Entry<'_>,
    ) -> Result<(), KernelError> {
        self.enlist_entry(tables, entry)?;
        self.check_rest(tables)
    }

    #[must_use]
    pub const fn checked(&self) -> usize {
        self.checked
    }

    pub fn confirm(&mut self, mut found: Vec<Verified>) -> Result<(), KernelError> {
        if self.failed {
            return Err(KernelError::InvalidExpr);
        }
        found.sort_unstable_by_key(|part| part.items.start);
        for part in found {
            if part.owner != self.identity.key() || part.items.start > self.checked {
                return Err(KernelError::InvalidExpr);
            }
            self.checked = self.checked.max(part.items.end);
        }
        if self.checked != self.items.len() {
            return Err(KernelError::InvalidExpr);
        }
        Ok(())
    }

    fn check_rest(&mut self, tables: &mut Tables) -> Result<(), KernelError> {
        self.guarded(tables, |own, tables| {
            let spare = own.spare.take();
            let mut worker = own.worker_over(tables, spare)?;
            let found = worker.verify(own.checked..own.items.len());
            #[cfg(test)]
            let steps = worker.inspector.core.steps;
            let spare = if found.is_ok() {
                worker.inspector.core.retire()
            } else {
                None
            };
            #[cfg(test)]
            {
                own.steps = steps;
            }
            own.spare = spare;
            own.confirm(Vec::from([found.map_err(|(_, err)| err)?]))
        })
    }

    pub fn enlist(
        &mut self,
        tables: &mut Tables,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        self.guarded(tables, |own, tables| {
            own.afford(declarations)?;
            own.enlist_all(tables, declarations)
        })
    }

    pub fn enlist_entry(
        &mut self,
        tables: &mut Tables,
        entry: &Entry<'_>,
    ) -> Result<(), KernelError> {
        self.guarded(tables, |own, tables| {
            own.within([entry.params.len()])?;
            own.enlist_known(tables, entry)?;
            let count = if entry.hints.is_some() {
                &mut own.counts.definitions
            } else {
                &mut own.counts.theorems
            };
            *count = count.saturating_add(1);
            Ok(())
        })
    }

    fn enlist_known(&mut self, tables: &Tables, entry: &Entry<'_>) -> Result<(), KernelError> {
        let names = &tables.names;
        let param = |name: NameId| names.get(name).is_some_and(|text| !text.is_empty());
        if names.get(entry.name).is_none() || !entry.params.iter().all(|&name| param(name)) {
            return Err(KernelError::InvalidExpr);
        }
        let term = |id: ExportId| {
            let found = tables.terms.resolve_export(id);
            found.map(|id| TermId(id.0)).ok_or(KernelError::InvalidExpr)
        };
        let (ty, value) = (term(entry.ty)?, term(entry.value)?);
        let body = entry
            .hints
            .map_or(Body::Theorem(value), |hints| Body::Definition(value, hints));
        self.enlist_single(tables, entry.name, entry.params, ty, body)
    }

    fn enlist_single(
        &mut self,
        tables: &Tables,
        name: NameId,
        params: &[NameId],
        ty: TermId,
        body: Body,
    ) -> Result<(), KernelError> {
        let refuse = |tables: &Tables, code: Code| describe(&tables.names, code.fail(0));
        if self.library.place(name).is_some() {
            return Err(describe(&tables.names, Fail::Duplicate(name)));
        }
        let visible = self.library.constants.len();
        let id = self
            .library
            .note_params(params)
            .map_err(|code| refuse(tables, code))?;
        let (mut own, mut steps) = (Own::default(), 0);
        let mut draft = self.draft(tables, &mut own, &mut steps);
        let kind = kind_of(&mut draft, body);
        let constant = draft
            .made(params, ty, kind)
            .map_err(|code| refuse(tables, code))?;
        self.library
            .add(name, constant)
            .map_err(|code| refuse(tables, code))?;
        let task = Task::Single {
            name,
            params: id,
            ty,
            body,
        };
        self.push(tables, visible, task)?;
        if let Body::Definition(value, _) = body
            && let Some((word, native)) = native_word(&self.library, name)
        {
            let params = params.to_vec();
            let spare = self.spare.take();
            let mut core = self.inspector_over(tables, spare)?.core;
            core.look_back(self.library.constants.len());
            begin(&mut core, false);
            if core.heap.has_erased() {
                core.reset();
            }
            let certified = satisfies(&mut core, word, &Header { name, params, ty }, value);
            if certified.is_ok() {
                self.spare = core.retire();
            }
            if let Err(code) = certified
                && code.fail(0).exhausted()
            {
                return Err(refuse(tables, code));
            }
            if certified == Ok(true) {
                self.library.certify(word);
                if let Some(native) = native {
                    self.library.grant(name, native);
                }
            }
        }
        Ok(())
    }

    const fn draft<'a>(
        &'a self,
        tables: &'a Tables,
        own: &'a mut Own,
        steps: &'a mut u64,
    ) -> Draft<'a> {
        Draft {
            library: &self.library,
            visible: self.library.constants.len(),
            own,
            source: &tables.terms,
            levels: &tables.levels,
            meter: Meter {
                steps,
                ceiling: self.limits.max_steps,
            },
        }
    }

    fn push(&mut self, tables: &Tables, visible: usize, task: Task) -> Result<(), KernelError> {
        let small = |size: usize| u32::try_from(size).map_err(|_| KernelError::ArenaExhausted);
        self.items.push(Item {
            visible: small(visible)?,
            terms: small(tables.terms.base_len())?,
            task,
        });
        Ok(())
    }

    fn enlist_family(&mut self, tables: &Tables, block: Block) -> Result<(), KernelError> {
        let refuse = |tables: &Tables, code: Code| describe(&tables.names, code.fail(0));
        let types = block.types.iter().map(|decl| &decl.header);
        let ctors = block.ctors.iter().map(|decl| &decl.header);
        let recs = block.recs.iter().map(|decl| &decl.header);
        for header in types.chain(ctors).chain(recs) {
            self.library
                .note_params(&header.params)
                .map_err(|code| refuse(tables, code))?;
        }
        let visible = self.library.constants.len();
        let (mut own, mut steps) = (Own::default(), 0);
        let mut draft = self.draft(tables, &mut own, &mut steps);
        let foretold = foretell(&mut draft, &block, self.v320);
        draft.affordable().map_err(|code| refuse(tables, code))?;
        let mut certified = None;
        let task = if foretold == Ok(true) {
            Task::Family(try_box(block).ok_or_else(|| refuse(tables, Fail::Nodes.into()))?)
        } else {
            let spare = self.spare.take();
            let mut core = self.inspector_over(tables, spare)?.core;
            core.look_back(visible);
            certified = admit_family(&mut core, &block).map_err(|code| report(&core, code))?;
            own = core::mem::take(&mut core.own);
            self.spare = core.retire();
            Task::Done
        };
        self.library
            .absorb(own)
            .map_err(|code| refuse(tables, code))?;
        if let Some(word) = certified {
            self.library.certify(word);
        }
        self.push(tables, visible, task)
    }

    #[cfg(test)]
    pub(super) fn take_spare(&mut self) -> bool {
        self.spare.take().is_some()
    }

    #[cfg(test)]
    pub(super) fn certified(&self, word: super::words::Word) -> bool {
        let words = self
            .library
            .certified_before(self.library.constants.len())
            .words;
        words.wrapping_shr(word.at()) & 1 != 0
    }

    #[cfg(test)]
    pub(super) fn inside(
        &mut self,
        tables: &mut Tables,
        work: impl FnOnce(&mut Core<'_>),
    ) -> Result<(), KernelError> {
        self.guarded(tables, |own, tables| {
            let core = &mut own.inspector(tables)?.core;
            core.renew(0..tables.terms.base_len(), Kept::Every);
            core.look_back(own.library.constants.len());
            work(core);
            Ok(())
        })
    }

    fn guarded(
        &mut self,
        tables: &mut Tables,
        work: impl FnOnce(&mut Self, &mut Tables) -> Result<(), KernelError>,
    ) -> Result<(), KernelError> {
        if self.failed || !tables.belongs_to(&self.identity) {
            self.failed = true;
            return Err(KernelError::InvalidExpr);
        }
        let result = work(self, tables);
        self.failed = result.is_err();
        result
    }

    fn within(&self, sizes: impl IntoIterator<Item = usize>) -> Result<(), KernelError> {
        let mut left = self.limits.max_steps;
        for size in sizes {
            left = u64::try_from(size)
                .ok()
                .and_then(|size| left.checked_sub(size))
                .ok_or(KernelError::StepLimitExceeded)?;
        }
        Ok(())
    }

    fn afford(&self, declarations: &[Declaration]) -> Result<(), KernelError> {
        self.within([declarations.len()])?;
        for decl in declarations {
            self.within(lists(decl))?;
        }
        let family = declarations.iter().filter(|decl| {
            matches!(
                decl,
                Declaration::Inductive { .. }
                    | Declaration::Constructor { .. }
                    | Declaration::Recursor { .. }
            )
        });
        self.within(family.flat_map(lists))
    }

    fn enlist_all(
        &mut self,
        tables: &mut Tables,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        let refuse = |tables: &Tables, code: Code| describe(&tables.names, code.fail(0));
        let mut block = Block::default();
        for decl in declarations {
            if let Some(body) = self.simple(tables, decl)? {
                let header = header(tables, decl.header()).map_err(|code| refuse(tables, code))?;
                self.enlist_single(tables, header.name, &header.params, header.ty, body)?;
            } else {
                family(tables, decl, &mut block).map_err(|code| refuse(tables, code))?;
            }
        }
        if !block.types.is_empty() || !block.ctors.is_empty() || !block.recs.is_empty() {
            self.enlist_family(tables, block)?;
        }
        for decl in declarations {
            self.count(decl);
        }
        Ok(())
    }

    const fn count(&mut self, decl: &Declaration) {
        let counts = &mut self.counts;
        let slot = match decl {
            Declaration::Axiom { .. } => &mut counts.axioms,
            Declaration::Definition { .. } => &mut counts.definitions,
            Declaration::Theorem { .. } => &mut counts.theorems,
            Declaration::Opaque { .. } => &mut counts.opaques,
            Declaration::Quot { .. } => &mut counts.quots,
            Declaration::Inductive { .. } => &mut counts.inductives,
            Declaration::Constructor { .. } => &mut counts.constructors,
            Declaration::Recursor { .. } => &mut counts.recursors,
        };
        *slot = slot.saturating_add(1);
    }

    fn simple(&self, tables: &Tables, decl: &Declaration) -> Result<Option<Body>, KernelError> {
        let refuse = || KernelError::UnsafeDeclaration {
            decl: String::from(decl.name()),
        };
        let term = |id| term(tables, id).map_err(|code| describe(&tables.names, code.fail(0)));
        Ok(Some(match decl {
            Declaration::Axiom { is_unsafe, .. } => {
                if *is_unsafe {
                    return Err(refuse());
                }
                self.policy.check_axiom(decl.name())?;
                Body::Axiom
            }
            Declaration::Definition {
                value,
                hints,
                safety,
                ..
            } => {
                if *safety != Safety::Safe {
                    return Err(refuse());
                }
                Body::Definition(term(*value)?, *hints)
            }
            Declaration::Theorem { value, .. } => {
                let value = match *value {
                    Proof::Term(value) => value,
                    Proof::Export(id) => tables
                        .terms
                        .resolve_export(id)
                        .ok_or(KernelError::InvalidExpr)?,
                };
                Body::Theorem(term(value)?)
            }
            Declaration::Opaque {
                value, is_unsafe, ..
            } => {
                if *is_unsafe {
                    return Err(refuse());
                }
                Body::Opaque(term(*value)?)
            }
            Declaration::Quot { kind, .. } => Body::Quot(*kind),
            Declaration::Inductive { is_unsafe, .. }
            | Declaration::Constructor { is_unsafe, .. }
            | Declaration::Recursor { is_unsafe, .. } => {
                if *is_unsafe {
                    return Err(refuse());
                }
                return Ok(None);
            }
        }))
    }
}

fn owned(terms: &Source, id: ExprId) -> Res<TermId> {
    let term = TermId(id.0);
    if terms.owns(term) {
        Ok(term)
    } else {
        Err(Fail::Invalid.into())
    }
}

fn term(tables: &Tables, id: ExprId) -> Res<TermId> {
    owned(&tables.terms, id)
}

fn header(tables: &mut Tables, header: &DeclarationHeader) -> Res<Header> {
    if header.level_params.iter().any(String::is_empty) {
        return Err(Fail::Invalid.into());
    }
    let names = &mut tables.names;
    Ok(Header {
        name: names.intern(&header.name).ok_or(Fail::Nodes)?,
        params: intern_all(names, &header.level_params)?,
        ty: term(tables, header.ty)?,
    })
}

fn family(tables: &mut Tables, decl: &Declaration, block: &mut Block) -> Res<()> {
    let header = header(tables, decl.header())?;
    let names = &mut tables.names;
    match decl {
        Declaration::Inductive {
            num_params,
            num_indices,
            num_nested,
            all,
            ctors,
            is_rec,
            is_reflexive,
            flags,
            ..
        } => block.types.push(TypeDecl {
            header,
            params: *num_params,
            indices: *num_indices,
            nested: *num_nested,
            all: intern_all(names, all)?,
            ctors: intern_all(names, ctors)?,
            recursive: *is_rec,
            reflexive: *is_reflexive,
            flags: *flags,
        }),
        Declaration::Constructor {
            induct,
            cidx,
            num_params,
            num_fields,
            ..
        } => block.ctors.push(CtorDecl {
            header,
            induct: names.intern(induct).ok_or(Fail::Nodes)?,
            cidx: *cidx,
            params: *num_params,
            fields: *num_fields,
        }),
        Declaration::Recursor {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            ..
        } => {
            let mut found = Vec::with_capacity(rules.len());
            for rule in rules {
                found.push(RuleDecl {
                    ctor: names.intern(&rule.ctor).ok_or(Fail::Nodes)?,
                    fields: rule.nfields,
                    rhs: owned(&tables.terms, rule.rhs)?,
                });
            }
            block.recs.push(RecDecl {
                header,
                all: intern_all(names, all)?,
                params: *num_params,
                indices: *num_indices,
                motives: *num_motives,
                minors: *num_minors,
                rules: found,
                k: *k,
            });
        }
        _ => return Err(Fail::Invalid.into()),
    }
    Ok(())
}

fn intern_all(names: &mut NameTable, list: &[String]) -> Res<Vec<NameId>> {
    list.iter()
        .map(|name| names.intern(name).ok_or_else(|| Fail::Nodes.into()))
        .collect()
}
