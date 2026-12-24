use alloc::string::String;
use alloc::vec::Vec;

use super::decl::{Body, Header, admit};
use super::fail::{Fail, Res};
use super::inductive::{Block, CtorDecl, RecDecl, RuleDecl, TypeDecl, admit_family};
use super::state::{Core, Switches};
use super::term::{TermId, Terms};
use crate::check::KernelError;
use crate::env::{Declaration, DeclarationHeader, EnvCounts, EnvError, ReducibilityHint, Safety};
use crate::expr::{ExportId, ExprId, Proof};
use crate::level::{Level, LevelArena, LevelId, NameId, NameTable};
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

#[derive(Clone, Debug)]
struct Mark<T> {
    len: usize,
    last: Option<T>,
}

fn last_name(names: &NameTable, len: usize) -> Option<&str> {
    names.get(NameId(u32::try_from(len.checked_sub(1)?).ok()?))
}

fn last_level(levels: &LevelArena, len: usize) -> Option<Level> {
    levels.get(LevelId(u32::try_from(len.checked_sub(1)?).ok()?))
}

fn mark_names(names: &NameTable) -> Mark<String> {
    Mark {
        len: names.len(),
        last: last_name(names, names.len()).map(String::from),
    }
}

pub struct Checker {
    core: Core,
    names: Mark<String>,
    levels: Mark<Level>,
    terms: Option<u64>,
    counts: EnvCounts,
    failed: bool,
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
        Fail::Arity(name) => KernelError::LevelParamCountMismatch {
            name: text(name),
            expected: 0,
            got: 0,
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
        Fail::Undeclared(name) => KernelError::UndeclaredLevelParam { decl: text(name) },
        Fail::NotProp(name) => KernelError::TheoremNotProp { decl: text(name) },
        Fail::Quot(name) => KernelError::InvalidQuot { decl: text(name) },
        Fail::Standard(name) => KernelError::InvalidStandardAxiom { decl: text(name) },
    }
}

impl Checker {
    pub fn new(
        names: &mut NameTable,
        policy: AxiomPolicy,
        limits: Limits,
        switches: Switches,
        v320: bool,
    ) -> Result<Self, KernelError> {
        let mut core = match Core::new(names, policy, limits, switches) {
            Ok(core) => core,
            Err(code) => return Err(describe(names, code.fail(0))),
        };
        core.v320 = v320;
        Ok(Self {
            core,
            names: mark_names(names),
            levels: Mark { len: 0, last: None },
            terms: None,
            counts: EnvCounts::default(),
            failed: false,
        })
    }

    #[must_use]
    pub const fn counts(&self) -> EnvCounts {
        self.counts
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.core.constants.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.core.constants.is_empty()
    }

    pub fn admit(
        &mut self,
        names: &mut NameTable,
        levels: &mut LevelArena,
        terms: &mut Terms,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        if self.failed {
            return Err(KernelError::InvalidExpr);
        }
        self.bind(names, levels, terms)?;
        let result = self.borrowing(levels, terms, |own| own.admit_all(names, declarations));
        self.names = mark_names(names);
        result
    }

    pub fn admit_entry(
        &mut self,
        names: &NameTable,
        levels: &mut LevelArena,
        terms: &mut Terms,
        entry: &Entry<'_>,
    ) -> Result<(), KernelError> {
        if self.failed {
            return Err(KernelError::InvalidExpr);
        }
        self.bind(names, levels, terms)?;
        let result = self.borrowing(levels, terms, |own| {
            own.note_copies(names)?;
            own.admit_known(names, entry)
                .map_err(|code| describe(names, code.fail(own.core.fault)))?;
            let count = if entry.hints.is_some() {
                &mut own.counts.definitions
            } else {
                &mut own.counts.theorems
            };
            *count = count.saturating_add(1);
            Ok(())
        });
        self.names = mark_names(names);
        result
    }

    fn admit_known(&mut self, names: &NameTable, entry: &Entry<'_>) -> Res<()> {
        let known = |name: NameId| names.get(name).is_some_and(|text| !text.is_empty());
        if !known(entry.name) || !entry.params.iter().all(|&name| known(name)) {
            return Err(Fail::Invalid.into());
        }
        let term = |id: ExportId| {
            let found = self.core.heap.terms.resolve_export(id);
            self.term(found.ok_or(Fail::Invalid)?)
        };
        let header = Header {
            name: entry.name,
            params: entry.params.to_vec(),
            ty: term(entry.ty)?,
        };
        let value = term(entry.value)?;
        let body = entry
            .hints
            .map_or(Body::Theorem(value), |hints| Body::Definition(value, hints));
        admit(&mut self.core, &header, body)
    }

    fn bind(
        &mut self,
        names: &NameTable,
        levels: &LevelArena,
        terms: &Terms,
    ) -> Result<(), KernelError> {
        let known = self.names.len <= names.len()
            && last_name(names, self.names.len) == self.names.last.as_deref()
            && self.levels.len <= levels.len()
            && last_level(levels, self.levels.len) == self.levels.last
            && self.terms.is_none_or(|own| own == terms.key());
        if known {
            return Ok(());
        }
        self.failed = true;
        Err(KernelError::InvalidExpr)
    }

    #[cfg(test)]
    pub(super) const fn core(&mut self) -> &mut Core {
        &mut self.core
    }

    #[cfg(test)]
    pub(super) fn forget(
        &mut self,
        levels: &mut LevelArena,
        terms: &mut Terms,
    ) -> Result<(), KernelError> {
        self.borrowing(levels, terms, |own| {
            own.core.reset();
            Ok(())
        })
    }

    fn borrowing(
        &mut self,
        levels: &mut LevelArena,
        terms: &mut Terms,
        work: impl FnOnce(&mut Self) -> Result<(), KernelError>,
    ) -> Result<(), KernelError> {
        core::mem::swap(levels, &mut self.core.levels);
        core::mem::swap(terms, &mut self.core.heap.terms);
        let result = work(self);
        core::mem::swap(levels, &mut self.core.levels);
        core::mem::swap(terms, &mut self.core.heap.terms);
        self.failed = result.is_err();
        self.levels = Mark {
            len: levels.len(),
            last: last_level(levels, levels.len()),
        };
        self.terms = Some(terms.key());
        result
    }

    fn note_copies(&mut self, names: &NameTable) -> Result<(), KernelError> {
        if !self.core.caches.enabled(10) {
            return Ok(());
        }
        let noted = self.core.heap.terms.note_copies();
        noted.map_err(|code| describe(names, code.fail(0)))
    }

    fn admit_all(
        &mut self,
        names: &mut NameTable,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        self.note_copies(names)?;
        let mut block = Block::default();
        for decl in declarations {
            if let Some(body) = self.simple(names, decl)? {
                let header = self
                    .header(names, decl.header())
                    .map_err(|code| describe(names, code.fail(self.core.fault)))?;
                admit(&mut self.core, &header, body)
                    .map_err(|code| describe(names, code.fail(self.core.fault)))?;
            } else {
                self.family(names, decl, &mut block)
                    .map_err(|code| describe(names, code.fail(self.core.fault)))?;
            }
        }
        if !block.types.is_empty() || !block.ctors.is_empty() || !block.recs.is_empty() {
            admit_family(&mut self.core, names, &block)
                .map_err(|code| describe(names, code.fail(self.core.fault)))?;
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

    fn term(&self, id: ExprId) -> Res<TermId> {
        let term = TermId(id.0);
        if self.core.heap.terms.owns(term) {
            Ok(term)
        } else {
            Err(Fail::Invalid.into())
        }
    }

    fn header(&self, names: &mut NameTable, header: &DeclarationHeader) -> Res<Header> {
        if header.name.is_empty() || header.level_params.iter().any(String::is_empty) {
            return Err(Fail::Invalid.into());
        }
        Ok(Header {
            name: names.intern(&header.name).ok_or(Fail::Nodes)?,
            params: intern_all(names, &header.level_params)?,
            ty: self.term(header.ty)?,
        })
    }

    fn simple(&self, names: &NameTable, decl: &Declaration) -> Result<Option<Body>, KernelError> {
        let refuse = || KernelError::UnsafeDeclaration {
            decl: String::from(decl.name()),
        };
        let term = |id| {
            self.term(id)
                .map_err(|code| describe(names, code.fail(self.core.fault)))
        };
        Ok(Some(match decl {
            Declaration::Axiom { is_unsafe, .. } => {
                if *is_unsafe {
                    return Err(refuse());
                }
                self.core.policy.check_axiom(decl.name())?;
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
                    Proof::Export(id) => self
                        .core
                        .heap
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

    fn family(&self, names: &mut NameTable, decl: &Declaration, block: &mut Block) -> Res<()> {
        let header = self.header(names, decl.header())?;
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
                        rhs: self.term(rule.rhs)?,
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
}

fn intern_all(names: &mut NameTable, list: &[String]) -> Res<Vec<NameId>> {
    list.iter()
        .map(|name| names.intern(name).ok_or_else(|| Fail::Nodes.into()))
        .collect()
}
