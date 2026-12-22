use alloc::string::String;
use alloc::vec::Vec;

use super::decl::{Body, Header};
use super::inductive::{Block, CtorDecl, RecDecl, RuleDecl, TypeDecl};
use super::table::index;
use super::term::{Node, TermId};
use super::{Core, Fail, Res, Switches};
use crate::check::KernelError;
use crate::env::{Declaration, DeclarationHeader, EnvCounts, EnvError, Safety};
use crate::expr::{Expr, ExprArena, ExprId, Literal};
use crate::level::{Level, LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

pub struct Checker {
    core: Core,
    levels: Vec<LevelId>,
    terms: Vec<TermId>,
    counts: EnvCounts,
    failed: bool,
}

fn describe(names: &NameTable, fail: Fail) -> KernelError {
    let text = |name| String::from(names.get(name).unwrap_or_default());
    match fail {
        Fail::Steps => KernelError::StepLimitExceeded,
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
        Fail::NotSort(term) => KernelError::ExpectedSort {
            expr: ExprId(term.0),
        },
        Fail::NotFunction(term) => KernelError::ExpectedFunction {
            expr: ExprId(term.0),
        },
        Fail::Mismatch(term) => KernelError::TypeMismatch {
            expected: ExprId(term.0),
            actual: ExprId(term.0),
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
            Err(fail) => return Err(describe(names, fail)),
        };
        core.v320 = v320;
        Ok(Self {
            core,
            levels: Vec::new(),
            terms: Vec::new(),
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

    pub fn import(&mut self, levels: &LevelArena, exprs: &ExprArena) -> Result<(), KernelError> {
        self.import_all(levels, exprs).map_err(|fail| {
            self.failed = true;
            match fail {
                Fail::Nodes => KernelError::ArenaExhausted,
                _ => KernelError::InvalidExpr,
            }
        })
    }

    fn import_all(&mut self, levels: &LevelArena, exprs: &ExprArena) -> Res<()> {
        while self.levels.len() < levels.len() {
            let id = u32::try_from(self.levels.len()).map_err(|_| Fail::Nodes)?;
            let node = levels.get(LevelId(id)).ok_or(Fail::Invalid)?;
            let own = &mut self.core.levels;
            let map = |l: LevelId| self.levels.get(index(l.0)).copied().ok_or(Fail::Invalid);
            let made = match node {
                Level::Zero => Some(own.zero()),
                Level::Succ(inner) => own.succ(map(inner)?),
                Level::Max(a, b) => own.max(map(a)?, map(b)?),
                Level::IMax(a, b) => own.imax(map(a)?, map(b)?),
                Level::Param(name) => own.param(name),
            };
            self.levels.push(made.ok_or(Fail::Nodes)?);
        }
        self.terms
            .reserve(exprs.len().saturating_sub(self.terms.len()));
        while self.terms.len() < exprs.len() {
            let id = u32::try_from(self.terms.len()).map_err(|_| Fail::Nodes)?;
            let expr = exprs.get(ExprId(id)).ok_or(Fail::Invalid)?;
            let term = self.import_expr(exprs, expr)?;
            self.terms.push(term);
        }
        Ok(())
    }

    fn import_expr(&mut self, exprs: &ExprArena, expr: Expr) -> Res<TermId> {
        let map = |e: ExprId| self.terms.get(index(e.0)).copied().ok_or(Fail::Invalid);
        let node = match expr {
            Expr::BVar(idx) => Node::BVar(idx),
            Expr::FVar(_) => return Err(Fail::Invalid),
            Expr::Sort(level) => Node::Sort(*self.levels.get(index(level.0)).ok_or(Fail::Invalid)?),
            Expr::Const { name, levels } => {
                let mut list = Vec::new();
                for level in exprs.get_levels(levels).ok_or(Fail::Invalid)? {
                    list.push(*self.levels.get(index(level.0)).ok_or(Fail::Invalid)?);
                }
                Node::Const {
                    name,
                    levels: self.core.heap.terms.level_list(&list)?,
                }
            }
            Expr::App { fn_expr, arg_expr } => Node::App(map(fn_expr)?, map(arg_expr)?),
            Expr::Lam { ty, body, .. } => Node::Lam(map(ty)?, map(body)?),
            Expr::Forall { ty, body, .. } => Node::Pi(map(ty)?, map(body)?),
            Expr::Let { ty, val, body, .. } => Node::Let(map(ty)?, map(val)?, map(body)?),
            Expr::Lit(Literal::Nat(id)) => {
                let value = exprs.get_nat_lit(id).ok_or(Fail::Invalid)?.clone();
                Node::Nat(self.core.heap.terms.nat(value)?)
            }
            Expr::Lit(Literal::Str(id)) => {
                let text = exprs.get_str_lit(id).ok_or(Fail::Invalid)?;
                Node::Str(self.core.heap.terms.string(text)?)
            }
            Expr::Lit(Literal::Bytes(id)) => {
                let text = exprs.get_str_lit(id).ok_or(Fail::Invalid)?;
                Node::Bytes(self.core.heap.terms.string(text)?)
            }
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => Node::Proj {
                name: type_name,
                idx,
                value: map(struct_expr)?,
            },
            Expr::MData { expr } => return map(expr),
        };
        self.core.heap.terms.base(&self.core.levels, node)
    }

    pub fn admit(
        &mut self,
        names: &mut NameTable,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        if self.failed {
            return Err(KernelError::InvalidExpr);
        }
        let result = self.admit_all(names, declarations);
        self.failed = result.is_err();
        result
    }

    fn admit_all(
        &mut self,
        names: &mut NameTable,
        declarations: &[Declaration],
    ) -> Result<(), KernelError> {
        let mut block = Block::default();
        for decl in declarations {
            if let Some(body) = self.simple(names, decl)? {
                let header = self
                    .header(names, decl.header())
                    .map_err(|fail| describe(names, fail))?;
                self.core
                    .admit(&header, body)
                    .map_err(|fail| describe(names, fail))?;
            } else {
                self.family(names, decl, &mut block)
                    .map_err(|fail| describe(names, fail))?;
            }
            self.count(decl);
        }
        if !block.types.is_empty() || !block.ctors.is_empty() || !block.recs.is_empty() {
            self.core
                .admit_family(names, &block)
                .map_err(|fail| describe(names, fail))?;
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
        self.terms.get(index(id.0)).copied().ok_or(Fail::Invalid)
    }

    fn header(&self, names: &mut NameTable, header: &DeclarationHeader) -> Res<Header> {
        if header.name.is_empty() || header.level_params.iter().any(String::is_empty) {
            return Err(Fail::Invalid);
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
        let term = |id| self.term(id).map_err(|fail| describe(names, fail));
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
            Declaration::Theorem { value, .. } => Body::Theorem(term(*value)?),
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
            _ => return Err(Fail::Invalid),
        }
        Ok(())
    }
}

fn intern_all(names: &mut NameTable, list: &[String]) -> Res<Vec<NameId>> {
    list.iter()
        .map(|name| names.intern(name).ok_or(Fail::Nodes))
        .collect()
}
