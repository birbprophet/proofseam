use std::collections::BTreeMap;

use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader};
use proofseam_kcheck_core::expr::{
    ConstArgsId, ExportId, ExportNode, Expr, ExprArena, ExprId, FVarId, Proof,
};
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Checker, Switches, Tables};
use proofseam_kcheck_core::policy::AxiomPolicy;

pub type Verdict = Result<(), KernelError>;

pub struct Source<'a> {
    pub names: &'a NameTable,
    pub levels: &'a LevelArena,
    pub exprs: &'a ExprArena,
    pub locals: &'a BTreeMap<FVarId, NameId>,
}

struct Translation<'a> {
    source: &'a Source<'a>,
    tables: Tables,
    done: BTreeMap<ExprId, ExportId>,
}

impl Translation<'_> {
    fn name(&mut self, id: NameId) -> Result<NameId, KernelError> {
        let text = self.source.names.get(id).ok_or(KernelError::InvalidExpr)?;
        self.tables
            .intern_name(text)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn level(&mut self, id: LevelId) -> Result<LevelId, KernelError> {
        let level = match self.source.levels.get(id).ok_or(KernelError::InvalidExpr)? {
            Level::Zero => Level::Zero,
            Level::Succ(inner) => Level::Succ(self.level(inner)?),
            Level::Max(a, b) => Level::Max(self.level(a)?, self.level(b)?),
            Level::IMax(a, b) => Level::IMax(self.level(a)?, self.level(b)?),
            Level::Param(name) => Level::Param(self.name(name)?),
        };
        self.tables
            .push_level(level)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn args(&mut self, levels: &[LevelId]) -> Result<ConstArgsId, KernelError> {
        let levels = levels
            .iter()
            .map(|&level| self.level(level))
            .collect::<Result<Vec<_>, _>>()?;
        self.tables
            .intern_levels(&levels)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn term(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let id = self.export(expr)?;
        self.tables
            .resolve_export(id)
            .ok_or(KernelError::InvalidExpr)
    }

    fn export(&mut self, expr: ExprId) -> Result<ExportId, KernelError> {
        if let Some(&known) = self.done.get(&expr) {
            return Ok(known);
        }
        let source = self.source;
        let node = match source.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
            Expr::BVar(idx) => ExportNode::BVar(idx),
            Expr::FVar(id) => {
                let name = *source
                    .locals
                    .get(&id)
                    .ok_or(KernelError::UnknownFVar { fvar: id })?;
                ExportNode::Const(self.name(name)?, self.args(&[])?)
            }
            Expr::Sort(level) => ExportNode::Sort(self.level(level)?),
            Expr::Const { name, levels } => {
                let args = source
                    .exprs
                    .get_levels(levels)
                    .ok_or(KernelError::InvalidExpr)?;
                ExportNode::Const(self.name(name)?, self.args(args)?)
            }
            Expr::App { fn_expr, arg_expr } => {
                ExportNode::App(self.export(fn_expr)?, self.export(arg_expr)?)
            }
            Expr::Lam { ty, body, .. } => ExportNode::Lam(self.export(ty)?, self.export(body)?),
            Expr::Forall { ty, body, .. } => {
                ExportNode::Forall(self.export(ty)?, self.export(body)?)
            }
            Expr::Let { ty, val, body, .. } => {
                ExportNode::Let(self.export(ty)?, self.export(val)?, self.export(body)?)
            }
            Expr::MData { expr } => ExportNode::Alias(self.export(expr)?),
            Expr::Lit(_) | Expr::Proj { .. } => return Err(KernelError::InvalidExpr),
        };
        let made = self
            .tables
            .push_export(node)
            .ok_or(KernelError::ArenaExhausted)?;
        self.done.insert(expr, made);
        Ok(made)
    }

    fn header(&mut self, header: &DeclarationHeader) -> Result<DeclarationHeader, KernelError> {
        Ok(DeclarationHeader {
            ty: self.term(header.ty)?,
            ..header.clone()
        })
    }

    fn declaration(&mut self, decl: &Declaration) -> Result<Declaration, KernelError> {
        let mut decl = decl.clone();
        let own = self.header(decl.header())?;
        match &mut decl {
            Declaration::Axiom { header, .. } => *header = own,
            Declaration::Definition { header, value, .. }
            | Declaration::Opaque { header, value, .. } => {
                *header = own;
                *value = self.term(*value)?;
            }
            Declaration::Theorem { header, value, .. } => {
                let Proof::Term(term) = *value else {
                    return Err(KernelError::InvalidExpr);
                };
                *header = own;
                *value = Proof::Term(self.term(term)?);
            }
            _ => return Err(KernelError::InvalidExpr),
        }
        Ok(decl)
    }
}

pub fn admit(
    source: &Source<'_>,
    accepted: &[Declaration],
    candidate: &Declaration,
    policy: &AxiomPolicy,
    limits: Limits,
) -> Result<Verdict, KernelError> {
    let run = |switches| -> Result<Verdict, KernelError> {
        let mut tables = Tables::new(limits, limits.max_nodes);
        let mut checker = Checker::new(&mut tables, policy.clone(), limits, switches, false)?;
        let mut translation = Translation {
            source,
            tables,
            done: BTreeMap::new(),
        };
        if !accepted.is_empty() {
            let mut prefix = Vec::with_capacity(accepted.len());
            for decl in accepted {
                prefix.push(translation.declaration(decl)?);
            }
            checker.admit(&mut translation.tables, &prefix)?;
        }
        let decl = translation.declaration(candidate)?;
        Ok(checker.admit(&mut translation.tables, &[decl]))
    };
    let cached = run(Switches::ALL)?;
    let plain = run(Switches::NONE)?;
    assert_eq!(
        cached.is_ok(),
        plain.is_ok(),
        "caches change the verdict: {cached:?} against {plain:?}"
    );
    Ok(cached)
}
