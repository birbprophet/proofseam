use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::admission::DeclarationAdmission;
use crate::env::{
    Declaration, DeclarationHeader, EnvError, Environment, QuotKind, RecursorRule, Safety,
};
pub use crate::error::KernelError;
use crate::expr::{ExprArena, ExprId};
pub use crate::infer::TypeChecker;
use crate::level::{LevelArena, NameId, NameTable};
use crate::primitive::PrimitiveRules;
pub use crate::state::CacheEvictionPolicy;
use crate::subst::check_expr_level_params;

pub(crate) trait DeclarationRules {
    fn validate_decl_header(
        &mut self,
        header: &DeclarationHeader,
    ) -> Result<Vec<NameId>, KernelError>;
    fn check_recursor_rules(
        &self,
        decl_name: &str,
        rules: &[RecursorRule],
        declared_param_ids: &[NameId],
    ) -> Result<(), KernelError>;
    fn check_value(
        &mut self,
        decl_name: &str,
        value: ExprId,
        expected_ty: ExprId,
        declared_params: &[NameId],
    ) -> Result<(), KernelError>;
    fn check_quot(
        &mut self,
        name: &str,
        kind: QuotKind,
        ty: ExprId,
        params: &[NameId],
    ) -> Result<(), KernelError>;
    fn check_standard_axiom(&mut self, header: &DeclarationHeader) -> Result<(), KernelError>;
}

impl DeclarationAdmission for TypeChecker<'_> {
    fn admit(&mut self, decl: &Declaration) -> Result<(), KernelError> {
        let header = decl.header();
        let declared_param_ids = self.validate_decl_header(header)?;
        match decl {
            Declaration::Axiom { is_unsafe, .. } => {
                ensure_safe(!*is_unsafe, &header.name)?;
                self.env.policy().check_axiom(&header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_standard_axiom(header)
            }
            Declaration::Definition { value, safety, .. } => {
                ensure_safe(*safety == Safety::Safe, &header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_value(&header.name, *value, header.ty, &declared_param_ids)
            }
            Declaration::Theorem { value, .. } => {
                let ty_level = self.ensure_sort_of(header.ty)?;
                if !self.levels.is_zero_equiv(ty_level) {
                    return Err(KernelError::TheoremNotProp {
                        decl: header.name.clone(),
                    });
                }
                let value = self
                    .exprs
                    .proof_term(*value)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.check_value(&header.name, value, header.ty, &declared_param_ids)
            }
            Declaration::Opaque {
                value, is_unsafe, ..
            } => {
                ensure_safe(!*is_unsafe, &header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_value(&header.name, *value, header.ty, &declared_param_ids)
            }
            Declaration::Quot { kind, .. } => {
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_quot(header.name.as_str(), *kind, header.ty, &declared_param_ids)
            }
            Declaration::Inductive { .. }
            | Declaration::Constructor { .. }
            | Declaration::Recursor { .. } => {
                Err(KernelError::InvalidInductive("expected a complete family"))
            }
        }
    }
}

impl DeclarationRules for TypeChecker<'_> {
    fn validate_decl_header(
        &mut self,
        header: &DeclarationHeader,
    ) -> Result<Vec<NameId>, KernelError> {
        self.checking_decl = true;
        if header.name.is_empty() {
            return Err(KernelError::Env(EnvError::EmptyName));
        }
        if self.env.contains(&header.name) {
            return Err(KernelError::Env(EnvError::DuplicateDeclaration {
                name: header.name.clone(),
            }));
        }
        let mut seen_params = BTreeSet::new();
        let mut declared_param_ids = Vec::with_capacity(header.level_params.len());
        for param in &header.level_params {
            if param.is_empty() {
                return Err(KernelError::Env(EnvError::EmptyLevelParam {
                    decl: header.name.clone(),
                }));
            }
            if !seen_params.insert(param.as_str()) {
                return Err(KernelError::Env(EnvError::DuplicateLevelParam {
                    decl: header.name.clone(),
                    param: param.clone(),
                }));
            }
            let pid = self
                .names
                .intern(param)
                .ok_or(KernelError::ArenaExhausted)?;
            declared_param_ids.push(pid);
        }
        if !self.exprs.is_closed(header.ty) || self.exprs.has_fvar(header.ty) {
            return Err(KernelError::OpenExpression {
                decl: header.name.clone(),
            });
        }
        if !check_expr_level_params(self.levels, self.exprs, header.ty, &declared_param_ids)? {
            return Err(KernelError::UndeclaredLevelParam {
                decl: header.name.clone(),
            });
        }
        Ok(declared_param_ids)
    }

    fn check_recursor_rules(
        &self,
        decl_name: &str,
        rules: &[RecursorRule],
        declared_param_ids: &[NameId],
    ) -> Result<(), KernelError> {
        for rule in rules {
            if !self.exprs.is_closed(rule.rhs) || self.exprs.has_fvar(rule.rhs) {
                return Err(KernelError::OpenExpression {
                    decl: String::from(decl_name),
                });
            }
            if !check_expr_level_params(self.levels, self.exprs, rule.rhs, declared_param_ids)? {
                return Err(KernelError::UndeclaredLevelParam {
                    decl: String::from(decl_name),
                });
            }
        }
        Ok(())
    }

    fn check_value(
        &mut self,
        decl_name: &str,
        value: ExprId,
        expected_ty: ExprId,
        declared_params: &[NameId],
    ) -> Result<(), KernelError> {
        if !self.exprs.is_closed(value) || self.exprs.has_fvar(value) {
            return Err(KernelError::OpenExpression {
                decl: String::from(decl_name),
            });
        }
        if !check_expr_level_params(self.levels, self.exprs, value, declared_params)? {
            return Err(KernelError::UndeclaredLevelParam {
                decl: String::from(decl_name),
            });
        }
        let actual_ty = self.infer_type(value)?;
        if !self.is_def_eq(actual_ty, expected_ty)? {
            return Err(KernelError::TypeMismatch {
                expected: expected_ty,
                actual: actual_ty,
            });
        }
        Ok(())
    }

    fn check_quot(
        &mut self,
        name: &str,
        kind: QuotKind,
        ty: ExprId,
        params: &[NameId],
    ) -> Result<(), KernelError> {
        let invalid = || KernelError::InvalidQuot {
            decl: String::from(name),
        };
        let expected_ty = match kind {
            QuotKind::Type => {
                if name != "Quot" || params.len() != 1 {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                let base = self.mk_quot_type_sig(u, u)?;
                if self.is_def_eq(ty, base)? {
                    return Ok(());
                }
                if !self.env.is_v320() {
                    return Err(invalid());
                }
                let zero = self.levels.zero();
                let one = self.levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
                let raised = self.levels.max(one, u).ok_or(KernelError::ArenaExhausted)?;
                let expected = self.mk_quot_type_sig(u, raised)?;
                if self.is_def_eq(ty, expected)? {
                    return Ok(());
                }
                return Err(invalid());
            }
            QuotKind::Ctor => {
                if name != "Quot.mk"
                    || params.len() != 1
                    || !self.env.has_quot("Quot", QuotKind::Type)
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_ctor_sig(u)?
            }
            QuotKind::Lift => {
                if name != "Quot.lift"
                    || params.len() != 2
                    || !self.env.has_quot("Quot", QuotKind::Type)
                    || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
                    || !self.env.primitives.contains("Eq")
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let v_param = *params.get(1).ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                let v = self
                    .levels
                    .param(v_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_lift_sig(u, v)?
            }
            QuotKind::Ind => {
                if name != "Quot.ind"
                    || params.len() != 1
                    || !self.env.has_quot("Quot", QuotKind::Type)
                    || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_ind_sig(u)?
            }
        };
        if !self.is_def_eq(ty, expected_ty)? {
            return Err(invalid());
        }
        Ok(())
    }

    fn check_standard_axiom(&mut self, header: &DeclarationHeader) -> Result<(), KernelError> {
        if header.name == "Quot.sound" {
            let raised_variants: &[bool] = if self.env.is_v320() {
                &[false, true]
            } else {
                &[false]
            };
            for &raised in raised_variants {
                if let Some(expected) = self.quot_sound_type(header, raised)?
                    && self.is_def_eq(header.ty, expected)?
                {
                    return Ok(());
                }
            }
            return Err(KernelError::InvalidStandardAxiom {
                decl: header.name.clone(),
            });
        }
        let expected = match header.name.as_str() {
            "propext" => self.propext_type(header)?,
            "Classical.choice" => self.choice_type(header)?,
            _ => return Ok(()),
        };
        if let Some(expected) = expected
            && self.is_def_eq(header.ty, expected)?
        {
            return Ok(());
        }
        Err(KernelError::InvalidStandardAxiom {
            decl: header.name.clone(),
        })
    }
}

fn ensure_safe(is_safe: bool, decl: &str) -> Result<(), KernelError> {
    if is_safe {
        Ok(())
    } else {
        Err(KernelError::UnsafeDeclaration {
            decl: String::from(decl),
        })
    }
}

pub(crate) fn isolated<T>(
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    f: impl FnOnce(&mut NameTable, &mut LevelArena, &mut ExprArena) -> Result<T, KernelError>,
) -> Result<T, KernelError> {
    let level_mark = levels.len();
    let expr_mark = exprs.open_scope();
    let result = f(names, levels, exprs);
    exprs
        .close_scope(expr_mark)
        .ok_or(KernelError::InvalidExpr)?;
    levels
        .rollback(level_mark)
        .ok_or(KernelError::InvalidExpr)?;
    exprs.keep_demanded().ok_or(KernelError::ArenaExhausted)?;
    result
}

pub fn check_and_insert_decl(
    env: &mut Environment,
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    decl: Declaration,
) -> Result<(), KernelError> {
    let primitive = isolated(names, levels, exprs, |names, levels, exprs| {
        let mut tc = TypeChecker::new(env, names, levels, exprs);
        tc.check_decl(&decl)?;
        tc.finish()?;
        Ok(tc.certify_primitive(&decl).ok().flatten())
    })?;
    env.insert(decl)?;
    if let Some(name) = primitive {
        env.primitives.insert(name);
    }
    Ok(())
}
