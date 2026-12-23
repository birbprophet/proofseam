use std::borrow::Cow;

use proofseam_kcheck_core::expr::{
    ConstArgsId, ExportId, ExportNode, ExprArena, ExprId, LitId, Literal,
};
use proofseam_kcheck_core::level::{LevelArena, LevelId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::Terms;

use super::Engine;

pub enum Store {
    Tree(Box<ExprArena>),
    Shared(Box<Terms>),
}

impl Store {
    pub fn new(engine: Engine, limits: Limits) -> Self {
        match engine {
            Engine::Current => Self::Tree(Box::new(ExprArena::with_max_nodes(limits.max_nodes))),
            Engine::Nbe(_, export) => {
                Self::Shared(Box::new(Terms::source(export, limits.max_nodes)))
            }
        }
    }

    #[inline]
    pub const fn export_len(&self) -> usize {
        match self {
            Self::Tree(exprs) => exprs.export_len(),
            Self::Shared(terms) => terms.export_len(),
        }
    }

    #[inline]
    pub fn export_id(&self, index: usize) -> Option<ExportId> {
        match self {
            Self::Tree(exprs) => exprs.export_id(index),
            Self::Shared(terms) => terms.export_id(index),
        }
    }

    pub fn export_is_closed(&self, id: ExportId) -> bool {
        match self {
            Self::Tree(exprs) => exprs.export_is_closed(id),
            Self::Shared(terms) => terms.export_is_closed(id),
        }
    }

    #[inline]
    pub fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        match self {
            Self::Tree(exprs) => exprs.push_app(function, arg),
            Self::Shared(terms) => terms.push_app(function, arg),
        }
    }

    #[inline]
    pub fn push_lam(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        match self {
            Self::Tree(exprs) => exprs.push_lam(ty, body),
            Self::Shared(terms) => terms.push_lam(ty, body),
        }
    }

    #[inline]
    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        match self {
            Self::Tree(exprs) => exprs.push_forall(ty, body),
            Self::Shared(terms) => terms.push_forall(ty, body),
        }
    }

    pub fn push_export(&mut self, levels: &LevelArena, node: ExportNode) -> Option<ExportId> {
        match self {
            Self::Tree(exprs) => exprs.push_export(node),
            Self::Shared(terms) => terms.push_export(levels, node),
        }
    }

    pub fn resolve_export(&mut self, id: ExportId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.resolve_export(id),
            Self::Shared(terms) => terms.resolve_export(id),
        }
    }

    pub fn resolve_body(&mut self, id: ExportId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.resolve_body(id),
            Self::Shared(terms) => terms.resolve_export(id),
        }
    }

    pub const fn settle_exports(&mut self) {
        if let Self::Tree(exprs) = self {
            exprs.settle_exports();
        }
    }

    pub fn intern_levels(&mut self, args: &[LevelId]) -> Option<ConstArgsId> {
        match self {
            Self::Tree(exprs) => exprs.intern_levels(args),
            Self::Shared(terms) => terms.intern_levels(args),
        }
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        match self {
            Self::Tree(exprs) => exprs.intern_nat(value),
            Self::Shared(terms) => terms.intern_nat(value),
        }
    }

    pub fn intern_text(&mut self, text: &str) -> Option<LitId> {
        match self {
            Self::Tree(exprs) => exprs.intern_text(Cow::Borrowed(text)),
            Self::Shared(terms) => terms.intern_text(text),
        }
    }

    #[cfg(test)]
    pub fn tree(&self) -> &ExprArena {
        static EMPTY: std::sync::OnceLock<ExprArena> = std::sync::OnceLock::new();
        match self {
            Self::Tree(exprs) => exprs,
            Self::Shared(_) => EMPTY.get_or_init(ExprArena::new),
        }
    }
}
