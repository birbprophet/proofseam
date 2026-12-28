use std::borrow::Cow;

use proofseam_kcheck_core::check::{KernelError, check_and_insert_decl};
use proofseam_kcheck_core::env::{Declaration, EnvCounts, Environment};
use proofseam_kcheck_core::expr::{
    ConstArgsId, ExportId, ExportNode, ExprArena, ExprId, LitId, Literal,
};
use proofseam_kcheck_core::inductive::check_and_insert_inductive;
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::{Limits, payload_limit};
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::{Entry, Records};
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::pool::Fault;
use super::store::Store;

pub struct Tree {
    pub exprs: ExprArena,
    names: NameTable,
    levels: LevelArena,
    env: Environment,
}

impl Tree {
    pub fn new(limits: Limits) -> Self {
        Self {
            exprs: ExprArena::with_max_nodes(limits.max_nodes),
            names: NameTable::with_max_bytes(payload_limit(limits.max_nodes)),
            levels: LevelArena::with_limits(limits),
            env: Environment::with_limits(AxiomPolicy::strict(), limits),
        }
    }
}

impl Store for Tree {
    fn begin(&mut self, policy: AxiomPolicy, v320: bool) -> Result<(), KernelError> {
        self.env = Environment::with_limits(policy, self.env.limits());
        self.env.set_v320(v320);
        Ok(())
    }

    fn counts(&self) -> EnvCounts {
        self.env.counts()
    }

    fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.names.intern_name(name)
    }

    fn name(&self, id: NameId) -> Option<&str> {
        self.names.get(id)
    }

    fn push_level(&mut self, level: Level) -> Option<LevelId> {
        match level {
            Level::Zero => Some(self.levels.zero()),
            Level::Succ(inner) => self.levels.succ(inner),
            Level::Max(a, b) => self.levels.max(a, b),
            Level::IMax(a, b) => self.levels.imax(a, b),
            Level::Param(name) => self.levels.param(name),
        }
    }

    fn intern_levels(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        self.exprs.intern_levels(levels)
    }

    fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        self.exprs.intern_nat(value)
    }

    fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.exprs.intern_text(Cow::Borrowed(text))
    }

    fn push_export(&mut self, node: ExportNode) -> Option<ExportId> {
        self.exprs.push_export(node)
    }

    fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        self.exprs.push_app(function, arg)
    }

    fn append_run(&mut self, _: usize, _: &mut impl Records) -> Option<usize> {
        Some(0)
    }

    fn export_len(&self) -> usize {
        self.exprs.export_len()
    }

    fn room(&self) -> usize {
        0
    }

    fn export_id(&self, at: usize) -> Option<ExportId> {
        self.exprs.export_id(at)
    }

    fn export_is_closed(&mut self, id: ExportId) -> bool {
        self.exprs.export_is_closed(id)
    }

    fn resolve_type(&mut self, id: ExportId) -> Option<ExprId> {
        self.exprs.resolve_export(id)
    }

    fn resolve_body(&mut self, id: ExportId) -> Option<ExprId> {
        self.exprs.resolve_body(id)
    }

    fn admit(&mut self, mut declarations: Vec<Declaration>) -> Result<(), KernelError> {
        let single = matches!(
            declarations.as_slice(),
            [Declaration::Axiom { .. }
                | Declaration::Definition { .. }
                | Declaration::Theorem { .. }
                | Declaration::Opaque { .. }
                | Declaration::Quot { .. }]
        );
        if let Some(decl) = single.then(|| declarations.pop()).flatten() {
            check_and_insert_decl(
                &mut self.env,
                &mut self.names,
                &mut self.levels,
                &mut self.exprs,
                decl,
            )?;
        } else {
            check_and_insert_inductive(
                &mut self.env,
                &mut self.names,
                &mut self.levels,
                &mut self.exprs,
                declarations,
            )?;
        }
        self.exprs.settle_exports();
        Ok(())
    }

    fn admit_entry(&mut self, _: &Entry<'_>) -> Option<Result<(), KernelError>> {
        None
    }

    fn ripe(&self) -> bool {
        false
    }

    fn settle(&mut self) -> Result<(), Fault> {
        Ok(())
    }

    fn reclaim(&mut self) -> Result<(), Fault> {
        Ok(())
    }
}
