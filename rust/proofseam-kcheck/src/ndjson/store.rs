use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::env::{Declaration, EnvCounts};
use proofseam_kcheck_core::expr::{ConstArgsId, ExportId, ExportNode, ExprId, LitId, Literal};
use proofseam_kcheck_core::level::{Level, LevelId, NameId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::{Checker, Entry, Records, Switches, Tables};
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::pool::{Fault, Pool};

pub trait Store {
    fn begin(&mut self, policy: AxiomPolicy, v320: bool) -> Result<(), KernelError>;
    fn counts(&self) -> EnvCounts;
    fn intern_name(&mut self, name: &str) -> Option<NameId>;
    fn name(&self, id: NameId) -> Option<&str>;
    fn push_level(&mut self, level: Level) -> Option<LevelId>;
    fn intern_levels(&mut self, levels: &[LevelId]) -> Option<ConstArgsId>;
    fn intern_nat(&mut self, value: Nat) -> Option<Literal>;
    fn intern_text(&mut self, text: &str) -> Option<LitId>;
    fn push_export(&mut self, node: ExportNode) -> Option<ExportId>;
    fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId>;
    fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize>;
    fn export_len(&self) -> usize;
    fn room(&self) -> usize;
    fn export_id(&self, at: usize) -> Option<ExportId>;
    fn export_is_closed(&self, id: ExportId) -> bool;
    fn resolve_type(&mut self, id: ExportId) -> Option<ExprId>;
    fn resolve_body(&mut self, id: ExportId) -> Option<ExprId>;
    fn admit(&mut self, declarations: Vec<Declaration>) -> Result<(), KernelError>;
    fn admit_entry(&mut self, entry: &Entry<'_>) -> Option<Result<(), KernelError>>;
    fn settle(&mut self) -> Result<(), Fault>;
}

const MOST_OUTLINED_JOBS: usize = 2;

pub struct Shared {
    limits: Limits,
    switches: Switches,
    tables: Tables,
    checker: Option<Checker>,
    pool: Pool,
}

impl Shared {
    pub fn new(limits: Limits, max_export: u32, switches: Switches, pool: Pool) -> Self {
        let mut tables = Tables::new(limits, max_export);
        if pool.jobs > MOST_OUTLINED_JOBS {
            tables.forgo_outlines();
        }
        Self {
            limits,
            switches,
            tables,
            checker: None,
            pool,
        }
    }

    #[cfg(test)]
    pub fn contents(&mut self) -> String {
        self.tables.seal();
        let text = format!("{:?}", self.tables);
        text.split_once("names:")
            .map_or_default(|(_, rest)| rest.into())
    }
}

impl Store for Shared {
    fn begin(&mut self, policy: AxiomPolicy, v320: bool) -> Result<(), KernelError> {
        let made = Checker::new(&mut self.tables, policy, self.limits, self.switches, v320)?;
        self.checker = Some(made);
        Ok(())
    }

    fn counts(&self) -> EnvCounts {
        self.checker.as_ref().map_or_default(Checker::counts)
    }

    fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.tables.intern_name(name)
    }

    #[inline]
    fn name(&self, id: NameId) -> Option<&str> {
        self.tables.name(id)
    }

    fn push_level(&mut self, level: Level) -> Option<LevelId> {
        self.tables.push_level(level)
    }

    fn intern_levels(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        self.tables.intern_levels(levels)
    }

    fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        self.tables.intern_nat(value)
    }

    fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.tables.intern_text(text)
    }

    #[inline]
    fn push_export(&mut self, node: ExportNode) -> Option<ExportId> {
        self.tables.push_export(node)
    }

    #[inline]
    fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        self.tables.push_app(function, arg)
    }

    #[inline]
    fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        self.tables.append_run(most, records)
    }

    #[inline]
    fn export_len(&self) -> usize {
        self.tables.export_len()
    }

    #[inline]
    fn room(&self) -> usize {
        self.tables.room()
    }

    #[inline]
    fn export_id(&self, at: usize) -> Option<ExportId> {
        self.tables.export_id(at)
    }

    fn export_is_closed(&self, id: ExportId) -> bool {
        self.tables.export_is_closed(id)
    }

    fn resolve_type(&mut self, id: ExportId) -> Option<ExprId> {
        self.tables.resolve_export(id)
    }

    fn resolve_body(&mut self, id: ExportId) -> Option<ExprId> {
        self.tables.resolve_export(id)
    }

    fn admit(&mut self, declarations: Vec<Declaration>) -> Result<(), KernelError> {
        self.checker
            .as_mut()
            .ok_or(KernelError::InvalidExpr)?
            .enlist(&mut self.tables, &declarations)
    }

    fn admit_entry(&mut self, entry: &Entry<'_>) -> Option<Result<(), KernelError>> {
        let checker = self.checker.as_mut()?;
        Some(checker.enlist_entry(&mut self.tables, entry))
    }

    fn settle(&mut self) -> Result<(), Fault> {
        let Some(checker) = &mut self.checker else {
            return Ok(());
        };
        self.tables.seal();
        let found = self.pool.check(checker, &self.tables)?;
        if checker.failed() {
            return Err(Fault::Failed);
        }
        checker.confirm(found).map_err(|_| Fault::Broken)
    }
}
