use super::identity::Identity;
use super::source::{Records, Source};
use super::words::word_bytes;
use crate::expr::{ConstArgsId, ExportId, ExportNode, ExprId, LitId, Literal};
use crate::level::{Level, LevelArena, LevelId, NameId, NameTable};
use crate::limits::{Limits, payload_limit};
use crate::nat::Nat;

#[derive(Debug)]
pub struct Tables {
    owner: Option<u64>,
    pub(super) names: NameTable,
    pub(super) levels: LevelArena,
    pub(super) terms: Source,
}

impl Tables {
    #[must_use]
    pub fn new(limits: Limits, max_export: u32) -> Self {
        Self {
            owner: None,
            names: NameTable::with_max_bytes(
                payload_limit(limits.max_nodes).saturating_add(word_bytes()),
            ),
            levels: LevelArena::with_limits(limits),
            terms: Source::new(max_export),
        }
    }

    pub const fn settle(&mut self) {
        self.terms.settle();
    }

    pub(super) fn snapshot(&self) -> Self {
        Self {
            owner: self.owner,
            names: NameTable::with_max_bytes(0),
            levels: self.levels.clone(),
            terms: self.terms.snapshot(),
        }
    }

    pub(super) const fn claim(&mut self, owner: &Identity) -> bool {
        let free = self.owner.is_none();
        if free {
            self.owner = Some(owner.key());
        }
        free
    }

    pub(super) fn belongs_to(&self, owner: &Identity) -> bool {
        self.owner == Some(owner.key())
    }

    pub fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.names.intern_name(name)
    }

    #[must_use]
    pub fn name(&self, id: NameId) -> Option<&str> {
        self.names.get(id)
    }

    #[must_use]
    pub const fn names_len(&self) -> usize {
        self.names.len()
    }

    pub fn push_level(&mut self, level: Level) -> Option<LevelId> {
        match level {
            Level::Zero => Some(self.levels.zero()),
            Level::Succ(inner) => self.levels.succ(inner),
            Level::Max(a, b) => self.levels.max(a, b),
            Level::IMax(a, b) => self.levels.imax(a, b),
            Level::Param(name) => {
                self.names.get(name)?;
                self.levels.param(name)
            }
        }
    }

    #[must_use]
    pub fn level(&self, id: LevelId) -> Option<Level> {
        self.levels.get(id)
    }

    #[must_use]
    pub const fn levels_len(&self) -> usize {
        self.levels.len()
    }

    pub fn intern_levels(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        for &level in levels {
            self.levels.get(level)?;
        }
        self.terms.intern_levels(levels)
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        self.terms.intern_nat(value)
    }

    pub fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.terms.intern_text(text)
    }

    pub fn push_export(&mut self, node: ExportNode) -> Option<ExportId> {
        if let ExportNode::Const(name, _) | ExportNode::Proj(name, ..) = node {
            self.names.get(name)?;
        }
        self.terms.push_export(&self.levels, node)
    }

    #[inline]
    pub fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        self.terms.push_app(function, arg)
    }

    #[inline]
    pub fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        self.terms.append_run(most, records)
    }

    #[must_use]
    pub const fn export_len(&self) -> usize {
        self.terms.export_len()
    }

    #[must_use]
    pub const fn room(&self) -> usize {
        self.terms.room()
    }

    #[must_use]
    #[inline]
    pub fn export_id(&self, at: usize) -> Option<ExportId> {
        self.terms.export_id(at)
    }

    #[must_use]
    pub fn export_is_closed(&self, id: ExportId) -> bool {
        self.terms.export_is_closed(id)
    }

    #[must_use]
    pub fn resolve_export(&self, id: ExportId) -> Option<ExprId> {
        self.terms.resolve_export(id)
    }
}
