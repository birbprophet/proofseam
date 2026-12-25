use std::fmt;

use proofseam_kcheck_core::env::EnvCounts;
use proofseam_kcheck_core::policy::PolicyError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckErrorKind {
    Parse,
    Exporter,
    TypeCheck,
    Limit,
    Policy(String),
    Duplicate,
    Io,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckError {
    pub kind: CheckErrorKind,
    pub line: usize,
    pub message: String,
}

impl CheckError {
    pub(super) fn parse(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Parse,
            line,
            message: message.into(),
        }
    }

    pub(super) fn type_check(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::TypeCheck,
            line,
            message: message.into(),
        }
    }

    pub(super) fn policy(line: usize, err: PolicyError) -> Self {
        let message = err.to_string();
        let PolicyError::DisallowedAxiom { name } = err;
        Self {
            kind: CheckErrorKind::Policy(name),
            line,
            message,
        }
    }

    pub(super) fn duplicate(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Duplicate,
            line,
            message: message.into(),
        }
    }

    pub(super) fn io(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Io,
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line == 0 {
            f.write_str(&self.message)
        } else {
            write!(f, "line {}: {}", self.line, self.message)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamSummary {
    pub format_version: String,
    pub lean_version: String,
    pub names_count: usize,
    pub levels_count: usize,
    pub exprs_count: usize,
    pub total_decls: usize,
    pub counts: EnvCounts,
}
