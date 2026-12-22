use alloc::string::String;
use core::fmt;

use crate::env::EnvError;
use crate::expr::{ExprId, FVarId};
use crate::policy::PolicyError;
use crate::subst::SubstError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelError {
    Env(EnvError),
    Subst(SubstError),
    Policy(PolicyError),
    LooseBVar {
        idx: u32,
    },
    UnknownFVar {
        fvar: FVarId,
    },
    UnknownConst {
        name: String,
    },
    LevelParamCountMismatch {
        name: String,
        expected: usize,
        got: usize,
    },
    UndeclaredLevelParam {
        decl: String,
    },
    OpenExpression {
        decl: String,
    },
    ExpectedSort {
        expr: ExprId,
    },
    ExpectedFunction {
        expr: ExprId,
    },
    TypeMismatch {
        expected: ExprId,
        actual: ExprId,
    },
    TheoremNotProp {
        decl: String,
    },
    UnsafeDeclaration {
        decl: String,
    },
    InvalidProjection {
        type_name: String,
        idx: u32,
    },
    InvalidInductive(&'static str),
    InvalidQuot {
        decl: String,
    },
    InvalidStandardAxiom {
        decl: String,
    },
    NatLimitExceeded,
    StepLimitExceeded,
    DepthLimitExceeded,
    ArenaExhausted,
    InvalidExpr,
}

impl From<EnvError> for KernelError {
    fn from(value: EnvError) -> Self {
        match value {
            EnvError::PolicyViolation(err) => Self::Policy(err),
            other => Self::Env(other),
        }
    }
}

impl From<SubstError> for KernelError {
    fn from(value: SubstError) -> Self {
        match value {
            SubstError::WorkLimitExceeded => Self::StepLimitExceeded,
            other => Self::Subst(other),
        }
    }
}

impl From<PolicyError> for KernelError {
    fn from(value: PolicyError) -> Self {
        Self::Policy(value)
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Env(err) => fmt::Display::fmt(err, f),
            Self::Subst(err) => fmt::Display::fmt(err, f),
            Self::Policy(err) => fmt::Display::fmt(err, f),
            Self::LooseBVar { idx } => write!(f, "loose bound variable #{idx}"),
            Self::UnknownFVar { fvar } => write!(f, "unknown free variable #{}", fvar.0),
            Self::UnknownConst { name } => write!(f, "unknown constant: {name}"),
            Self::LevelParamCountMismatch {
                name,
                expected,
                got,
            } => write!(
                f,
                "universe level argument count mismatch for {name}: expected {expected}, got {got}"
            ),
            Self::UndeclaredLevelParam { decl } => {
                write!(f, "undeclared universe parameter in declaration {decl}")
            }
            Self::OpenExpression { decl } => {
                write!(f, "open expression with loose bound variables in {decl}")
            }
            Self::ExpectedSort { expr } => write!(f, "expected Sort for expression #{}", expr.0),
            Self::ExpectedFunction { expr } => {
                write!(f, "expected function type for expression #{}", expr.0)
            }
            Self::TypeMismatch { expected, actual } => write!(
                f,
                "type mismatch: expected expr #{}, got expr #{}",
                expected.0, actual.0
            ),
            Self::TheoremNotProp { decl } => {
                write!(f, "theorem {decl} must have type in Prop (Sort 0)")
            }
            Self::UnsafeDeclaration { decl } => {
                write!(f, "unsafe or non-safe declaration rejected: {decl}")
            }
            Self::InvalidProjection { type_name, idx } => {
                write!(f, "invalid projection {type_name}.{idx}")
            }
            Self::InvalidInductive(reason) => write!(f, "invalid inductive block: {reason}"),
            Self::InvalidQuot { decl } => write!(f, "invalid quotient declaration: {decl}"),
            Self::InvalidStandardAxiom { decl } => {
                write!(f, "standard axiom does not have its canonical type: {decl}")
            }
            Self::NatLimitExceeded => f.write_str("natural number size limit exceeded"),
            Self::StepLimitExceeded => f.write_str("kernel reduction step limit exceeded"),
            Self::DepthLimitExceeded => f.write_str("kernel recursion depth limit exceeded"),
            Self::ArenaExhausted => f.write_str("arena capacity exhausted"),
            Self::InvalidExpr => f.write_str("invalid expression id"),
        }
    }
}

impl core::error::Error for KernelError {}
