use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::expr::ExprId;
use crate::limits::Limits;
use crate::policy::{AxiomPolicy, PolicyError};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Safety {
    Safe,
    Partial,
    Unsafe,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecursorRule {
    pub ctor: String,
    pub nfields: u32,
    pub rhs: ExprId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationHeader {
    pub name: String,
    pub level_params: alloc::vec::Vec<String>,
    pub ty: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InductiveFlags {
    V310,
    V320 {
        is_impredicative: bool,
        is_k: bool,
        has_projections: bool,
        has_eta: bool,
        has_large_elim: bool,
    },
}

impl InductiveFlags {
    #[must_use]
    pub const fn allows_projections(self) -> bool {
        match self {
            Self::V320 {
                has_projections, ..
            } => has_projections,
            Self::V310 => true,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Declaration {
    Axiom {
        header: DeclarationHeader,
        is_unsafe: bool,
    },
    Definition {
        header: DeclarationHeader,
        value: ExprId,
        hints: ReducibilityHint,
        safety: Safety,
        all: alloc::vec::Vec<String>,
    },
    Theorem {
        header: DeclarationHeader,
        value: ExprId,
        all: alloc::vec::Vec<String>,
    },
    Opaque {
        header: DeclarationHeader,
        value: ExprId,
        is_unsafe: bool,
        all: alloc::vec::Vec<String>,
    },
    Quot {
        header: DeclarationHeader,
        kind: QuotKind,
    },
    Inductive {
        header: DeclarationHeader,
        is_unsafe: bool,
        num_params: u32,
        num_indices: u32,
        num_nested: u32,
        all: alloc::vec::Vec<String>,
        ctors: alloc::vec::Vec<String>,
        is_rec: bool,
        is_reflexive: bool,
        flags: InductiveFlags,
    },
    Constructor {
        header: DeclarationHeader,
        is_unsafe: bool,
        induct: String,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
    },
    Recursor {
        header: DeclarationHeader,
        is_unsafe: bool,
        all: alloc::vec::Vec<String>,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: alloc::vec::Vec<RecursorRule>,
        k: bool,
    },
}

impl Declaration {
    #[must_use]
    pub const fn header(&self) -> &DeclarationHeader {
        match self {
            Self::Axiom { header, .. }
            | Self::Definition { header, .. }
            | Self::Theorem { header, .. }
            | Self::Opaque { header, .. }
            | Self::Quot { header, .. }
            | Self::Inductive { header, .. }
            | Self::Constructor { header, .. }
            | Self::Recursor { header, .. } => header,
        }
    }

    #[must_use]
    pub const fn name(&self) -> &str {
        self.header().name.as_str()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnvError {
    EmptyName,
    EmptyLevelParam { decl: String },
    DuplicateDeclaration { name: String },
    DuplicateLevelParam { decl: String, param: String },
    TooManyDeclarations,
    PolicyViolation(PolicyError),
}

impl From<PolicyError> for EnvError {
    fn from(value: PolicyError) -> Self {
        Self::PolicyViolation(value)
    }
}

impl fmt::Display for EnvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyName => f.write_str("declaration name must not be empty"),
            Self::EmptyLevelParam { decl } => {
                write!(f, "empty universe parameter in declaration {decl}")
            }
            Self::DuplicateDeclaration { name } => {
                write!(f, "duplicate declaration: {name}")
            }
            Self::DuplicateLevelParam { decl, param } => {
                write!(
                    f,
                    "duplicate universe parameter {param} in declaration {decl}"
                )
            }
            Self::TooManyDeclarations => f.write_str("too many declarations"),
            Self::PolicyViolation(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl core::error::Error for EnvError {}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct EnvCounts {
    pub axioms: usize,
    pub definitions: usize,
    pub theorems: usize,
    pub opaques: usize,
    pub quots: usize,
    pub inductives: usize,
    pub constructors: usize,
    pub recursors: usize,
}

const fn primitive_bit(name: &str) -> u16 {
    match name.as_bytes() {
        b"Nat" => 1 << 0,
        b"Bool" => 1 << 1,
        b"Eq" => 1 << 2,
        b"Iff" => 1 << 3,
        b"Nonempty" => 1 << 4,
        b"Nat.add" => 1 << 5,
        b"Nat.sub" => 1 << 6,
        b"Nat.mul" => 1 << 7,
        b"Nat.beq" => 1 << 8,
        b"Nat.ble" => 1 << 9,
        b"Nat.div" => 1 << 10,
        b"Nat.modCore" => 1 << 11,
        b"Nat.mod" => 1 << 12,
        _ => 0,
    }
}

#[derive(Clone, Debug)]
pub struct Environment {
    policy: AxiomPolicy,
    declarations: BTreeMap<String, u32>,
    ordered: Vec<Declaration>,
    axioms: BTreeSet<String>,
    counts: EnvCounts,
    limits: Limits,
    v320: bool,
    primitives: u16,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new(AxiomPolicy::standard())
    }
}

impl Environment {
    #[must_use]
    pub const fn new(policy: AxiomPolicy) -> Self {
        Self::with_limits(policy, Limits::DEFAULT)
    }

    #[must_use]
    pub const fn with_limits(policy: AxiomPolicy, limits: Limits) -> Self {
        Self {
            policy,
            limits,
            declarations: BTreeMap::new(),
            ordered: Vec::new(),
            axioms: BTreeSet::new(),
            v320: false,
            primitives: 0,
            counts: EnvCounts {
                axioms: 0,
                definitions: 0,
                theorems: 0,
                opaques: 0,
                quots: 0,
                inductives: 0,
                constructors: 0,
                recursors: 0,
            },
        }
    }

    #[must_use]
    pub const fn policy(&self) -> &AxiomPolicy {
        &self.policy
    }

    #[must_use]
    pub const fn limits(&self) -> Limits {
        self.limits
    }

    pub const fn set_v320(&mut self, v320: bool) {
        self.v320 = v320;
    }

    #[must_use]
    pub const fn is_v320(&self) -> bool {
        self.v320
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.declarations.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.declarations.is_empty()
    }

    #[must_use]
    pub const fn counts(&self) -> EnvCounts {
        self.counts
    }

    #[inline]
    pub(crate) const fn has_primitive(&self, name: &str) -> bool {
        let bit = primitive_bit(name);
        bit != 0 && (self.primitives & bit) != 0
    }

    #[inline]
    pub(crate) const fn has_nat_builtin(&self, code: u8) -> bool {
        let bit = match code {
            1 => 1 << 0,
            2 => 1 << 5,
            3 => 1 << 6,
            4 => 1 << 7,
            5 => 1 << 8,
            6 => 1 << 9,
            7 => 1 << 10,
            8 => 1 << 11,
            9 => 1 << 12,
            _ => 0,
        };
        bit != 0 && (self.primitives & bit) != 0
    }

    #[inline]
    pub(crate) fn add_primitive(&mut self, name: &'static str) {
        self.primitives |= primitive_bit(name);
    }

    #[must_use]
    pub fn contains(&self, name: &str) -> bool {
        self.declarations.contains_key(name)
    }

    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Declaration> {
        let &idx = self.declarations.get(name)?;
        self.get_by_index(idx)
    }

    #[must_use]
    pub(crate) fn get_by_index(&self, idx: u32) -> Option<&Declaration> {
        self.ordered.get(usize::try_from(idx).ok()?)
    }

    pub(crate) fn has_quot(&self, name: &str, expected: QuotKind) -> bool {
        matches!(self.get(name), Some(Declaration::Quot { kind, .. }) if *kind == expected)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Declaration)> {
        self.declarations.iter().filter_map(|(k, &idx)| {
            self.get_by_index(idx).map(|decl| (k.as_str(), decl))
        })
    }

    pub fn axioms(&self) -> impl Iterator<Item = &str> {
        self.axioms.iter().map(String::as_str)
    }

    pub fn insert(&mut self, decl: Declaration) -> Result<(), EnvError> {
        self.insert_get_index(decl).map(|_| ())
    }

    pub(crate) fn insert_get_index(&mut self, decl: Declaration) -> Result<u32, EnvError> {
        let header = decl.header();
        if header.name.is_empty() {
            return Err(EnvError::EmptyName);
        }
        if self.declarations.contains_key(&header.name) {
            return Err(EnvError::DuplicateDeclaration {
                name: header.name.clone(),
            });
        }
        let mut seen_params = BTreeSet::new();
        for param in &header.level_params {
            if param.is_empty() {
                return Err(EnvError::EmptyLevelParam {
                    decl: header.name.clone(),
                });
            }
            if !seen_params.insert(param.as_str()) {
                return Err(EnvError::DuplicateLevelParam {
                    decl: header.name.clone(),
                    param: param.clone(),
                });
            }
        }
        if matches!(decl, Declaration::Axiom { .. }) {
            self.policy.check_axiom(&header.name)?;
        }
        match &decl {
            Declaration::Axiom { .. } => {
                self.counts.axioms = self.counts.axioms.saturating_add(1);
                self.axioms.insert(header.name.clone());
            }
            Declaration::Definition { .. } => {
                self.counts.definitions = self.counts.definitions.saturating_add(1);
            }
            Declaration::Theorem { .. } => {
                self.counts.theorems = self.counts.theorems.saturating_add(1);
            }
            Declaration::Opaque { .. } => {
                self.counts.opaques = self.counts.opaques.saturating_add(1);
            }
            Declaration::Quot { .. } => {
                self.counts.quots = self.counts.quots.saturating_add(1);
            }
            Declaration::Inductive { .. } => {
                self.counts.inductives = self.counts.inductives.saturating_add(1);
            }
            Declaration::Constructor { .. } => {
                self.counts.constructors = self.counts.constructors.saturating_add(1);
            }
            Declaration::Recursor { .. } => {
                self.counts.recursors = self.counts.recursors.saturating_add(1);
            }
        }
        let idx = u32::try_from(self.ordered.len()).map_err(|_| EnvError::TooManyDeclarations)?;
        let key = header.name.clone();
        self.ordered.push(decl);
        self.declarations.insert(key, idx);
        Ok(idx)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Declaration, DeclarationHeader, EnvError, Environment, QuotKind, ReducibilityHint, Safety,
    };
    use crate::expr::ExprId;
    use crate::policy::{AxiomPolicy, PolicyError};
    use alloc::vec;

    fn mk_header(name: &str, params: &[&str]) -> DeclarationHeader {
        DeclarationHeader {
            name: name.into(),
            level_params: params.iter().map(|s| (*s).into()).collect(),
            ty: ExprId(0),
        }
    }

    #[test]
    fn rejects_duplicates_and_bad_universe_params() -> Result<(), EnvError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        env.insert(Declaration::Theorem {
            header: mk_header("t", &["u", "v"]),
            value: ExprId(0),
            all: vec!["t".into()],
        })?;
        assert_eq!(
            env.insert(Declaration::Theorem {
                header: mk_header("t", &[]),
                value: ExprId(0),
                all: vec!["t".into()],
            }),
            Err(EnvError::DuplicateDeclaration { name: "t".into() })
        );
        assert_eq!(
            env.insert(Declaration::Definition {
                header: mk_header("d", &["u", "u"]),
                value: ExprId(0),
                hints: ReducibilityHint::Abbrev,
                safety: Safety::Safe,
                all: vec!["d".into()],
            }),
            Err(EnvError::DuplicateLevelParam {
                decl: "d".into(),
                param: "u".into()
            })
        );
        assert_eq!(
            env.insert(Declaration::Quot {
                header: mk_header("", &[]),
                kind: QuotKind::Type,
            }),
            Err(EnvError::EmptyName)
        );
        Ok(())
    }

    #[test]
    fn enforces_axiom_policy_on_insert() -> Result<(), EnvError> {
        let mut standard = Environment::new(AxiomPolicy::standard());
        standard.insert(Declaration::Axiom {
            header: mk_header("propext", &[]),
            is_unsafe: false,
        })?;
        assert_eq!(
            standard.insert(Declaration::Axiom {
                header: mk_header("sorryAx", &["u"]),
                is_unsafe: false,
            }),
            Err(EnvError::PolicyViolation(PolicyError::DisallowedAxiom {
                name: "sorryAx".into()
            }))
        );
        assert_eq!(standard.counts().axioms, 1);

        let mut strict = Environment::new(AxiomPolicy::strict());
        assert!(
            strict
                .insert(Declaration::Axiom {
                    header: mk_header("propext", &[]),
                    is_unsafe: false,
                })
                .is_err()
        );
        assert_eq!(strict.len(), 0);
        Ok(())
    }
}
