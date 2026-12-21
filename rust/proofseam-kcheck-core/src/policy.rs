use alloc::collections::BTreeSet;
use alloc::string::{String, ToString};
use core::fmt;

pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PolicyError {
    DisallowedAxiom { name: String },
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DisallowedAxiom { name } => write!(f, "disallowed axiom: {name}"),
        }
    }
}

impl core::error::Error for PolicyError {}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum AxiomPolicy {
    #[default]
    Standard,
    Strict,
    Custom(BTreeSet<String>),
}

impl AxiomPolicy {
    #[must_use]
    pub const fn standard() -> Self {
        Self::Standard
    }

    #[must_use]
    pub const fn strict() -> Self {
        Self::Strict
    }

    #[must_use]
    pub fn custom<I, S>(allowed: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        Self::Custom(allowed.into_iter().map(Into::into).collect())
    }

    #[must_use]
    pub fn with_allowed(&self, name: &str) -> Self {
        let mut set = match self {
            Self::Standard => STANDARD_AXIOMS
                .into_iter()
                .map(ToString::to_string)
                .collect(),
            Self::Strict => BTreeSet::new(),
            Self::Custom(existing) => existing.clone(),
        };
        set.insert(name.to_string());
        Self::Custom(set)
    }

    #[must_use]
    pub fn is_allowed(&self, name: &str) -> bool {
        match self {
            Self::Standard => STANDARD_AXIOMS.contains(&name),
            Self::Strict => false,
            Self::Custom(set) => set.contains(name),
        }
    }

    pub fn check_axiom(&self, name: &str) -> Result<(), PolicyError> {
        if self.is_allowed(name) {
            Ok(())
        } else {
            Err(PolicyError::DisallowedAxiom {
                name: name.to_string(),
            })
        }
    }

    #[must_use]
    pub fn allows_subset_of(&self, broader: &Self) -> bool {
        match self {
            Self::Strict => true,
            Self::Standard => STANDARD_AXIOMS.iter().all(|name| broader.is_allowed(name)),
            Self::Custom(set) => set.iter().all(|name| broader.is_allowed(name)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AxiomPolicy, PolicyError, STANDARD_AXIOMS};

    #[test]
    fn standard_policy_allows_only_lean_standard_axioms() {
        let policy = AxiomPolicy::standard();
        for name in STANDARD_AXIOMS {
            assert!(policy.is_allowed(name));
            assert_eq!(policy.check_axiom(name), Ok(()));
        }
        assert!(!policy.is_allowed("sorryAx"));
        assert_eq!(
            policy.check_axiom("sorryAx"),
            Err(PolicyError::DisallowedAxiom {
                name: "sorryAx".into()
            })
        );
        assert_eq!(
            policy.check_axiom("My.customAxiom"),
            Err(PolicyError::DisallowedAxiom {
                name: "My.customAxiom".into()
            })
        );
    }

    #[test]
    fn strict_policy_rejects_all_axioms() {
        let policy = AxiomPolicy::strict();
        for name in STANDARD_AXIOMS {
            assert!(!policy.is_allowed(name));
            assert!(policy.check_axiom(name).is_err());
        }
        assert!(!policy.is_allowed("sorryAx"));
        assert!(policy.allows_subset_of(&AxiomPolicy::standard()));
    }

    #[test]
    fn custom_policy_is_exact_and_monotonic() {
        let strict = AxiomPolicy::strict();
        let only_propext = strict.with_allowed("propext");
        assert!(only_propext.is_allowed("propext"));
        assert!(!only_propext.is_allowed("Quot.sound"));
        assert!(only_propext.allows_subset_of(&AxiomPolicy::standard()));
        assert!(!AxiomPolicy::standard().allows_subset_of(&only_propext));

        let extended = AxiomPolicy::standard().with_allowed("My.ax");
        assert!(extended.is_allowed("propext"));
        assert!(extended.is_allowed("My.ax"));
        assert!(!extended.is_allowed("sorryAx"));
        assert!(AxiomPolicy::standard().allows_subset_of(&extended));
    }
}
