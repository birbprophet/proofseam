use super::table::index;
use crate::level::NameId;

macro_rules! reasons {
    ($($name:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum Reason { $($name),* }

        impl Reason {
            const ALL: &[Self] = &[$(Self::$name),*];

            fn at(self) -> u32 {
                let found = Self::ALL.iter().position(|&reason| reason == self);
                found.and_then(|at| u32::try_from(at).ok()).unwrap_or(u32::MAX)
            }

            pub const fn text(self) -> &'static str {
                match self { $(Self::$name => $text),* }
            }
        }
    };
}

reasons! {
    EmptyFamily = "empty family",
    DuplicateDeclaration = "duplicate declaration",
    InconsistentMutualFamily = "inconsistent mutual family",
    InvalidIndexTelescope = "invalid index telescope",
    InconsistentResultUniverses = "inconsistent result universes",
    MissingConstructor = "missing constructor",
    ConstructorMetadataMismatch = "constructor metadata mismatch",
    ExtraConstructor = "extra constructor",
    TruncatedTelescope = "truncated telescope",
    NonPositiveOccurrenceInDomainOrIndex = "non-positive occurrence in domain or index",
    ExpectedInductiveApplication = "expected inductive application",
    NonPositiveOccurrenceUnderUnknownTypeFormer = "non-positive occurrence under unknown type former",
    MissingParameters = "missing parameters",
    NestedFamilyCountMismatch = "nested family count mismatch",
    IncorrectRecursiveFlag = "incorrect recursive flag",
    IncorrectRecursionFlags = "incorrect recursion flags",
    ConstructorMissingParameter = "constructor missing parameter",
    ConstructorParameterTypeMismatch = "constructor parameter type mismatch",
    WrongConstructorResultOrNonuniformParameters = "wrong constructor result or nonuniform parameters",
    RecursiveIndexCountMismatch = "recursive index count mismatch",
    NonuniformRecursiveApplication = "nonuniform recursive application",
    NestedFamilyParameterMismatch = "nested family parameter mismatch",
    NestedMemberNotInductive = "nested member not inductive",
    NestedMemberMissing = "nested member missing",
    UnexpectedNestedInductive = "unexpected nested inductive",
    NestedParameterCapturesALocalField = "nested parameter captures a local field",
    NestedUniverseMismatch = "nested universe mismatch",
    FieldUniverseExceedsInductiveUniverse = "field universe exceeds inductive universe",
    UniverseMaySpecializeToProp = "universe may specialize to Prop",
    MixedInductiveFlagFormats = "mixed inductive flag formats",
    IncorrectImpredicativityFlag = "incorrect impredicativity flag",
    IncorrectProjectionsFlag = "incorrect projections flag",
    IncorrectEtaFlag = "incorrect eta flag",
    IncorrectKLikeFlag = "incorrect K-like flag",
    IncorrectLargeEliminationFlag = "incorrect large-elimination flag",
    IncorrectNestedKLikeFlag = "incorrect nested K-like flag",
    IncorrectNestedLargeEliminationFlag = "incorrect nested large-elimination flag",
    IncorrectNestedProjectionsFlag = "incorrect nested projections flag",
    IncorrectNestedImpredicativityFlag = "incorrect nested impredicativity flag",
    NestedMemberFlagFormat = "nested member flag format",
    IncorrectFamilyFlagFormat = "incorrect family flag format",
    InvalidPrimitiveConstructors = "invalid primitive constructors",
    InvalidPrimitiveFamily = "invalid primitive family",
    MissingRecursors = "missing recursors",
    ForbiddenLargeEliminationOrWrongEliminationLevel = "forbidden large elimination or wrong elimination level",
    MissingOrExtraRecursor = "missing or extra recursor",
    IncorrectRecursorName = "incorrect recursor name",
    RecursorMetadataMismatch = "recursor metadata mismatch",
    RecursorSignatureMismatch = "recursor signature mismatch",
    RuleConstructorOrArityMismatch = "rule constructor or arity mismatch",
    RecursorRuleMismatch = "recursor rule mismatch",
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fail {
    Steps,
    Budget,
    Depth,
    Nodes,
    NatSize,
    Invalid,
    Loose,
    Unknown(NameId),
    Arity(NameId, u32),
    NotSort(u32),
    NotFunction(u32),
    Mismatch(u32),
    Projection(NameId, u32),
    Inductive(Reason),
    Duplicate(NameId),
    Repeated(NameId, u32),
    Undeclared(NameId),
    NotProp(NameId),
    Quot(NameId),
    Standard(NameId),
}

pub type Res<T> = core::result::Result<T, Code>;

const KIND_SHIFT: u32 = 27;
const DATA_MASK: u32 = (1 << KIND_SHIFT) - 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Code(u32);

impl Fail {
    #[must_use]
    pub const fn exhausted(self) -> bool {
        matches!(
            self,
            Self::Steps | Self::Budget | Self::Depth | Self::Nodes | Self::NatSize
        )
    }
}

impl Code {
    pub const STEPS: Self = Self(0);
    pub const BUDGET: Self = Self(1 << KIND_SHIFT);
    pub const DEPTH: Self = Self(2 << KIND_SHIFT);

    const fn of(kind: u32, data: u32) -> Self {
        let data = if data > DATA_MASK { DATA_MASK } else { data };
        Self(kind.wrapping_shl(KIND_SHIFT) | data)
    }

    #[must_use]
    pub fn fail(self, idx: u32) -> Fail {
        let data = self.0 & DATA_MASK;
        let name = NameId(data);
        match self.0.wrapping_shr(KIND_SHIFT) {
            0 => Fail::Steps,
            1 => Fail::Budget,
            2 => Fail::Depth,
            3 => Fail::Nodes,
            4 => Fail::NatSize,
            6 => Fail::Loose,
            7 => Fail::Unknown(name),
            8 => Fail::Arity(name, idx),
            9 => Fail::NotSort(data),
            10 => Fail::NotFunction(data),
            11 => Fail::Mismatch(data),
            12 => Fail::Projection(name, idx),
            13 => Reason::ALL
                .get(index(data))
                .map_or(Fail::Invalid, |&reason| Fail::Inductive(reason)),
            14 => Fail::Duplicate(name),
            15 => Fail::Undeclared(name),
            16 => Fail::NotProp(name),
            17 => Fail::Quot(name),
            18 => Fail::Standard(name),
            19 => Fail::Repeated(name, idx),
            _ => Fail::Invalid,
        }
    }
}

impl From<Fail> for Code {
    #[inline]
    fn from(fail: Fail) -> Self {
        match fail {
            Fail::Steps => Self::STEPS,
            Fail::Budget => Self::BUDGET,
            Fail::Depth => Self::DEPTH,
            Fail::Nodes => Self::of(3, 0),
            Fail::NatSize => Self::of(4, 0),
            Fail::Invalid => Self::of(5, 0),
            Fail::Loose => Self::of(6, 0),
            Fail::Unknown(name) => Self::of(7, name.0),
            Fail::Arity(name, _) => Self::of(8, name.0),
            Fail::NotSort(at) => Self::of(9, at),
            Fail::NotFunction(at) => Self::of(10, at),
            Fail::Mismatch(at) => Self::of(11, at),
            Fail::Projection(name, _) => Self::of(12, name.0),
            Fail::Inductive(reason) => Self::of(13, reason.at()),
            Fail::Duplicate(name) => Self::of(14, name.0),
            Fail::Undeclared(name) => Self::of(15, name.0),
            Fail::NotProp(name) => Self::of(16, name.0),
            Fail::Quot(name) => Self::of(17, name.0),
            Fail::Standard(name) => Self::of(18, name.0),
            Fail::Repeated(name, _) => Self::of(19, name.0),
        }
    }
}
