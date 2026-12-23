use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::env::QuotKind;
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

use super::table::{Memo, index, pair};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Val};

pub(super) const EPOCH: usize = 1 << 21;
const MEMO_LIMIT: usize = 1 << 20;

macro_rules! reasons {
    ($($name:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(super) enum Reason { $($name),* }

        impl Reason {
            const ALL: &[Self] = &[$(Self::$name),*];

            fn at(self) -> u32 {
                let found = Self::ALL.iter().position(|&reason| reason == self);
                found.and_then(|at| u32::try_from(at).ok()).unwrap_or(u32::MAX)
            }

            pub(super) const fn text(self) -> &'static str {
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
    IncorrectReflexiveFlag = "incorrect reflexive flag",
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
    InconsistentMutualFlags = "inconsistent mutual flags",
    IncorrectNestedKLikeFlag = "incorrect nested K-like flag",
    IncorrectNestedLargeEliminationFlag = "incorrect nested large-elimination flag",
    IncorrectNestedProjectionsFlag = "incorrect nested projections flag",
    IncorrectNestedImpredicativityFlag = "incorrect nested impredicativity flag",
    InvalidPrimitiveConstructors = "invalid primitive constructors",
    InvalidPrimitiveFamily = "invalid primitive family",
    MissingRecursors = "missing recursors",
    ForbiddenLargeEliminationOrWrongEliminationLevel = "forbidden large elimination or wrong elimination level",
    MissingOrExtraRecursor = "missing or extra recursor",
    IncorrectRecursorName = "incorrect recursor name",
    RecursorMetadataMismatch = "recursor metadata mismatch",
    RecursorSignatureMismatch = "recursor signature mismatch",
    RecursorRuleCountMismatch = "recursor rule count mismatch",
    RuleConstructorOrArityMismatch = "rule constructor or arity mismatch",
    RecursorRuleMismatch = "recursor rule mismatch",
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Fail {
    Steps,
    Budget,
    Depth,
    Nodes,
    NatSize,
    Invalid,
    Loose,
    Unknown(NameId),
    Arity(NameId),
    NotSort(Val),
    NotFunction(Val),
    Mismatch(Val),
    Projection(NameId, u32),
    Inductive(Reason),
    Duplicate(NameId),
    Undeclared(NameId),
    NotProp(NameId),
    Quot(NameId),
    Standard(NameId),
}

pub(super) type Res<T> = core::result::Result<T, Code>;

const KIND_SHIFT: u32 = 27;
const DATA_MASK: u32 = (1 << KIND_SHIFT) - 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Code(u32);

impl Code {
    pub(super) const STEPS: Self = Self(0);
    pub(super) const BUDGET: Self = Self(1 << KIND_SHIFT);
    pub(super) const DEPTH: Self = Self(2 << KIND_SHIFT);

    const fn of(kind: u32, data: u32) -> Self {
        let data = if data > DATA_MASK { DATA_MASK } else { data };
        Self(kind.wrapping_shl(KIND_SHIFT) | data)
    }

    pub(super) fn fail(self, idx: u32) -> Fail {
        let data = self.0 & DATA_MASK;
        let (name, value) = (NameId(data), Val(data));
        match self.0.wrapping_shr(KIND_SHIFT) {
            0 => Fail::Steps,
            1 => Fail::Budget,
            2 => Fail::Depth,
            3 => Fail::Nodes,
            4 => Fail::NatSize,
            6 => Fail::Loose,
            7 => Fail::Unknown(name),
            8 => Fail::Arity(name),
            9 => Fail::NotSort(value),
            10 => Fail::NotFunction(value),
            11 => Fail::Mismatch(value),
            12 => Fail::Projection(name, idx),
            13 => Reason::ALL
                .get(index(data))
                .map_or(Fail::Invalid, |&reason| Fail::Inductive(reason)),
            14 => Fail::Duplicate(name),
            15 => Fail::Undeclared(name),
            16 => Fail::NotProp(name),
            17 => Fail::Quot(name),
            18 => Fail::Standard(name),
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
            Fail::Arity(name) => Self::of(8, name.0),
            Fail::NotSort(at) => Self::of(9, at.0),
            Fail::NotFunction(at) => Self::of(10, at.0),
            Fail::Mismatch(at) => Self::of(11, at.0),
            Fail::Projection(name, _) => Self::of(12, name.0),
            Fail::Inductive(reason) => Self::of(13, reason.at()),
            Fail::Duplicate(name) => Self::of(14, name.0),
            Fail::Undeclared(name) => Self::of(15, name.0),
            Fail::NotProp(name) => Self::of(16, name.0),
            Fail::Quot(name) => Self::of(17, name.0),
            Fail::Standard(name) => Self::of(18, name.0),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Proof {
    Never,
    Always,
    Maybe,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Kind {
    Pending,
    Axiom,
    Definition {
        value: TermId,
        rank: u64,
        native: Option<Native>,
        method: usize,
    },
    Theorem {
        value: TermId,
    },
    Opaque,
    Quot(QuotKind),
    Inductive(u32),
    Constructor(Ctor),
    Recursor(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Native {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Beq,
    Ble,
    Pow,
    ShiftLeft,
    ShiftRight,
    Gcd,
    Land,
    Lor,
    Xor,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Ctor {
    pub(super) induct: NameId,
    pub(super) cidx: u32,
    pub(super) params: usize,
    pub(super) fields: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Traits(pub(super) u8);

impl Traits {
    pub(super) const ETA: Self = Self(1);
    pub(super) const K: Self = Self(2);
    pub(super) const LARGE: Self = Self(4);
    pub(super) const IMPREDICATIVE: Self = Self(8);
    pub(super) const PROJECTIONS: Self = Self(16);
    pub(super) const GUARDED: Self = Self(32);

    pub(super) const fn has(self, one: Self) -> bool {
        self.0 & one.0 != 0
    }

    pub(super) const fn with(self, one: Self, on: bool) -> Self {
        if on { Self(self.0 | one.0) } else { self }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Inductive {
    pub(super) params: usize,
    pub(super) indices: usize,
    pub(super) ctors: Vec<NameId>,
    pub(super) all: Vec<NameId>,
    pub(super) traits: Traits,
    pub(super) proof: Proof,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Rule {
    pub(super) ctor: NameId,
    pub(super) fields: usize,
    pub(super) minor: usize,
    pub(super) calls: (usize, usize),
}

#[derive(Clone, Debug)]
pub(super) struct Recursor {
    pub(super) prefix: usize,
    pub(super) major: usize,
    pub(super) params: usize,
    pub(super) rules: Vec<Rule>,
    pub(super) k: bool,
    pub(super) induct: NameId,
    pub(super) eta: bool,
    pub(super) proof: Proof,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Constant {
    pub(super) params: u32,
    pub(super) arity: usize,
    pub(super) ty: TermId,
    pub(super) kind: Kind,
    pub(super) proof: Proof,
    pub(super) skip: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    Cheap,
    Core,
    Full,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Switches(pub u32);

impl Switches {
    pub const ALL: Self = Self(u32::MAX);
    pub const NONE: Self = Self(0);

    const fn has(self, bit: u32) -> bool {
        self.0.wrapping_shr(bit) & 1 != 0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Side {
    Type,
    Value,
    Cheap,
    Core,
    Full,
    Unfold,
    Method,
    Unit,
    Quote,
}

impl Side {
    const ALL: [Self; 9] = [
        Self::Type,
        Self::Value,
        Self::Cheap,
        Self::Core,
        Self::Full,
        Self::Unfold,
        Self::Method,
        Self::Unit,
        Self::Quote,
    ];

    const fn at(self) -> usize {
        match self {
            Self::Type => 0,
            Self::Quote => 1,
            Self::Value => 2,
            Self::Cheap => 3,
            Self::Core => 4,
            Self::Full => 5,
            Self::Unfold => 6,
            Self::Method => 7,
            Self::Unit => 8,
        }
    }

    const fn bit(self) -> u32 {
        match self {
            Self::Type => 0,
            Self::Cheap | Self::Core => 1,
            Self::Full => 2,
            Self::Unfold | Self::Method => 3,
            Self::Unit => 6,
            Self::Value | Self::Quote => 7,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct Fixed {
    base: Vec<u32>,
    scratch: Vec<u32>,
    touched: Vec<u32>,
}

impl Fixed {
    #[inline]
    pub(super) fn get(&self, term: TermId) -> Val {
        let known = term
            .scratch_index()
            .map_or_else(|| self.base.get(index(term.0)), |at| self.scratch.get(at));
        Val(known.copied().unwrap_or(0))
    }

    pub(super) fn set(&mut self, term: TermId, value: Val) {
        let (list, at) = match term.scratch_index() {
            None => {
                self.touched.push(term.0);
                (&mut self.base, index(term.0))
            }
            Some(at) => (&mut self.scratch, at),
        };
        if list.len() <= at {
            list.resize(at.saturating_add(1), 0);
        }
        if let Some(slot) = list.get_mut(at) {
            *slot = value.0;
        }
    }

    fn clear(&mut self) {
        for &term in &self.touched {
            if let Some(slot) = self.base.get_mut(index(term)) {
                *slot = 0;
            }
        }
        self.touched.clear();
        self.scratch.clear();
    }
}

#[derive(Clone, Debug)]
pub(super) struct Caches {
    switches: Switches,
    sides: [Vec<u32>; 9],
    pub(super) conv: Memo,
    pub(super) fits: Memo,
    pub(super) levels: Memo,
    pub(super) lists: Memo,
    pub(super) rooted: Memo,
    pub(super) checked: Memo,
    spare: (Memo, Memo),
    pending: Option<Vec<(Side, Val)>>,
    noted: Vec<u64>,
}

impl Caches {
    const fn new(on: Switches) -> Self {
        Self {
            switches: on,
            sides: [const { Vec::new() }; 9],
            conv: Memo::new(MEMO_LIMIT, on.has(4)),
            fits: Memo::new(MEMO_LIMIT, on.has(0)),
            levels: Memo::new(MEMO_LIMIT, on.has(5)),
            lists: Memo::new(MEMO_LIMIT, on.has(5)),
            rooted: Memo::new(MEMO_LIMIT, on.has(7)),
            checked: Memo::new(MEMO_LIMIT, on.has(0)),
            spare: (
                Memo::new(MEMO_LIMIT, on.has(4)),
                Memo::new(MEMO_LIMIT, on.has(0)),
            ),
            pending: None,
            noted: Vec::new(),
        }
    }

    pub(super) const fn enabled(&self, bit: u32) -> bool {
        self.switches.has(bit)
    }

    #[inline]
    pub(super) fn get(&self, side: Side, at: Val) -> Val {
        let known = self
            .sides
            .get(side.at())
            .and_then(|list| list.get(index(at.0)));
        Val(known.copied().unwrap_or(0))
    }

    #[inline]
    pub(super) fn set(&mut self, side: Side, at: Val, value: Val) {
        if !self.enabled(side.bit()) {
            return;
        }
        if let Some(pending) = &mut self.pending {
            pending.push((side, at));
        }
        self.write(side, at, value);
    }

    fn write(&mut self, side: Side, at: Val, value: Val) {
        let at = index(at.0);
        let Some(list) = self.sides.get_mut(side.at()) else {
            return;
        };
        if list.len() <= at {
            list.resize(at.saturating_add(1).saturating_add(at.wrapping_shr(1)), 0);
        }
        if let Some(slot) = list.get_mut(at) {
            *slot = value.0;
        }
    }

    fn clear(&mut self) {
        for side in Side::ALL {
            if let Some(list) = self.sides.get_mut(side.at()) {
                list.clear();
            }
        }
        self.conv.clear();
        self.fits.clear();
        self.levels.clear();
        self.lists.clear();
        self.rooted.clear();
        self.checked.clear();
    }

    pub(super) fn set_checked(&mut self, key: u64, ty: Val, value: Val) {
        if self.pending.is_some() {
            self.noted.push(key);
        }
        self.checked.set(key, pair(ty.0, value.0));
    }

    const fn swap_spare(&mut self) {
        core::mem::swap(&mut self.conv, &mut self.spare.0);
        core::mem::swap(&mut self.fits, &mut self.spare.1);
    }

    pub(super) fn begin_pending(&mut self) {
        self.pending = Some(Vec::new());
        self.swap_spare();
    }

    pub(super) fn end_pending(&mut self) {
        for (side, at) in self.pending.take().unwrap_or_default() {
            self.write(side, at, Val::NONE);
        }
        for key in core::mem::take(&mut self.noted) {
            self.checked.set(key, 0);
        }
        self.conv.empty();
        self.fits.empty();
        self.swap_spare();
    }
}

macro_rules! known {
    ($($name:ident = $at:literal $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(super) enum Word { $($name),* }

        const WORDS: &[&str] = &[$($text),*];

        impl Word {
            const fn at(self) -> u32 {
                match self { $(Self::$name => $at),* }
            }
        }
    };
}

known! {
    Nat = 0 "Nat",
    Zero = 1 "Nat.zero",
    Succ = 2 "Nat.succ",
    Bool = 3 "Bool",
    True = 4 "Bool.true",
    False = 5 "Bool.false",
    Str = 6 "String",
    OfList = 7 "String.ofList",
    Char = 8 "Char",
    OfNat = 9 "Char.ofNat",
    Nil = 10 "List.nil",
    Cons = 11 "List.cons",
    Eq = 12 "Eq",
    Iff = 13 "Iff",
    Nonempty = 14 "Nonempty",
    Quot = 15 "Quot",
    QuotMk = 16 "Quot.mk",
    QuotLift = 17 "Quot.lift",
    QuotInd = 18 "Quot.ind",
    BoolRec = 19 "Bool.rec",
    Pred = 20 "Nat.pred",
    Add = 21 "Nat.add",
    Sub = 22 "Nat.sub",
    Mul = 23 "Nat.mul",
    Div = 24 "Nat.div",
    Mod = 25 "Nat.mod",
    Beq = 26 "Nat.beq",
    Ble = 27 "Nat.ble",
    ModCore = 28 "Nat.modCore",
    DivGo = 29 "Nat.div.go",
    ModGo = 30 "Nat.modCore.go",
    LtSucc = 31 "Nat.lt_succ_self",
    Fuel = 32 "Nat.div_rec_fuel_lemma",
    EqRefl = 33 "Eq.refl",
    Propext = 34 "propext",
    Choice = 35 "Classical.choice",
    Sound = 36 "Quot.sound",
    Pow = 37 "Nat.pow",
    ShiftLeft = 38 "Nat.shiftLeft",
    ShiftRight = 39 "Nat.shiftRight",
    OutParam = 40 "outParam",
    SemiOutParam = 41 "semiOutParam",
    OptParam = 42 "optParam",
    AutoParam = 43 "autoParam",
    NatRec = 44 "Nat.rec",
    Gcd = 45 "Nat.gcd",
    Land = 46 "Nat.land",
    Lor = 47 "Nat.lor",
    Xor = 48 "Nat.xor",
    Bytes = 49 "ByteArray",
    BytesMk = 50 "ByteArray.mk",
    ArrayMk = 51 "Array.mk",
    Byte = 52 "UInt8",
    ByteOf = 53 "UInt8.ofNat",
}

pub struct Core {
    pub(super) heap: Heap,
    pub(super) levels: LevelArena,
    pub(super) caches: Caches,
    pub(super) fixed: Fixed,
    pub(super) constants: Vec<Constant>,
    pub(super) by_name: Vec<u32>,
    pub(super) inductives: Vec<Inductive>,
    pub(super) recursors: Vec<Recursor>,
    pub(super) calls: Vec<TermId>,
    pub(super) param_lists: BTreeMap<Vec<NameId>, u32>,
    pub(super) param_names: Vec<Vec<NameId>>,
    pub(super) known: Vec<NameId>,
    pub(super) certified: u64,
    pub(super) args: Vec<Val>,
    pub(super) spine: Vec<TermId>,
    pub(super) fault: u32,
    pub(super) var_types: BTreeMap<u32, TermId>,
    pub(super) policy: AxiomPolicy,
    pub(super) limits: Limits,
    pub(super) v320: bool,
    pub(super) steps: u64,
    pub(super) ceiling: u64,
    pub(super) depth: u32,
    pub(super) fresh_level: u32,
    pub(super) declared: usize,
    pub(super) persist: bool,
}

impl Core {
    pub(super) fn new(
        names: &mut NameTable,
        policy: AxiomPolicy,
        limits: Limits,
        on: Switches,
    ) -> Res<Self> {
        let heap = Heap::new(limits.max_nodes, on.has(5), on.has(8));
        let levels = LevelArena::with_limits(limits);
        let mut known = Vec::new();
        for text in WORDS {
            known.push(names.intern(text).ok_or(Fail::Nodes)?);
        }
        Ok(Self {
            heap,
            levels,
            caches: Caches::new(on),
            fixed: Fixed::default(),
            constants: Vec::new(),
            by_name: Vec::new(),
            inductives: Vec::new(),
            recursors: Vec::new(),
            calls: Vec::new(),
            args: Vec::new(),
            spine: Vec::new(),
            fault: 0,
            var_types: BTreeMap::new(),
            param_lists: BTreeMap::new(),
            param_names: Vec::new(),
            known,
            certified: 0,
            policy,
            limits,
            v320: false,
            steps: 0,
            ceiling: limits.max_steps,
            depth: 0,
            fresh_level: 0,
            declared: usize::MAX,
            persist: on.has(9),
        })
    }

    pub(super) fn word(&self, word: Word) -> NameId {
        self.known
            .get(index(word.at()))
            .copied()
            .unwrap_or(NameId(u32::MAX))
    }

    pub(super) fn is(&self, name: NameId, word: Word) -> bool {
        self.word(word) == name
    }

    pub(super) const fn certified(&self, word: Word) -> bool {
        self.certified.wrapping_shr(word.at()) & 1 != 0
    }

    pub(super) const fn certify(&mut self, word: Word) {
        self.certified |= 1_u64.wrapping_shl(word.at());
    }

    #[inline]
    pub(super) fn constant(&self, name: NameId) -> Option<&Constant> {
        let &at = self.by_name.get(index(name.0))?;
        self.constants.get(index(at.checked_sub(1)?))
    }

    pub(super) fn require_declared(&self, word: Word) -> Res<NameId> {
        let name = self.word(word);
        let known = self
            .by_name
            .get(index(name.0))
            .and_then(|at| at.checked_sub(1))
            .is_some_and(|at| index(at) < self.declared);
        if known {
            Ok(name)
        } else {
            Err(Fail::Unknown(name).into())
        }
    }

    pub(super) fn inductive(&self, name: NameId) -> Option<&Inductive> {
        match self.constant(name)?.kind {
            Kind::Inductive(at) => self.inductives.get(index(at)),
            _ => None,
        }
    }

    pub(super) fn params_id(&mut self, names: &[NameId]) -> Res<u32> {
        if let Some(&id) = self.param_lists.get(names) {
            return Ok(id);
        }
        let id = u32::try_from(self.param_names.len()).map_err(|_| Fail::Nodes)?;
        self.param_names.push(names.to_vec());
        self.param_lists.insert(names.to_vec(), id);
        Ok(id)
    }

    pub(super) fn declare(&mut self, name: NameId, constant: Constant) -> Res<()> {
        let value = match constant.kind {
            Kind::Definition { value, .. } | Kind::Theorem { value } => value,
            _ => constant.ty,
        };
        if !self.heap.terms.owns(constant.ty) || !self.heap.terms.owns(value) {
            return Err(Fail::Invalid.into());
        }
        let at = index(name.0);
        if self.by_name.len() <= at {
            self.by_name.resize(at.saturating_add(1), 0);
        }
        self.constants.push(constant);
        let id = u32::try_from(self.constants.len()).map_err(|_| Fail::Nodes)?;
        *self.by_name.get_mut(at).ok_or(Fail::Invalid)? = id;
        Ok(())
    }

    #[inline]
    pub(super) const fn tick(&mut self) -> Res<()> {
        self.spend(1)
    }

    #[inline]
    pub(super) const fn spend(&mut self, cost: u64) -> Res<()> {
        self.steps = self.steps.saturating_add(cost);
        if self.steps <= self.ceiling {
            return Ok(());
        }
        Err(if self.steps > self.limits.max_steps {
            Code::STEPS
        } else {
            Code::BUDGET
        })
    }

    pub(super) fn attempt<T>(
        &mut self,
        budget: u64,
        f: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<Option<T>> {
        let (outer, depth) = (self.ceiling, self.depth);
        let (args, spine, vars) = (self.args.len(), self.spine.len(), self.heap.vars_len());
        self.ceiling = outer.min(self.steps.saturating_add(budget));
        let result = f(self);
        self.ceiling = outer;
        match result {
            Err(Code::BUDGET | Code::DEPTH) if self.steps <= outer => {
                self.depth = depth;
                self.args.truncate(args);
                self.spine.truncate(spine);
                self.heap.vars.truncate(vars);
                Ok(None)
            }
            other => other.map(Some),
        }
    }

    #[inline]
    pub(super) const fn enter(&mut self) -> Res<()> {
        if self.depth >= self.limits.max_depth {
            return Err(Code::DEPTH);
        }
        self.depth = self.depth.wrapping_add(1);
        Ok(())
    }

    #[inline]
    pub(super) const fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.heap.terms.node(id)
    }

    pub(super) fn make(&mut self, node: Node) -> Res<TermId> {
        self.heap.terms.make(&self.levels, node)
    }

    pub(super) fn reset(&mut self) {
        self.caches.clear();
        self.fixed.clear();
        self.heap.clear();
        self.args.clear();
        self.spine.clear();
        self.var_types.clear();
        self.depth = 0;
    }

    pub(super) fn sort(&mut self, level: LevelId) -> Res<Val> {
        self.heap.make(Cell::Sort(level))
    }

    pub(super) fn named(&mut self, word: Word) -> Res<Val> {
        let name = self.word(word);
        self.heap.make(Cell::Const { name, levels: 0 })
    }

    pub(super) fn levels_equal(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let equal = self.levels.is_equiv(a, b);
        if self.levels.exhausted() {
            return Err(Code::STEPS);
        }
        Ok(equal)
    }

    pub(super) fn level_zero(&mut self, level: LevelId) -> Res<bool> {
        self.levels_equal(level, self.levels.zero())
    }

    pub(super) fn level_leq(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        let below = self.levels.leq(a, b);
        if self.levels.exhausted() {
            return Err(Code::STEPS);
        }
        Ok(below)
    }

    pub(super) fn lists_equal(&mut self, a: u32, b: u32) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let len = self.heap.terms.levels(a).len();
        if len != self.heap.terms.levels(b).len() {
            return Ok(false);
        }
        for at in 0..len {
            let left = *self.heap.terms.levels(a).get(at).ok_or(Fail::Invalid)?;
            let right = *self.heap.terms.levels(b).get(at).ok_or(Fail::Invalid)?;
            if !self.levels_equal(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
