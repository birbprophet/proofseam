mod conv;
mod decl;
mod fuel;
mod heap;
mod import;
mod inductive;
mod infer;
mod machine;
mod natural;
mod primitive;
mod quote;
mod source;
mod table;
mod term;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::env::QuotKind;
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

use heap::{Clos, Heap};
use table::{Memo, PairMemo, index, pair, split};
use term::{Node, TermId};

pub use import::Checker;
pub use term::Terms;

const EPOCH: usize = 1 << 21;
const MEMO_LIMIT: usize = 1 << 20;

macro_rules! reasons {
    ($($name:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(super) enum Reason { $($name),* }

        impl Reason {
            const fn text(self) -> &'static str {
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
    NotSort(TermId),
    NotFunction(TermId),
    Mismatch(TermId),
    Projection(NameId, u32),
    Inductive(Reason),
    Duplicate(NameId),
    Undeclared(NameId),
    NotProp(NameId),
    Quot(NameId),
    Standard(NameId),
}

const _: () = assert!(core::mem::size_of::<Res<Clos>>() <= 16);

type Res<T> = core::result::Result<T, Fail>;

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
    induct: NameId,
    cidx: u32,
    params: usize,
    fields: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Traits(u8);

impl Traits {
    const ETA: Self = Self(1);
    const K: Self = Self(2);
    const LARGE: Self = Self(4);
    const IMPREDICATIVE: Self = Self(8);
    const PROJECTIONS: Self = Self(16);
    const GUARDED: Self = Self(32);

    const fn has(self, one: Self) -> bool {
        self.0 & one.0 != 0
    }

    const fn with(self, one: Self, on: bool) -> Self {
        if on { Self(self.0 | one.0) } else { self }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Inductive {
    params: usize,
    indices: usize,
    ctors: Vec<NameId>,
    all: Vec<NameId>,
    traits: Traits,
    proof: Proof,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Rule {
    ctor: NameId,
    fields: usize,
    minor: usize,
    calls: (usize, usize),
}

#[derive(Clone, Debug)]
pub(super) struct Recursor {
    prefix: usize,
    major: usize,
    params: usize,
    rules: Vec<Rule>,
    k: bool,
    induct: NameId,
    eta: bool,
    proof: Proof,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Constant {
    params: u32,
    arity: usize,
    ty: TermId,
    kind: Kind,
    proof: Proof,
    skip: u64,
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

#[derive(Clone, Debug)]
struct Caches {
    switches: Switches,
    infer: Memo,
    cheap: Memo,
    core: Memo,
    full: Memo,
    unfold: Memo,
    methods: Memo,
    conv: PairMemo,
    roots: Memo,
    levels: Memo,
    unit: Memo,
    ground: Memo,
    quote: PairMemo,
}

impl Caches {
    const fn new(on: Switches) -> Self {
        Self {
            switches: on,
            infer: Memo::new(MEMO_LIMIT, on.has(0)),
            cheap: Memo::new(MEMO_LIMIT, on.has(1)),
            core: Memo::new(MEMO_LIMIT, on.has(1)),
            full: Memo::new(MEMO_LIMIT, on.has(2)),
            unfold: Memo::new(MEMO_LIMIT, on.has(3)),
            methods: Memo::new(MEMO_LIMIT, on.has(3)),
            conv: PairMemo::new(MEMO_LIMIT, on.has(4)),
            roots: Memo::new(MEMO_LIMIT, on.has(5)),
            levels: Memo::new(MEMO_LIMIT, on.has(5)),
            unit: Memo::new(MEMO_LIMIT, on.has(6)),
            ground: Memo::new(MEMO_LIMIT, on.has(6)),
            quote: PairMemo::new(MEMO_LIMIT, on.has(7)),
        }
    }

    fn clear(&mut self) {
        *self = Self::new(self.switches);
    }
}

macro_rules! known {
    ($($name:ident = $at:literal $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        enum Word { $($name),* }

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
    heap: Heap,
    levels: LevelArena,
    caches: Caches,
    spare: Caches,
    constants: Vec<Constant>,
    by_name: Vec<u32>,
    inductives: Vec<Inductive>,
    recursors: Vec<Recursor>,
    calls: Vec<TermId>,
    frame: Vec<Clos>,
    param_lists: BTreeMap<Vec<NameId>, u32>,
    param_names: Vec<Vec<NameId>>,
    known: Vec<NameId>,
    certified: u64,
    stack: Vec<Clos>,
    policy: AxiomPolicy,
    limits: Limits,
    v320: bool,
    steps: u64,
    ceiling: u64,
    depth: u32,
    placeholder: TermId,
    fresh_level: u32,
    declared: usize,
    persist: bool,
}

impl Core {
    fn new(names: &mut NameTable, policy: AxiomPolicy, limits: Limits, on: Switches) -> Res<Self> {
        let mut heap = Heap::new(limits.max_nodes, on.has(5), on.has(8));
        let levels = LevelArena::with_limits(limits);
        let placeholder = heap.terms.base(&levels, Node::Sort(levels.zero()))?;
        let mut known = Vec::new();
        for text in WORDS {
            known.push(names.intern(text).ok_or(Fail::Nodes)?);
        }
        Ok(Self {
            heap,
            levels,
            caches: Caches::new(on),
            spare: Caches::new(on),
            constants: Vec::new(),
            by_name: Vec::new(),
            inductives: Vec::new(),
            recursors: Vec::new(),
            calls: Vec::new(),
            frame: Vec::new(),
            param_lists: BTreeMap::new(),
            param_names: Vec::new(),
            known,
            certified: 0,
            stack: Vec::new(),
            policy,
            limits,
            v320: false,
            steps: 0,
            ceiling: limits.max_steps,
            depth: 0,
            placeholder,
            fresh_level: 0,
            declared: usize::MAX,
            persist: on.has(9),
        })
    }

    fn word(&self, word: Word) -> NameId {
        self.known
            .get(index(word.at()))
            .copied()
            .unwrap_or(NameId(u32::MAX))
    }

    fn is(&self, name: NameId, word: Word) -> bool {
        self.word(word) == name
    }

    const fn certified(&self, word: Word) -> bool {
        self.certified.wrapping_shr(word.at()) & 1 != 0
    }

    const fn certify(&mut self, word: Word) {
        self.certified |= 1_u64.wrapping_shl(word.at());
    }

    #[inline]
    fn constant(&self, name: NameId) -> Option<&Constant> {
        let &at = self.by_name.get(index(name.0))?;
        self.constants.get(index(at.checked_sub(1)?))
    }

    fn require_declared(&self, word: Word) -> Res<NameId> {
        let name = self.word(word);
        let known = self
            .by_name
            .get(index(name.0))
            .and_then(|at| at.checked_sub(1))
            .is_some_and(|at| index(at) < self.declared);
        if known {
            Ok(name)
        } else {
            Err(Fail::Unknown(name))
        }
    }

    fn inductive(&self, name: NameId) -> Option<&Inductive> {
        match self.constant(name)?.kind {
            Kind::Inductive(at) => self.inductives.get(index(at)),
            _ => None,
        }
    }

    fn params_id(&mut self, names: &[NameId]) -> Res<u32> {
        if let Some(&id) = self.param_lists.get(names) {
            return Ok(id);
        }
        let id = u32::try_from(self.param_names.len()).map_err(|_| Fail::Nodes)?;
        self.param_names.push(names.to_vec());
        self.param_lists.insert(names.to_vec(), id);
        Ok(id)
    }

    fn declare(&mut self, name: NameId, constant: Constant) -> Res<()> {
        let value = match constant.kind {
            Kind::Definition { value, .. } | Kind::Theorem { value } => value,
            _ => constant.ty,
        };
        if !self.heap.terms.owns(constant.ty) || !self.heap.terms.owns(value) {
            return Err(Fail::Invalid);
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
    const fn tick(&mut self) -> Res<()> {
        self.spend(1)
    }

    #[inline]
    const fn spend(&mut self, cost: u64) -> Res<()> {
        self.steps = self.steps.saturating_add(cost);
        if self.steps <= self.ceiling {
            return Ok(());
        }
        Err(if self.steps > self.limits.max_steps {
            Fail::Steps
        } else {
            Fail::Budget
        })
    }

    fn attempt<T>(&mut self, budget: u64, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<Option<T>> {
        let (outer, depth, len) = (self.ceiling, self.depth, self.stack.len());
        self.ceiling = outer.min(self.steps.saturating_add(budget));
        let result = f(self);
        self.ceiling = outer;
        match result {
            Err(Fail::Budget) if self.steps <= outer => {
                self.depth = depth;
                self.stack.truncate(len);
                Ok(None)
            }
            other => other.map(Some),
        }
    }

    #[inline]
    const fn enter(&mut self) -> Res<()> {
        if self.depth >= self.limits.max_depth {
            return Err(Fail::Depth);
        }
        self.depth = self.depth.wrapping_add(1);
        Ok(())
    }

    #[inline]
    const fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    #[inline]
    fn node(&self, id: TermId) -> Node {
        self.heap.terms.node(id)
    }

    fn make(&mut self, node: Node) -> Res<TermId> {
        self.heap.terms.make(&self.levels, node)
    }

    fn new_local(&mut self, level: u32, ty: Clos) -> Res<u32> {
        self.heap.new_local(&self.levels, level, ty)
    }

    fn reset(&mut self) {
        self.caches.clear();
        self.spare.clear();
        self.heap.clear();
        self.stack.clear();
        self.depth = 0;
    }

    fn level_at(&mut self, level: LevelId, env: u32) -> Res<LevelId> {
        let root = self.heap.root_of(env);
        if root == 0 || !self.levels.has_param(level) {
            return Ok(level);
        }
        let key = pair(level.0, root);
        if let Some(known) = self.caches.levels.get(key) {
            return Ok(LevelId(split(known).1));
        }
        let (params, list) = self.heap.root_parts(root).ok_or(Fail::Invalid)?;
        let names = self.param_names.get(index(params)).ok_or(Fail::Invalid)?;
        let args = self.heap.terms.levels(list);
        let value = self
            .levels
            .subst_params(level, names, args)
            .ok_or(Fail::Nodes)?;
        self.caches.levels.set(key, pair(0, value.0));
        Ok(value)
    }

    fn list_at(&mut self, list: u32, env: u32) -> Res<u32> {
        let root = self.heap.root_of(env);
        if list == 0 || root == 0 {
            return Ok(list);
        }
        let mut levels = Vec::new();
        for at in 0..self.heap.terms.levels(list).len() {
            let level = *self.heap.terms.levels(list).get(at).ok_or(Fail::Invalid)?;
            levels.push(self.level_at(level, env)?);
        }
        self.heap.terms.level_list(&levels)
    }

    fn const_root(&mut self, at: Clos, name: NameId, list: u32) -> Res<u32> {
        let constant = *self.constant(name).ok_or(Fail::Unknown(name))?;
        if self.heap.terms.levels(list).len() != constant.arity {
            return Err(Fail::Arity(name));
        }
        if list == 0 {
            return Ok(0);
        }
        let root = self.heap.root_of(at.env);
        let key = pair(at.term.0, root);
        if let Some(known) = self.caches.roots.get(key) {
            return Ok(split(known).1);
        }
        let list = self.list_at(list, root)?;
        let names = self
            .param_names
            .get(index(constant.params))
            .ok_or(Fail::Invalid)?;
        let identity = self
            .heap
            .terms
            .levels(list)
            .iter()
            .zip(names)
            .all(|(&level, &name)| {
                self.levels.get(level) == Some(crate::level::Level::Param(name))
            });
        let value = if identity {
            0
        } else {
            self.heap.root(constant.params, list)?
        };
        self.caches.roots.set(key, pair(0, value));
        Ok(value)
    }

    fn levels_equal(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let equal = self.levels.is_equiv(a, b);
        if self.levels.exhausted() {
            return Err(Fail::Steps);
        }
        Ok(equal)
    }

    fn level_zero(&mut self, level: LevelId) -> Res<bool> {
        self.levels_equal(level, self.levels.zero())
    }

    fn level_leq(&mut self, a: LevelId, b: LevelId) -> Res<bool> {
        let below = self.levels.leq(a, b);
        if self.levels.exhausted() {
            return Err(Fail::Steps);
        }
        Ok(below)
    }

    fn lists_equal(&mut self, a: u32, b: u32) -> Res<bool> {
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
