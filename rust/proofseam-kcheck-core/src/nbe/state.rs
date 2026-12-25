use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::env::QuotKind;
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::nat::Nat;
use crate::policy::AxiomPolicy;

use super::fail::{Code, Fail, Res};
use super::quote::QuoteMap;
use super::recall::{Found, Key, Recall};
use super::table::{Memo, index};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Val};

pub(super) const EPOCH: usize = 1 << 17;
const MEMO_LIMIT: usize = 1 << 17;
const SIDE_CAP: usize = EPOCH << 1;
const RECENT: usize = 16;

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
    pub(super) v320: bool,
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
    Cheap,
    Core,
    Full,
    Unfold,
    Method,
    Unit,
    Quote,
    Body,
}

impl Side {
    const ALL: [Self; 9] = [
        Self::Type,
        Self::Cheap,
        Self::Core,
        Self::Full,
        Self::Unfold,
        Self::Method,
        Self::Unit,
        Self::Quote,
        Self::Body,
    ];

    const fn at(self) -> usize {
        match self {
            Self::Type => 0,
            Self::Quote => 1,
            Self::Cheap => 3,
            Self::Core => 4,
            Self::Full => 5,
            Self::Unfold => 6,
            Self::Method => 7,
            Self::Unit => 2,
            Self::Body => 8,
        }
    }

    const fn bit(self) -> u32 {
        match self {
            Self::Type | Self::Body => 0,
            Self::Cheap | Self::Core => 1,
            Self::Full => 2,
            Self::Unfold | Self::Method => 3,
            Self::Unit => 6,
            Self::Quote => 7,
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
        if let Some(&known) = self.base.get(index(term.0)) {
            return Val(known);
        }
        self.outside(term)
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, term: TermId) -> Val {
        let known = term.scratch_index().and_then(|at| self.scratch.get(at));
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
    recall: Recall,
    spare: (Memo, Memo),
    pub(super) stuck: Memo,
    recent: Vec<(Val, Nat)>,
    pending: Option<Vec<(Side, Val)>>,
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
            recall: Recall::new(),
            spare: (
                Memo::new(MEMO_LIMIT, on.has(4)),
                Memo::new(MEMO_LIMIT, on.has(0)),
            ),
            stuck: Memo::new(MEMO_LIMIT, on.has(2)),
            recent: Vec::new(),
            pending: None,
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
                if list.capacity() > SIDE_CAP {
                    list.shrink_to(SIDE_CAP);
                }
            }
        }
        self.forget_numbers();
        self.conv.clear();
        self.fits.clear();
        self.levels.clear();
        self.lists.clear();
        self.rooted.clear();
        self.recall.clear();
        self.spare.0.clear();
        self.spare.1.clear();
        if let Some(pending) = &mut self.pending {
            pending.clear();
        }
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> Vec<usize> {
        let memos = [
            &self.conv,
            &self.fits,
            &self.levels,
            &self.lists,
            &self.rooted,
            &self.stuck,
            &self.spare.0,
            &self.spare.1,
        ];
        let sides = self.sides.iter();
        let sides = sides.map(|side| side.iter().filter(|&&at| at != 0).count());
        let mut held: Vec<usize> = memos.iter().map(|memo| memo.held()).chain(sides).collect();
        held.extend([self.recent.len(), self.recall.held()]);
        held
    }

    #[inline]
    pub(super) fn recalled(&self, key: &Key) -> Found {
        self.recall.find(key)
    }

    #[inline]
    pub(super) fn recall(&mut self, key: &Key, value: Val, ty: Val) {
        let found = Found {
            value: if self.enabled(7) { value } else { Val::NONE },
            ty: if self.enabled(0) { ty } else { Val::NONE },
        };
        if (found.value, found.ty) != (Val::NONE, Val::NONE) {
            self.recall.store(key, found, self.pending.is_some());
        }
    }

    fn forget_numbers(&mut self) {
        self.stuck.empty();
        self.recent.clear();
    }

    pub(super) fn recent(&self, at: Val) -> Option<&Nat> {
        let mut found = self.recent.iter().rev();
        found.find(|(own, _)| *own == at).map(|(_, value)| value)
    }

    pub(super) fn remember(&mut self, at: Val, value: &Nat) {
        if !self.enabled(Side::Full.bit()) {
            return;
        }
        if self.recent.len() >= RECENT {
            self.recent.remove(0);
        }
        self.recent.push((at, value.clone()));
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
        self.forget_numbers();
        for (side, at) in self.pending.take().unwrap_or_default() {
            self.write(side, at, Val::NONE);
        }
        self.recall.forget_noted();
        self.conv.empty();
        self.fits.empty();
        self.swap_spare();
    }
}

macro_rules! known {
    ($($name:ident = $at:literal $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(super) enum Word { $($name),* }

        pub(super) const WORDS: &[&str] = &[$($text),*];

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
    IsTrue = 54 "Decidable.isTrue",
    IsFalse = 55 "Decidable.isFalse",
    DecidableRec = 56 "Decidable.rec",
}

pub(super) fn word_bytes() -> usize {
    WORDS.iter().map(|word| word.len()).sum()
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
    pub(super) wasted: u64,
    pub(super) depth: u32,
    pub(super) retreats: u32,
    pub(super) fresh_level: u32,
    pub(super) declared: usize,
    pub(super) persist: bool,
    pub(super) list_buffer: Vec<LevelId>,
    pub(super) quote_map: QuoteMap,
    pub(super) import_cache: QuoteMap,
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
            wasted: 0,
            depth: 0,
            retreats: 0,
            fresh_level: 0,
            declared: usize::MAX,
            persist: on.has(9),
            list_buffer: Vec::new(),
            quote_map: QuoteMap::new(MEMO_LIMIT),
            import_cache: QuoteMap::new(MEMO_LIMIT),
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

    pub(super) fn params(&self, id: u32) -> Res<&[NameId]> {
        let names = self.param_names.get(index(id)).ok_or(Fail::Invalid)?;
        Ok(names)
    }

    pub(super) fn root(&mut self, params: u32, levels: u32) -> Res<u32> {
        self.params(params)?;
        self.heap.root(params, levels)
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
        let Some(steps) = self.steps.checked_add(cost) else {
            return Err(Code::STEPS);
        };
        self.steps = steps;
        if self.steps <= self.ceiling {
            return Ok(());
        }
        Err(self.spent())
    }

    #[cold]
    #[inline(never)]
    const fn spent(&self) -> Code {
        if self.steps > self.limits.max_steps {
            Code::STEPS
        } else {
            Code::BUDGET
        }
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
        self.depth = self.depth.wrapping_sub(1);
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
        self.quote_map.clear();
        self.import_cache.clear();
        self.heap.clear();
        self.args.clear();
        self.spine.clear();
        self.var_types.clear();
        self.depth = 0;
    }

    pub(super) fn sort(&mut self, level: LevelId) -> Res<Val> {
        if self.levels.get(level).is_none() {
            return Err(Fail::Invalid.into());
        }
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
        if self.levels.is_nonzero(level) {
            return Ok(false);
        }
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
