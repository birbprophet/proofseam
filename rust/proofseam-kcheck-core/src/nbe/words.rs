macro_rules! known {
    ($($name:ident = $at:literal $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(super) enum Word { $($name),* }

        pub(super) const WORDS: &[&str] = &[$($text),*];

        impl Word {
            pub(super) const fn at(self) -> u32 {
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
