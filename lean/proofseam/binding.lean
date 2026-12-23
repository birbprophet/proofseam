import Std.Data.String.ToInt

namespace Proofseam.Binding

inductive PtrWidth where
  | w32 | w64
deriving DecidableEq, Repr

inductive RustScalar where
  | u8 | u16 | u32 | u64 | u128 | usize
  | i8 | i16 | i32 | i64 | i128 | isize | bool
deriving DecidableEq, Repr

def bitWidth (pw : PtrWidth) : RustScalar → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 => 64
  | .u128 | .i128 => 128
  | .usize | .isize => if pw = .w32 then 32 else 64
  | .bool => 1

def isSigned : RustScalar → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 | .isize => true
  | _ => false

def isWideDecimal : RustScalar → Bool
  | .u64 | .i64 | .u128 | .i128 => true
  | _ => false

inductive RustTy where
  | scalar (kind : RustScalar)
  | tuple (elems : List RustTy)
  | option (inner : RustTy)
  | result (ok err : RustTy)

inductive PreOp where
  | lt | le | gt | ge | eq | ne
deriving DecidableEq, Repr

inductive PreRhs where
  | param (name : String)
  | int (value : Int)
deriving DecidableEq, Repr

structure Precondition where
  lhs : String
  op : PreOp
  rhs : PreRhs
deriving DecidableEq, Repr

structure FnSig where
  rustPath : String
  leanName : String
  params : List (String × RustTy)
  returnType : RustTy
  preconditions : List Precondition := []
  pointerWidth : PtrWidth := .w32

def frame (s rest : String) : String :=
  String.ofList (s.length.repr.toList ++ '_' :: (s.toList ++ rest.toList))

private theorem readLength (n : Nat) (xs : List Char) :
    (n.repr.toList ++ '_' :: xs).takeWhile Char.isDigit = n.repr.toList := by
  rw [List.takeWhile_append_of_pos]
  · simp [List.takeWhile, show '_'.isDigit = false by decide]
  · intro c hc
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem frame_eq {a b c d : String} :
    frame a b = frame c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    unfold frame at h
    have e := String.ofList_inj.mp h
    have len := congrArg (List.takeWhile Char.isDigit) e
    rw [readLength, readLength, String.toList_inj, Nat.repr_inj] at len
    rw [len] at e
    have body := (List.cons.inj (List.append_cancel_left e)).2
    have parts := List.append_inj body (by rw [String.length_toList, String.length_toList, len])
    exact ⟨String.toList_inj.mp parts.1, String.toList_inj.mp parts.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def pack : List String → String
  | [] => frame "nil" ""
  | s :: ss => frame "cons" (frame s (pack ss))

theorem pack_injective : Function.Injective pack := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [pack, frame_eq]
  | cons x xs ih =>
    intro ys
    cases ys <;> simp [pack, frame_eq]
    exact fun h t => ⟨h, ih t⟩

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ (xs : List α), xs.eraseDups.Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup _⟩
    simp [List.mem_eraseDups]
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def encodeScalar : RustScalar → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
  | .u128 => "u128" | .usize => "usize"
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
  | .i128 => "i128" | .isize => "isize" | .bool => "bool"

theorem encodeScalar_injective : Function.Injective encodeScalar := by
  intro a b h
  let decode (t : String) := ([.u8, .u16, .u32, .u64, .u128, .usize, .i8, .i16, .i32, .i64, .i128, .isize, .bool] : List RustScalar).find? fun x => decide (encodeScalar x = t)
  have inv : ∀ s, decode (encodeScalar s) = some s := by intro s; cases s <;> rfl
  exact Option.some.inj ((inv a).symm.trans ((congrArg decode h).trans (inv b)))

def encodeTy : RustTy → String
  | .scalar s => frame "s" (encodeScalar s)
  | .tuple xs => frame "t" (pack (xs.map encodeTy))
  | .option x => frame "o" (encodeTy x)
  | .result x y => frame "r" (frame (encodeTy x) (encodeTy y))

theorem encodeTy_injective : Function.Injective encodeTy := by
  intro a
  induction a using RustTy.rec
    (motive_2 := fun xs => ∀ (ys : List RustTy), xs.map encodeTy = ys.map encodeTy → xs = ys) with
  | scalar s =>
    intro b
    cases b <;> simp [encodeTy, frame_eq, encodeScalar_injective.eq_iff]
  | tuple xs ih =>
    intro b
    cases b <;> simp [encodeTy, frame_eq, pack_injective.eq_iff]
    exact ih _
  | option x ih =>
    intro b
    cases b <;> simp [encodeTy, frame_eq]
    exact fun h => ih h
  | result x y hx hy =>
    intro b
    cases b <;> simp [encodeTy, frame_eq]
    exact fun h k => ⟨hx h, hy k⟩
  | nil ys h => cases ys <;> simp_all
  | cons x xs hx hxs ys h =>
    cases ys <;> simp at h
    rw [hx h.1, hxs _ h.2]

def aeneasScalar : RustScalar → String
  | .u8 => "U8" | .u16 => "U16" | .u32 => "U32" | .u64 => "U64"
  | .u128 => "U128" | .usize => "Usize"
  | .i8 => "I8" | .i16 => "I16" | .i32 => "I32" | .i64 => "I64"
  | .i128 => "I128" | .isize => "Isize" | .bool => "Bool"

theorem aeneasScalar_injective : Function.Injective aeneasScalar := by
  intro a b h
  let decode (t : String) := ([.u8, .u16, .u32, .u64, .u128, .usize, .i8, .i16, .i32, .i64, .i128, .isize, .bool] : List RustScalar).find? fun x => decide (aeneasScalar x = t)
  have inv : ∀ s, decode (aeneasScalar s) = some s := by intro s; cases s <;> rfl
  exact Option.some.inj ((inv a).symm.trans ((congrArg decode h).trans (inv b)))

inductive LeanTy where
  | const (name : String)
  | product (factors : List LeanTy)
  | app (fn arg : LeanTy)

def aeneasTy : RustTy → LeanTy
  | .scalar s => .const (aeneasScalar s)
  | .tuple xs => .product (xs.map aeneasTy)
  | .option x => .app (.const "Option") (aeneasTy x)
  | .result x y => .app (.app (.const "Aeneas.Std.core.result.Result") (aeneasTy x)) (aeneasTy y)

theorem aeneasTy_injective : Function.Injective aeneasTy := by
  intro a
  induction a using RustTy.rec
    (motive_2 := fun xs => ∀ (ys : List RustTy), xs.map aeneasTy = ys.map aeneasTy → xs = ys) with
  | scalar s =>
    intro b
    cases b <;> simp [aeneasTy, aeneasScalar_injective.eq_iff]
  | tuple xs ih =>
    intro b
    cases b <;> simp [aeneasTy]
    exact ih _
  | option x ih =>
    intro b
    cases b <;> simp [aeneasTy]
    exact fun h => ih h
  | result x y hx hy =>
    intro b
    cases b <;> simp [aeneasTy]
    exact fun h k => ⟨hx h, hy k⟩
  | nil ys h => cases ys <;> simp_all
  | cons x xs hx hxs ys h =>
    cases ys <;> simp at h
    rw [hx h.1, hxs _ h.2]

def encodePreOp : PreOp → String
  | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥" | .eq => "=" | .ne => "≠"

theorem encodePreOp_injective : Function.Injective encodePreOp := by
  intro a b h
  let decode (t : String) := ([.lt, .le, .gt, .ge, .eq, .ne] : List PreOp).find? fun x => decide (encodePreOp x = t)
  have inv : ∀ s, decode (encodePreOp s) = some s := by intro s; cases s <;> rfl
  exact Option.some.inj ((inv a).symm.trans ((congrArg decode h).trans (inv b)))

def encodePreRhs : PreRhs → String
  | .param name => frame "var" name
  | .int n => frame "int" n.repr

theorem encodePreRhs_injective : Function.Injective encodePreRhs := by
  intro a b
  cases a <;> cases b <;> simp [encodePreRhs, frame_eq, Int.repr_inj]

def encodePrecondition (p : Precondition) : String :=
  pack [p.lhs, encodePreOp p.op, encodePreRhs p.rhs]

theorem encodePrecondition_injective : Function.Injective encodePrecondition := by
  intro a b
  cases a
  cases b
  simp [encodePrecondition, pack_injective.eq_iff, encodePreOp_injective.eq_iff,
    encodePreRhs_injective.eq_iff]

def encodeParam (p : String × RustTy) : String := frame p.1 (encodeTy p.2)

theorem encodeParam_injective : Function.Injective encodeParam := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [encodeParam, frame_eq, encodeTy_injective.eq_iff]

def encodeWidth : PtrWidth → String
  | .w32 => "32" | .w64 => "64"

theorem encodeWidth_injective : Function.Injective encodeWidth := by
  intro a b
  cases a <;> cases b <;> decide

private theorem map_eq {α : Type} {f : α → String} (hf : Function.Injective f)
    {xs ys : List α} : xs.map f = ys.map f ↔ xs = ys :=
  List.map_inj_right (fun _ _ h => hf h)

def encodeFnSig (s : FnSig) : String :=
  pack [s.rustPath, s.leanName, pack (s.params.map encodeParam), encodeTy s.returnType,
    pack (s.preconditions.map encodePrecondition), encodeWidth s.pointerWidth]

theorem encodeFnSig_injective : Function.Injective encodeFnSig := by
  intro a b
  cases a
  cases b
  simp [encodeFnSig, pack_injective.eq_iff, map_eq encodeParam_injective,
    encodeTy_injective.eq_iff, map_eq encodePrecondition_injective, encodeWidth_injective.eq_iff]

inductive Val where
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | pair (left right : Val)
  | opt (value : Option Val)
  | res (value : Except Val Val)

def evalPre (env : List (String × Int)) (p : Precondition) : Bool :=
  let rhs := match p.rhs with
    | .param name => env.lookup name
    | .int n => some n
  match env.lookup p.lhs, rhs with
  | some a, some b =>
    match p.op with
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .gt => decide (a > b)
    | .ge => decide (a ≥ b)
    | .eq => decide (a = b)
    | .ne => decide (a ≠ b)
  | _, _ => false

def evalPreAll (env : List (String × Int)) (ps : List Precondition) : Bool :=
  ps.all (evalPre env)

theorem precondition_conj_monotone (env : List (String × Int)) (p : Precondition)
    (ps : List Precondition) :
    evalPreAll env (p :: ps) = true → evalPreAll env ps = true := by
  simp [evalPreAll, List.all_cons]

theorem weakened_guard_admits_zero :
    evalPreAll [("b", 0)] [⟨"b", .ge, .int 0⟩] = true ∧
    evalPreAll [("b", 0)] [⟨"b", .gt, .int 0⟩] = false := by
  decide

structure BindingObligation where
  sig : FnSig
  theoremName : String
  specTag : String
  obligations : List Precondition

def obligationKey (ob : BindingObligation) : String :=
  pack [encodeFnSig ob.sig, ob.theoremName, ob.specTag,
    pack (ob.obligations.map encodePrecondition)]

theorem obligationKey_injective : Function.Injective obligationKey := by
  intro a b
  cases a
  cases b
  simp [obligationKey, pack_injective.eq_iff, encodeFnSig_injective.eq_iff,
    map_eq encodePrecondition_injective]

theorem binding_rejects_signature_mismatch (ob : BindingObligation) {s1 s2 : FnSig}
    (h : s1 ≠ s2) :
    obligationKey { ob with sig := s1 } ≠ obligationKey { ob with sig := s2 } := by
  intro heq
  exact h (congrArg BindingObligation.sig (obligationKey_injective heq))

theorem binding_rejects_precondition_weakening {ob1 ob2 : BindingObligation}
    (h : ob1.sig.preconditions ≠ ob2.sig.preconditions) :
    obligationKey ob1 ≠ obligationKey ob2 := by
  intro heq
  exact h (congrArg (fun ob => ob.sig.preconditions) (obligationKey_injective heq))

def intEnv (sig : FnSig) (args : List Val) : List (String × Int) :=
  (sig.params.zip args).filterMap fun
    | ((name, _), .nat n) => some (name, n)
    | ((name, _), .int n) => some (name, n)
    | _ => none

def GuardedEquivalence (ob : BindingObligation)
    (run : String → List Val → Option Val) (spec : String → List Val → Val) : Prop :=
  ∀ args, args.length = ob.sig.params.length →
    evalPreAll (intEnv ob.sig args) ob.obligations = true →
    run ob.sig.rustPath args = some (spec ob.specTag args)

theorem guarded_binding_sound {requested audited : BindingObligation}
    {run : String → List Val → Option Val} {spec : String → List Val → Val}
    (key : obligationKey requested = obligationKey audited)
    (guards : requested.obligations = requested.sig.preconditions)
    (proof : GuardedEquivalence audited run spec)
    (args : List Val) (arity : args.length = requested.sig.params.length)
    (accepted : evalPreAll (intEnv requested.sig args) requested.sig.preconditions = true) :
    run requested.sig.rustPath args = some (spec requested.specTag args) := by
  cases obligationKey_injective key
  exact proof args arity (guards.symm ▸ accepted)

abbrev U128 := Fin (2 ^ 128)

def wideningMulAdd (a b c : U128) : U128 × Bool :=
  let high := (a.val * b.val + c.val) / 2 ^ 128
  (a * b + c, decide (high ≠ 0))

theorem widening_u128_mul_add_sound (a b c : U128) :
    let total := a.val * b.val + c.val
    let out := wideningMulAdd a b c
    out.1.val = total % 2 ^ 128 ∧
    (out.2 = false ↔ out.1.val = total) ∧
    (out.2 = true ↔ 2 ^ 128 ≤ total) := by
  simp only [wideningMulAdd, Fin.val_add, Fin.val_mul, Nat.mod_add_mod,
    decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

structure VerifiedBinding where
  fnName : String
  sigKey : String
  verified : Bool
deriving DecidableEq, Repr

structure CrateCoverage where
  crateFns : List String
  bindings : List VerifiedBinding
deriving DecidableEq, Repr

def hasVerified (c : CrateCoverage) (f : String) : Bool :=
  c.bindings.any fun b => b.fnName == f && b.verified

theorem hasVerified_iff (c : CrateCoverage) (f : String) :
    hasVerified c f = true ↔ ∃ b ∈ c.bindings, b.fnName = f ∧ b.verified = true := by
  simp [hasVerified]

def coveredFns (c : CrateCoverage) : List String :=
  c.crateFns.filter (hasVerified c)

def uncoveredFns (c : CrateCoverage) : List String :=
  c.crateFns.filter fun f => !hasVerified c f

def surfaceCComplete (c : CrateCoverage) : Bool :=
  c.crateFns.all (hasVerified c) && c.bindings.all VerifiedBinding.verified

theorem surfaceCComplete_iff_no_uncovered (c : CrateCoverage) :
    surfaceCComplete c = true ↔
      uncoveredFns c = [] ∧ (∀ b ∈ c.bindings, b.verified = true) := by
  simp [surfaceCComplete, uncoveredFns, List.filter_eq_nil_iff]

theorem unproven_sibling_blocks_complete {c : CrateCoverage} {f : String}
    (member : f ∈ c.crateFns)
    (missing : ∀ b ∈ c.bindings, b.fnName = f → b.verified = false) :
    f ∈ uncoveredFns c ∧ surfaceCComplete c = false := by
  have absent : hasVerified c f ≠ true := by
    intro h
    obtain ⟨b, hb, name, verified⟩ := (hasVerified_iff c f).mp h
    rw [missing b hb name] at verified
    contradiction
  have uncovered : f ∈ uncoveredFns c := by
    simp [uncoveredFns, member, Bool.eq_false_iff.mpr absent]
  refine ⟨uncovered, Bool.eq_false_iff.mpr fun complete => ?_⟩
  rw [((surfaceCComplete_iff_no_uncovered c).mp complete).1] at uncovered
  contradiction

theorem coverage_partition {c : CrateCoverage} {f : String} (member : f ∈ c.crateFns) :
    (f ∈ coveredFns c ∨ f ∈ uncoveredFns c) ∧
    ¬(f ∈ coveredFns c ∧ f ∈ uncoveredFns c) := by
  cases h : hasVerified c f <;> simp [coveredFns, uncoveredFns, member, h]

def bindingRow (b : VerifiedBinding) : String :=
  pack [b.fnName, b.sigKey, if b.verified then "1" else "0"]

theorem bindingRow_injective : Function.Injective bindingRow := by
  rintro ⟨_, _, _ | _⟩ ⟨_, _, _ | _⟩ <;> simp [bindingRow, pack_injective.eq_iff]

def manifest (c : CrateCoverage) : List VerifiedBinding :=
  c.bindings.mergeSort fun a b => decide (bindingRow a ≤ bindingRow b)

theorem manifest_perm (c : CrateCoverage) : (manifest c).Perm c.bindings :=
  List.mergeSort_perm _ _

private theorem manifest_sorted (c : CrateCoverage) :
    (manifest c).Pairwise (fun a b => bindingRow a ≤ bindingRow b) := by
  unfold manifest
  have sorted := List.pairwise_mergeSort
    (le := fun a b => decide (bindingRow a ≤ bindingRow b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Std.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Std.le_total)
    c.bindings
  simpa using sorted

theorem manifest_eq_iff {c1 c2 : CrateCoverage} :
    manifest c1 = manifest c2 ↔ c1.bindings.Perm c2.bindings := by
  constructor
  · intro h
    have perm := manifest_perm c1
    rw [h] at perm
    exact perm.symm.trans (manifest_perm c2)
  · intro h
    exact List.Perm.eq_of_pairwise
      (fun _ _ _ _ ab ba => bindingRow_injective (Std.le_antisymm ab ba))
      (manifest_sorted c1) (manifest_sorted c2)
      ((manifest_perm c1).trans (h.trans (manifest_perm c2).symm))

theorem digest_binding_detects_tamper {c1 c2 : CrateCoverage} {b1 b2 : VerifiedBinding}
    {rest : List VerifiedBinding}
    (before : c1.bindings.Perm (b1 :: rest)) (after : c2.bindings.Perm (b2 :: rest))
    (changed : b1.sigKey ≠ b2.sigKey) : manifest c1 ≠ manifest c2 := by
  intro same
  have perm := before.symm.trans ((manifest_eq_iff.mp same).trans after)
  have single : [b1] = [b2] :=
    List.perm_singleton.mp ((List.perm_append_right_iff rest).mp perm)
  exact changed (congrArg VerifiedBinding.sigKey (List.cons.inj single).1)

theorem manifest_binds_each_function {c1 c2 : CrateCoverage} {b1 b2 : VerifiedBinding}
    (old : b1 ∈ c1.bindings) (current : b2 ∈ c2.bindings)
    (sameName : b1.fnName = b2.fnName)
    (unique : ∀ a ∈ c2.bindings, ∀ b ∈ c2.bindings, a.fnName = b.fnName → a.sigKey = b.sigKey)
    (same : manifest c1 = manifest c2) : b1.sigKey = b2.sigKey := by
  have retained := (manifest_eq_iff.mp same).mem_iff.mp old
  exact unique b1 retained b2 current sameName

end Proofseam.Binding
