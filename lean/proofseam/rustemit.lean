import proofseam.arith

namespace Proofseam.RustEmit

open Proofseam.Arith

inductive ArithOp where
  | checkedAddU64
  | checkedSubU64
  | checkedMulU64
  | checkedDivU64
  | saturatingAddU64
  | saturatingSubU64
  | saturatingMulU64
  deriving DecidableEq, Repr

def parseArithOp : String → Except String ArithOp
  | "checkedAddU64" => .ok .checkedAddU64
  | "checkedSubU64" => .ok .checkedSubU64
  | "checkedMulU64" => .ok .checkedMulU64
  | "checkedDivU64" => .ok .checkedDivU64
  | "saturatingAddU64" => .ok .saturatingAddU64
  | "saturatingSubU64" => .ok .saturatingSubU64
  | "saturatingMulU64" => .ok .saturatingMulU64
  | other => .error s!"unsupported arith op: {other}"

def canonicalSpecSymbol : ArithOp → String
  | .checkedAddU64 => "Proofseam.Arith.checkedAdd"
  | .checkedSubU64 => "Proofseam.Arith.checkedSub"
  | .checkedMulU64 => "Proofseam.Arith.checkedMul"
  | .checkedDivU64 => "Proofseam.Arith.checkedDiv"
  | .saturatingAddU64 => "Proofseam.Arith.saturatingAdd"
  | .saturatingSubU64 => "Proofseam.Arith.saturatingSub"
  | .saturatingMulU64 => "Proofseam.Arith.saturatingMul"

def evalArithOp (op : ArithOp) (a b : Nat) : Option Nat :=
  match op with
  | .checkedAddU64 => checkedAdd maxU64 a b
  | .checkedSubU64 => checkedSub a b
  | .checkedMulU64 => checkedMul maxU64 a b
  | .checkedDivU64 => checkedDiv a b
  | .saturatingAddU64 => some (saturatingAdd maxU64 a b)
  | .saturatingSubU64 => some (saturatingSub a b)
  | .saturatingMulU64 => some (saturatingMul maxU64 a b)

def emitArithOp : ArithOp → String
  | .checkedAddU64 =>
    "#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_add(b)\n}"
  | .checkedSubU64 =>
    "#[must_use]\npub const fn checked_sub_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_sub(b)\n}"
  | .checkedMulU64 =>
    "#[must_use]\npub const fn checked_mul_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_mul(b)\n}"
  | .checkedDivU64 =>
    "#[must_use]\npub const fn checked_div_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_div(b)\n}"
  | .saturatingAddU64 =>
    "#[must_use]\npub const fn saturating_add_u64(a: u64, b: u64) -> u64 {\n    a.saturating_add(b)\n}"
  | .saturatingSubU64 =>
    "#[must_use]\npub const fn saturating_sub_u64(a: u64, b: u64) -> u64 {\n    a.saturating_sub(b)\n}"
  | .saturatingMulU64 =>
    "#[must_use]\npub const fn saturating_mul_u64(a: u64, b: u64) -> u64 {\n    a.saturating_mul(b)\n}"

def hasDuplicateOps : List ArithOp → Bool
  | [] => false
  | op :: rest => rest.contains op || hasDuplicateOps rest

def moduleHeader : String :=
  "#![no_std]\n#![forbid(unsafe_code)]"

def joinBlocks : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n\n" ++ joinBlocks xs

def emitArithModule (ops : List ArithOp) : Except String String :=
  if ops.isEmpty then
    .error "empty arith op list"
  else if hasDuplicateOps ops then
    .error "duplicate arith op"
  else
    .ok (joinBlocks (moduleHeader :: ops.map emitArithOp) ++ "\n")

theorem emitArithModule_deterministic (a b : List ArithOp) (h : a = b) :
    emitArithModule a = emitArithModule b :=
  congrArg emitArithModule h

theorem emitArithModule_empty_err (ops : List ArithOp) (h : ops = []) :
    emitArithModule ops = .error "empty arith op list" := by
  subst h
  rfl

theorem emitArithModule_dup_err (op : ArithOp) :
    emitArithModule [op, op] = .error "duplicate arith op" := by
  simp [emitArithModule, hasDuplicateOps]

theorem parseArithOp_unsupported_err (s : String)
    (hCheckedAdd : s ≠ "checkedAddU64")
    (hCheckedSub : s ≠ "checkedSubU64")
    (hCheckedMul : s ≠ "checkedMulU64")
    (hCheckedDiv : s ≠ "checkedDivU64")
    (hSaturatingAdd : s ≠ "saturatingAddU64")
    (hSaturatingSub : s ≠ "saturatingSubU64")
    (hSaturatingMul : s ≠ "saturatingMulU64") :
    parseArithOp s = .error s!"unsupported arith op: {s}" := by
  unfold parseArithOp
  repeat' split
  all_goals first | rfl | contradiction

theorem evalArithOp_checkedAdd_spec (a b : Nat) :
    evalArithOp .checkedAddU64 a b = checkedAdd maxU64 a b :=
  rfl

theorem evalArithOp_checkedSub_spec (a b : Nat) :
    evalArithOp .checkedSubU64 a b = checkedSub a b :=
  rfl

theorem evalArithOp_checkedMul_spec (a b : Nat) :
    evalArithOp .checkedMulU64 a b = checkedMul maxU64 a b :=
  rfl

theorem evalArithOp_checkedDiv_spec (a b : Nat) :
    evalArithOp .checkedDivU64 a b = checkedDiv a b :=
  rfl

theorem evalArithOp_saturatingAdd_spec (a b : Nat) :
    evalArithOp .saturatingAddU64 a b = some (saturatingAdd maxU64 a b) :=
  rfl

theorem evalArithOp_saturatingSub_spec (a b : Nat) :
    evalArithOp .saturatingSubU64 a b = some (saturatingSub a b) :=
  rfl

theorem evalArithOp_saturatingMul_spec (a b : Nat) :
    evalArithOp .saturatingMulU64 a b = some (saturatingMul maxU64 a b) :=
  rfl

theorem evalArithOp_checkedAdd_overflow_none :
    evalArithOp .checkedAddU64 maxU64 1 = none := by
  unfold evalArithOp checkedAdd maxU64 maxUint
  simp

theorem evalArithOp_checkedSub_underflow_none :
    evalArithOp .checkedSubU64 0 1 = none := by
  unfold evalArithOp checkedSub
  simp

theorem evalArithOp_checkedMul_overflow_none :
    evalArithOp .checkedMulU64 maxU64 2 = none := by
  unfold evalArithOp checkedMul maxU64 maxUint
  simp

theorem evalArithOp_checkedDiv_zero_none (a : Nat) :
    evalArithOp .checkedDivU64 a 0 = none := by
  unfold evalArithOp checkedDiv
  simp

theorem evalArithOp_saturatingAdd_clamp :
    evalArithOp .saturatingAddU64 maxU64 1 = some maxU64 := by
  unfold evalArithOp saturatingAdd maxU64 maxUint
  simp

theorem evalArithOp_saturatingSub_clamp :
    evalArithOp .saturatingSubU64 0 1 = some 0 := by
  unfold evalArithOp saturatingSub
  simp

theorem evalArithOp_saturatingMul_clamp :
    evalArithOp .saturatingMulU64 maxU64 2 = some maxU64 := by
  unfold evalArithOp saturatingMul maxU64 maxUint
  simp

theorem emitArithModule_single_exact (op : ArithOp) :
    emitArithModule [op] =
      .ok (moduleHeader ++ "\n\n" ++ emitArithOp op ++ "\n") := by
  simp [emitArithModule, hasDuplicateOps, joinBlocks]

end Proofseam.RustEmit
