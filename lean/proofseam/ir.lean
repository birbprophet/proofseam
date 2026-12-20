namespace Proofseam.Ir
inductive ScalarKind where | bool | u16 | u32 | u64 | u128 | i64 | i128
deriving DecidableEq, Repr
def ScalarKind.usesDecimalString : ScalarKind → Bool
  | .u64 | .u128 | .i64 | .i128 => true | _ => false
inductive SeamType where
  | scalar (kind : ScalarKind)
  | option (inner : SeamType)
  | list (item : SeamType)
  | structRef (name : String)
  | result (ok : SeamType) (err : String)
deriving DecidableEq, Repr
structure SeamField where
  name : String
  ty : SeamType
deriving DecidableEq, Repr
structure SeamConstant where
  name : String
  kind : ScalarKind
  encodedValue : String
deriving DecidableEq, Repr
structure SeamFunction where
  name : String
  params : List SeamField
  returns : SeamType
deriving DecidableEq, Repr
structure SeamInvariant where
  name : String
  theoremName : String
  description : String
deriving DecidableEq, Repr
structure SeamIrModule where
  moduleName : String
  constants : List SeamConstant
  structs : List (String × List SeamField)
  errors : List (String × List String)
  functions : List SeamFunction
  invariants : List SeamInvariant
deriving DecidableEq, Repr
theorem wideInt_usesDecimalString_iff (k : ScalarKind) :
    k.usesDecimalString = true ↔ k = .u64 ∨ k = .u128 ∨ k = .i64 ∨ k = .i128 := by
  cases k <;> simp [ScalarKind.usesDecimalString]
end Proofseam.Ir
