import ArithKernel
import proofseam.arith

open Aeneas.Std

theorem checked_add_u64_equiv (a b : U64) :
    arith_kernel.checked_add_u64 a b =
      Result.ok
        ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map
          (fun n => ⟨BitVec.ofNat 64 n⟩)) := by
  unfold arith_kernel.checked_add_u64 Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 Proofseam.Arith.maxUint
  have hspec := core.num.checked_add_UScalar_bv_spec a b
  cases h : core.num.checked_add_UScalar a b with
  | none =>
    rw [h] at hspec
    simp only [UScalar.max, UScalarTy.numBits] at hspec
    simp [U64.checked_add, h]
    omega
  | some r =>
    rw [h] at hspec
    simp only [UScalar.max, UScalarTy.numBits] at hspec
    have hbv : r = ⟨BitVec.ofNat 64 (a.val + b.val)⟩ := by
      cases r with
      | mk bv =>
        congr 1
        apply BitVec.eq_of_toNat_eq
        have h1 : a.val + b.val < 2 ^ 64 := by omega
        have h2 : bv.toNat = a.val + b.val := hspec.2.1
        change bv.toNat = (a.val + b.val) % 2 ^ 64
        rw [Nat.mod_eq_of_lt h1]
        exact h2
    simp [U64.checked_add, h, hbv]
    omega

theorem saturating_add_u64_equiv (a b : U64) :
    arith_kernel.saturating_add_u64 a b =
      Result.ok
        ⟨BitVec.ofNat 64 (Proofseam.Arith.saturatingAdd Proofseam.Arith.maxU64 a.val b.val)⟩ := by
  unfold arith_kernel.saturating_add_u64 Proofseam.Arith.saturatingAdd Proofseam.Arith.maxU64 Proofseam.Arith.maxUint
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.max, UScalarTy.numBits]
  congr 1
  congr 1
  rw [Nat.min_comm]
