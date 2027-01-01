import proofseam.kcheck.jsoncodec.tokens

namespace Proofseam.KCheck.JsonCodec

private theorem bits_all_clean (bs : List Bool) : (bs.map fun x => if x then '1' else '0').all (fun c => c != ' ') = true := by
  induction bs with | nil => rfl | cons x _ ih => cases x <;> exact ih

theorem isCleanToken_bits (bs : List Bool) (hne : bs ≠ []) : isCleanToken (String.intercalate "" (bs.map boolDigit)) = true := by
  rw [isCleanToken, bits_toList]; cases bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have h1 : ((if b then '1' else '0') != ' ') = true := by cases b <;> decide
    simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, List.all_cons, h1, bits_all_clean bs, Bool.and_self]

end Proofseam.KCheck.JsonCodec
