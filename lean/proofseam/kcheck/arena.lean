import proofseam.kcheck.arena.exportdag
import proofseam.kcheck.arena.limbs
import proofseam.kcheck.arena.limbarith
import proofseam.kcheck.arena.dualarena
import proofseam.kcheck.arena.trace
import proofseam.kcheck.arena.codec
import proofseam.kcheck.arena.soundness

namespace Proofseam.KCheck.Arena

private theorem limbBase_ge_32 : 32 ≤ limbBase := by
  unfold limbBase
  exact Nat.le_trans (show 32 ≤ 2 ^ 5 by decide) (Nat.pow_le_pow_right (show 0 < 2 by omega) (show 5 ≤ 64 by omega))

private theorem u64Max_lt_limbBase : u64Max < limbBase := by have := limbBase_ge_32; unfold u64Max; omega
private theorem small_lt_limbBase (k : Nat) (hk : k < 32) : k < limbBase := by have := limbBase_ge_32; omega
private theorem mod17_lt_limbBase (k : Nat) : k % 17 < limbBase :=
  small_lt_limbBase (k % 17) (Nat.lt_trans (Nat.mod_lt k (show 0 < 17 by omega)) (show 17 < 32 by omega))

private theorem vectorCases_natCmp_bounded (seed : Nat) (a b : List Nat)
    (h : VectorCase.natCmp a b ∈ vectorCases seed) :
    (∀ x ∈ a, x < limbBase) ∧ (∀ x ∈ b, x < limbBase) := by
  unfold vectorCases at h; simp only [List.mem_append] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
  · simp [dagFixtures] at h1
  · simp only [natFixtures, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals cases h
    all_goals
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
         rcases hx with rfl | rfl | rfl <;> first | exact u64Max_lt_limbBase | exact small_lt_limbBase _ (by omega))
  · simp [arenaFixtures] at h3
  · unfold seededDagCases at h4; obtain ⟨_, _, hn⟩ := List.mem_flatMap.mp h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with hc | hc | hc <;> cases hc
  · unfold seededNatCases at h5; obtain ⟨_, _, hn⟩ := List.mem_flatMap.mp h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with hc | hc | hc
    · cases hc
    · cases hc
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact Nat.mod_lt _ (small_lt_limbBase 0 (by omega))
        · rw [hx]; exact mod17_lt_limbBase _
        · rw [hx]; exact small_lt_limbBase 0 (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Nat.mod_lt _ (small_lt_limbBase 0 (by omega))
        · rw [hx]; exact mod17_lt_limbBase _
    · cases hc
  · unfold seededArenaCases at h6; obtain ⟨_, _, hn⟩ := List.mem_map.mp h6; cases hn

theorem emitVectors_sound_iff (seed : Nat) (row : String) :
    row ∈ emitVectors seed ↔
      ∃ c ∈ vectorCases seed, ∃ d : DecodedRow,
        encodeCase c = row ∧ decodeRow row = some d ∧ d.verdict = caseVerdict c ∧
        d.MatchesCase c ∧ d.Sound ∧
        (∀ v ord a b, d = .natCmp v ord a b → v = true ∧ ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b)) := by
  constructor
  · intro hrow
    obtain ⟨c, hc, hce⟩ := (emitVectors_mem_iff seed row).mp hrow
    obtain ⟨d, hdec, hv, hm, hs⟩ := encodeCase_sound c
    refine ⟨c, hc, d, hce, hce ▸ hdec, hv, hm, hs, fun v ord a b hd => ?_⟩
    subst hd
    cases c with
    | natCmp _ _ => obtain ⟨rfl, rfl⟩ := hm; have hbd := vectorCases_natCmp_bounded seed a b hc; exact hs.2.2 hbd.1 hbd.2
    | _ => exact False.elim hm
  · intro ⟨c, hc, _, hce, _⟩
    exact (emitVectors_mem_iff seed row).mpr ⟨c, hc, hce⟩

end Proofseam.KCheck.Arena
