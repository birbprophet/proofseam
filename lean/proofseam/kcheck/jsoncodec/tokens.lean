import proofseam.kcheck.jsoncodec.row

namespace Proofseam.KCheck.JsonCodec
def isCanonicalDecimal : List Nat → Bool
  | [] => false | [d] => decide (d < 10) | d :: ds => decide (0 < d ∧ d < 10) && ds.all (fun x => decide (x < 10))
def evalDecimalAux (acc : Nat) : List Nat → Nat | [] => acc | d :: ds => evalDecimalAux (acc * 10 + d) ds
def evalDecimal (digits : List Nat) : Nat := evalDecimalAux 0 digits

theorem isCanonicalDecimal_single (d : Nat) (h : d < 10) : isCanonicalDecimal [d] = true := by simp [isCanonicalDecimal, h]
theorem isCanonicalDecimal_leading_zero (d : Nat) (ds : List Nat) : isCanonicalDecimal (0 :: d :: ds) = false := by simp [isCanonicalDecimal]

theorem isCanonicalDecimal_nonempty (digits : List Nat) (h : isCanonicalDecimal digits = true) : digits ≠ [] ∧ ∀ d ∈ digits, d < 10 := by
  cases digits with
  | nil => simp [isCanonicalDecimal] at h
  | cons x xs =>
    cases xs with
    | nil => simp only [isCanonicalDecimal, decide_eq_true_eq] at h; exact ⟨List.cons_ne_nil _ _, fun d hd => by simp only [List.mem_singleton] at hd; omega⟩
    | cons y ys =>
      simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨List.cons_ne_nil _ _, fun d hd => (List.mem_cons.mp hd).elim (fun _ => by omega) (h.2 d)⟩

theorem evalDecimalAux_eq (acc : Nat) (ds : List Nat) : evalDecimalAux acc ds = acc * 10 ^ ds.length + evalDecimal ds := by
  induction ds generalizing acc with
  | nil => simp [evalDecimalAux, evalDecimal]
  | cons d ds ih =>
    simp only [evalDecimalAux, evalDecimal, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 10 + d), ih d, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds.length)]; omega

theorem evalDecimal_cons (d : Nat) (ds : List Nat) : evalDecimal (d :: ds) = d * 10 ^ ds.length + evalDecimal ds := by
  simpa [evalDecimal, evalDecimalAux] using evalDecimalAux_eq d ds

theorem isCanonicalDecimal_zero_iff (digits : List Nat) (h : isCanonicalDecimal digits = true) : evalDecimal digits = 0 ↔ digits = [0] := by
  cases digits with
  | nil => simp [isCanonicalDecimal] at h
  | cons d ds =>
    cases ds with
    | nil => simp [evalDecimal, evalDecimalAux]
    | cons y ys =>
      simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq] at h
      have hge : 0 < d * 10 ^ (y :: ys).length := Nat.mul_pos h.1.1 (Nat.pow_pos (by omega))
      rw [evalDecimal_cons]; exact ⟨fun _ => by omega, fun heq => by cases heq⟩

def parseDigitChar (c : Char) : Option Nat := let n := c.toNat; if 48 ≤ n ∧ n ≤ 57 then some (n - 48) else none
def parseDigitChars : List Char → Option (List Nat) | [] => some [] | c :: cs => parseDigitChar c >>= fun d => parseDigitChars cs >>= fun ds => some (d :: ds)
def parseNatChars (cs : List Char) : Option Nat := parseDigitChars cs >>= fun ds => if isCanonicalDecimal ds then some (evalDecimal ds) else none
def parseNat (s : String) : Option Nat := parseNatChars s.toList

private theorem parseDigitChar_digitChar (d : Nat) (h : d < 10) : parseDigitChar (Nat.digitChar d) = some d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem parseDigitChar_clean (c : Char) (d : Nat) (h : parseDigitChar c = some d) : c ≠ ' ' := by
  unfold parseDigitChar at h; dsimp only at h; split at h
  · rename_i hrange; intro heq; subst heq; have hs : (' ').toNat = 32 := rfl; omega
  · cases h

private theorem parseDigitChars_clean (cs : List Char) (ds : List Nat) (h : parseDigitChars cs = some ds) :
    (ds ≠ [] → cs ≠ []) ∧ ∀ c ∈ cs, c ≠ ' ' := by
  induction cs generalizing ds with
  | nil => cases h; exact ⟨fun hne => absurd rfl hne, by simp⟩
  | cons c cs ih =>
    unfold parseDigitChars at h
    cases hc : parseDigitChar c with
    | none => simp [hc] at h
    | some d =>
      cases hcs : parseDigitChars cs with
      | none => simp [hc, hcs] at h
      | some rest =>
        simp only [hc, hcs, some_bind, Option.some.injEq] at h; subst h; have ih' := ih rest hcs
        exact ⟨fun _ => List.cons_ne_nil _ _, fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ parseDigitChar_clean c d hc) (ih'.2 x)⟩

private theorem toDigitsCore_spec (fuel n : Nat) (ds : List Char) (accDs : List Nat)
    (hlt : n < fuel) (hacc : parseDigitChars ds = some accDs) (hbd : ∀ d ∈ accDs, d < 10) :
    ∃ res : List Nat,
      parseDigitChars (Nat.toDigitsCore 10 fuel n ds) = some res ∧ res ≠ [] ∧ (∀ d ∈ res, d < 10) ∧
      (res.head? = some 0 → n = 0 ∧ res = 0 :: accDs) ∧ evalDecimal res = n * 10 ^ accDs.length + evalDecimal accDs := by
  induction fuel generalizing n ds accDs with
  | zero => omega
  | succ fuel ih =>
    have hunfold : Nat.toDigitsCore 10 (fuel + 1) n ds =
        if n / 10 = 0 then Nat.digitChar (n % 10) :: ds else Nat.toDigitsCore 10 fuel (n / 10) (Nat.digitChar (n % 10) :: ds) := rfl
    rw [hunfold]; have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hpn : parseDigitChars (Nat.digitChar (n % 10) :: ds) = some ((n % 10) :: accDs) := by simp [parseDigitChars, parseDigitChar_digitChar (n % 10) hmod, hacc]
    have hbn : ∀ d ∈ (n % 10) :: accDs, d < 10 := fun d hd => (List.mem_cons.mp hd).elim (fun he => he ▸ hmod) (hbd d)
    by_cases hq : n / 10 = 0
    · simp only [hq, ↓reduceIte]
      have hn : n = n % 10 := by have hdm := Nat.div_add_mod n 10; rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
      exact ⟨(n % 10) :: accDs, hpn, List.cons_ne_nil _ _, hbn,
        fun hh => by simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨by omega, by rw [hh]⟩, by rw [evalDecimal_cons, ← hn]⟩
    · simp only [hq, ↓reduceIte]
      obtain ⟨res, hp, hne, hrb, hh, hev⟩ := ih (n / 10) _ _ (by omega) hpn hbn
      refine ⟨res, hp, hne, hrb, fun h0 => absurd (hh h0).1 hq, ?_⟩
      rw [hev, List.length_cons, evalDecimal_cons, Nat.pow_succ]
      have hdm := Nat.div_add_mod n 10
      have hmul : (n / 10) * (10 ^ accDs.length * 10) + (n % 10) * 10 ^ accDs.length = (10 * (n / 10) + n % 10) * 10 ^ accDs.length := by
        rw [Nat.add_mul, Nat.mul_comm 10 (n / 10), Nat.mul_assoc, Nat.mul_comm 10 (10 ^ accDs.length)]
      rw [← Nat.add_assoc, hmul, hdm]

theorem parseNatChars_toDigits (n : Nat) : parseNatChars (Nat.toDigits 10 n) = some n := by
  obtain ⟨res, hparse, hne, hbd, hhead, hev⟩ := toDigitsCore_spec (n + 1) n [] [] (Nat.lt_succ_self n) rfl (by simp)
  have hcan : isCanonicalDecimal res = true := by
    cases res with
    | nil => exact absurd rfl hne
    | cons d ds =>
      cases ds with
      | nil => simp [isCanonicalDecimal, hbd d List.mem_cons_self]
      | cons y ys =>
        have hd_lt := hbd d List.mem_cons_self; have hd_ne0 : d ≠ 0 := fun h0 => by subst h0; cases (hhead rfl).2
        simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨by omega, hd_lt⟩, fun x hx => hbd x (List.mem_cons_of_mem d hx)⟩
  have hev_n : evalDecimal res = n := by simpa [evalDecimal, evalDecimalAux] using hev
  unfold parseNatChars Nat.toDigits; rw [hparse, some_bind, hcan]; simp only [↓reduceIte, hev_n]

theorem parseNat_repr (n : Nat) : parseNat n.repr = some n := by
  unfold parseNat; rw [show n.repr.toList = Nat.toDigits 10 n by simp [Nat.repr]]; exact parseNatChars_toDigits n
theorem parseNat_toString (n : Nat) : parseNat (toString n) = some n := parseNat_repr n
theorem parseNatChars_toString (n : Nat) : parseNatChars (toString n).toList = some n := parseNat_toString n

theorem isCleanToken_repr (n : Nat) : isCleanToken n.repr = true := by
  obtain ⟨res, hparse, hne, _, _, _⟩ := toDigitsCore_spec (n + 1) n [] [] (Nat.lt_succ_self n) rfl (by simp)
  have hcl := parseDigitChars_clean (Nat.toDigits 10 n) res hparse
  simp only [isCleanToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, bne_iff_ne, show n.repr.toList = Nat.toDigits 10 n by simp [Nat.repr]]
  exact ⟨hcl.1 hne, hcl.2⟩
theorem isCleanToken_toString (n : Nat) : isCleanToken (toString n) = true := isCleanToken_repr n

def natListTokens (xs : List Nat) : List String := toString xs.length :: xs.map toString
def parseNatListBody : Nat → List (List Char) → Option (List Nat × List (List Char))
  | 0, ts => some ([], ts) | k + 1, t :: ts => parseNatChars t >>= fun x => parseNatListBody k ts >>= fun (xs, r) => some (x :: xs, r) | _ + 1, [] => none
def parseNatList : List (List Char) → Option (List Nat × List (List Char)) | [] => none | lenTok :: ts => parseNatChars lenTok >>= fun len => parseNatListBody len ts

theorem isCleanToken_natList (xs : List Nat) : (natListTokens xs).all isCleanToken = true := by simp [natListTokens, isCleanToken_repr]
theorem parseNatListBody_append (xs : List Nat) (rest : List (List Char)) : parseNatListBody xs.length (xs.map (String.toList ∘ toString) ++ rest) = some (xs, rest) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [parseNatListBody, parseNatChars_toDigits, ih]
theorem parseNatList_append (xs : List Nat) (rest : List (List Char)) : parseNatList ((natListTokens xs).map String.toList ++ rest) = some (xs, rest) := by
  simp [natListTokens, parseNatList, parseNatChars_toDigits, parseNatListBody_append]

def boolDigit (b : Bool) : String := if b then "1" else "0"
def parseFlagChars : List Char → Option Bool | ['0'] => some false | ['1'] => some true | _ => none
def parseFlags : Nat → List (List Char) → Option (List Bool × List (List Char))
  | 0, ts => some ([], ts) | k + 1, t :: ts => parseFlagChars t >>= fun b => parseFlags k ts >>= fun (bs, r) => some (b :: bs, r) | _ + 1, [] => none
theorem parseFlags_append (bs : List Bool) (rest : List (List Char)) : parseFlags bs.length (bs.map (String.toList ∘ boolDigit) ++ rest) = some (bs, rest) := by
  induction bs with | nil => rfl | cons b _ ih => cases b <;> simp [boolDigit, parseFlags, parseFlagChars, ih]
theorem isCleanToken_flagTokens (bs : List Bool) : (bs.map boolDigit).all isCleanToken = true := by
  have hc0 : isCleanToken "0" = true := by decide
  have hc1 : isCleanToken "1" = true := by decide
  induction bs with | nil => rfl | cons b _ ih => cases b <;> simp [boolDigit, hc0, hc1, ih]

def parseBitChar : Char → Option Bool | '0' => some false | '1' => some true | _ => none
def parseBitsChars : List Char → Option (List Bool) | [] => some [] | c :: cs => parseBitChar c >>= fun b => parseBitsChars cs >>= fun bs => some (b :: bs)

theorem bits_toList (bs : List Bool) : (String.intercalate "" (bs.map boolDigit)).toList = bs.map fun b => if b then '1' else '0' := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> rfl
    | cons b2 bs2 =>
      have hstep : (String.intercalate "" ((b :: b2 :: bs2).map boolDigit)).toList = (boolDigit b).toList ++ (String.intercalate "" ((b2 :: bs2).map boolDigit)).toList := by
        simp only [List.map_cons, String.toList_intercalate, List.intercalate, List.intersperse, List.flatten_cons]; rfl
      rw [hstep, ih]; cases b <;> rfl

theorem parseBitsChars_bits (bs : List Bool) : parseBitsChars (String.intercalate "" (bs.map boolDigit)).toList = some bs := by
  rw [bits_toList]; induction bs with | nil => rfl | cons b bs ih => cases b <;> simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, parseBitsChars, parseBitChar, some_bind, ih]

end Proofseam.KCheck.JsonCodec
