namespace Proofseam.KCheck.JsonCodec
def isControlChar (c : Char) : Bool := c.toNat < 32

def hexDigitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def parseHexDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48) else if 97 ≤ n ∧ n ≤ 102 then some (n - 87) else if 65 ≤ n ∧ n ≤ 70 then some (n - 55) else none

def quoteControlTail (n : Nat) : List Char :=
  if n = 8 then ['b'] else if n = 9 then ['t'] else if n = 10 then ['n'] else if n = 12 then ['f'] else if n = 13 then ['r']
  else ['u', '0', '0', hexDigitChar (n / 16), hexDigitChar (n % 16)]

def quoteChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else if c.toNat < 32 then '\\' :: quoteControlTail c.toNat else [c]

def quoteChars : List Char → List Char | [] => [] | c :: cs => quoteChar c ++ quoteChars cs
def jsonQuote (s : String) : String := "\"" ++ String.ofList (quoteChars s.toList) ++ "\""

def decodeEscape : List Char → Option (Char × List Char)
  | [] => none
  | c :: r =>
    if c = '"' then some ('"', r) else if c = '\\' then some ('\\', r) else if c = '/' then some ('/', r)
    else if c = 'b' then some (Char.ofNat 8, r) else if c = 't' then some (Char.ofNat 9, r)
    else if c = 'n' then some (Char.ofNat 10, r) else if c = 'f' then some (Char.ofNat 12, r) else if c = 'r' then some (Char.ofNat 13, r)
    else if c = 'u' then
      match r with
      | h3 :: h2 :: h1 :: h0 :: r' =>
        parseHexDigit h3 >>= fun d3 => parseHexDigit h2 >>= fun d2 => parseHexDigit h1 >>= fun d1 => parseHexDigit h0 >>= fun d0 =>
          let code := d3 * 4096 + d2 * 256 + d1 * 16 + d0
          if code < 0xd800 ∨ 0xe000 ≤ code then some (Char.ofNat code, r') else none
      | _ => none
    else none

def parseJsonStringBodyFuel : Nat → List Char → Option (List Char × List Char)
  | 0, _ | _ + 1, [] => none
  | fuel + 1, c :: r =>
    if c = '"' then some ([], r)
    else if c = '\\' then decodeEscape r >>= fun (ch, r') => (parseJsonStringBodyFuel fuel r').map fun (cs, t) => (ch :: cs, t)
    else if c.toNat < 32 then none
    else (parseJsonStringBodyFuel fuel r).map fun (cs, t) => (c :: cs, t)

def parseJsonStringBody (cs : List Char) : Option (List Char × List Char) := parseJsonStringBodyFuel cs.length cs
def parseJsonStringChars : List Char → Option (List Char × List Char) | '"' :: r => parseJsonStringBody r | _ => none
def jsonUnquote (s : String) : Option String := match parseJsonStringChars s.toList with | some (cs, []) => some (String.ofList cs) | _ => none

theorem some_bind {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
theorem optionBind_eq {α β : Type} {o : Option α} {x : α} {f : α → Option β} {y : Option β} (h : o = some x) (hf : f x = y) : (o >>= f) = y := by rw [h]; exact hf

theorem hexDigitChar_ge_32 (k : Nat) (hk : k < 16) : 32 ≤ (hexDigitChar k).toNat := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem parseHexDigit_hexDigitChar (k : Nat) (hk : k < 16) : parseHexDigit (hexDigitChar k) = some k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem quoteControlTail_no_control (n : Nat) (hn : n < 32) (ch : Char) (h : ch ∈ quoteControlTail n) : 32 ≤ ch.toNat := by
  unfold quoteControlTail at h
  repeat first
    | (split at h; · simp only [List.mem_singleton] at h; subst h; decide)
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl
       · decide
       · decide
       · decide
       · exact hexDigitChar_ge_32 (n / 16) (by omega)
       · exact hexDigitChar_ge_32 (n % 16) (by omega))

theorem quoteChar_no_control (c ch : Char) (h : ch ∈ quoteChar c) : 32 ≤ ch.toNat := by
  unfold quoteChar at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
    · split at h
      · rename_i hlt; cases List.mem_cons.mp h with | inl heq => subst heq; decide | inr htail => exact quoteControlTail_no_control c.toNat hlt ch htail
      · rename_i hge; simp only [List.mem_singleton] at h; subst h; omega

theorem quoteChars_no_control (cs : List Char) : ∀ ch ∈ quoteChars cs, 32 ≤ ch.toNat := by
  induction cs with
  | nil => intro ch h; cases h
  | cons c cs ih => intro ch h; simp only [quoteChars, List.mem_append] at h; exact h.elim (quoteChar_no_control c ch) (ih ch)

theorem jsonQuote_no_control (s : String) : ∀ ch ∈ (jsonQuote s).toList, 32 ≤ ch.toNat := by
  intro ch h; unfold jsonQuote at h; simp only [String.toList_append, String.toList_ofList, List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · simp only [show ("\"").toList = ['"'] from rfl, List.mem_singleton] at h1; subst h1; decide
  · exact quoteChars_no_control s.toList ch h2
  · simp only [show ("\"").toList = ['"'] from rfl, List.mem_singleton] at h3; subst h3; decide

theorem jsonQuote_no_control_bool (s : String) : (jsonQuote s).toList.all (fun ch => !isControlChar ch) = true := by
  rw [List.all_eq_true]; intro ch hch; have hge := jsonQuote_no_control s ch hch
  simp only [isControlChar, Bool.not_eq_true', decide_eq_false_iff_not]; omega

theorem quoteChar_clean (c : Char) (hq : c ≠ '"') (hbs : c ≠ '\\') (hctrl : 32 ≤ c.toNat) : quoteChar c = [c] := by
  have hlt : ¬ (c.toNat < 32) := by omega
  simp only [quoteChar, hq, hbs, hlt, ↓reduceIte]

theorem quoteChars_clean (cs : List Char) (h : ∀ c ∈ cs, c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat) : quoteChars cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    simp only [quoteChars, quoteChar_clean c hc.1 hc.2.1 hc.2.2, List.singleton_append, ih (fun x hx => h x (List.mem_cons_of_mem c hx))]

theorem jsonQuote_clean (s : String) (h : ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat) : jsonQuote s = "\"" ++ s ++ "\"" := by
  apply String.ext; unfold jsonQuote; simp only [String.toList_append, String.toList_ofList, quoteChars_clean s.toList h]

private theorem quoteChar_length_pos (c : Char) : 1 ≤ (quoteChar c).length := by
  unfold quoteChar; repeat (first | (split; · simp) | simp)

private theorem quoteChars_length_ge (cs : List Char) : cs.length ≤ (quoteChars cs).length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih => simp only [quoteChars, List.length_append, List.length_cons]; have hc := quoteChar_length_pos c; omega

theorem parseJsonStringBody_rejects_control (c : Char) (rest : List Char) (hc : c.toNat < 32) : parseJsonStringBody (c :: rest) = none := by
  have hq : c ≠ '"' := fun heq => by subst heq; exact absurd hc (by decide)
  have hbs : c ≠ '\\' := fun heq => by subst heq; exact absurd hc (by decide)
  unfold parseJsonStringBody; simp only [List.length_cons, parseJsonStringBodyFuel, hq, hbs, hc, ↓reduceIte]

private theorem char_toNat_ofNat_lt_32 (n : Nat) (hn : n < 32) : (Char.ofNat n).toNat = n := by
  have hvalid : n.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.ofNatAux, Char.toNat]; rfl

private theorem decodeEscape_quoteControlTail (c : Char) (hctrl : c.toNat < 32) (rest : List Char) :
    decodeEscape (quoteControlTail c.toNat ++ rest) = some (c, rest) := by
  have hcof : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  by_cases h8 : c.toNat = 8
  · rw [h8, ← (show Char.ofNat 8 = c from h8 ▸ hcof)]; rfl
  · by_cases h9 : c.toNat = 9
    · rw [h9, ← (show Char.ofNat 9 = c from h9 ▸ hcof)]; rfl
    · by_cases h10 : c.toNat = 10
      · rw [h10, ← (show Char.ofNat 10 = c from h10 ▸ hcof)]; rfl
      · by_cases h12 : c.toNat = 12
        · rw [h12, ← (show Char.ofNat 12 = c from h12 ▸ hcof)]; rfl
        · by_cases h13 : c.toNat = 13
          · rw [h13, ← (show Char.ofNat 13 = c from h13 ▸ hcof)]; rfl
          · unfold quoteControlTail; simp only [h8, h9, h10, h12, h13, ↓reduceIte, List.cons_append, List.nil_append]
            have hhi := parseHexDigit_hexDigitChar (c.toNat / 16) (by omega)
            have hlo := parseHexDigit_hexDigitChar (c.toNat % 16) (by omega)
            have hcode : 0 * 4096 + 0 * 256 + c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
            have hvalid : c.toNat < 0xd800 ∨ 0xe000 ≤ c.toNat := Or.inl (by omega)
            have hdec : decodeEscape ('u' :: '0' :: '0' :: hexDigitChar (c.toNat / 16) :: hexDigitChar (c.toNat % 16) :: rest) =
                (parseHexDigit '0' >>= fun d3 => parseHexDigit '0' >>= fun d2 =>
                 parseHexDigit (hexDigitChar (c.toNat / 16)) >>= fun d1 => parseHexDigit (hexDigitChar (c.toNat % 16)) >>= fun d0 =>
                   let code := d3 * 4096 + d2 * 256 + d1 * 16 + d0
                   if code < 0xd800 ∨ 0xe000 ≤ code then some (Char.ofNat code, rest) else none) := rfl
            rw [hdec, show parseHexDigit '0' = some 0 from rfl, some_bind, some_bind, hhi, some_bind, hlo, some_bind]
            dsimp only; simp only [hcode, hvalid, ↓reduceIte, hcof]

theorem parseJsonStringBodyFuel_quoteChar (fuel : Nat) (c : Char) (rest : List Char) :
    parseJsonStringBodyFuel (fuel + 1) (quoteChar c ++ rest) = (parseJsonStringBodyFuel fuel rest).map fun (cs, t) => (c :: cs, t) := by
  unfold quoteChar
  by_cases hq : c = '"'
  · subst hq; rfl
  · by_cases hbs : c = '\\'
    · subst hbs; rfl
    · by_cases hctrl : c.toNat < 32
      · simp only [hq, hbs, hctrl, ↓reduceIte, List.cons_append, parseJsonStringBodyFuel, show ('\\' = '"') = False by decide, decodeEscape_quoteControlTail c hctrl rest, some_bind]
      · simp only [hq, hbs, hctrl, ↓reduceIte, List.singleton_append, parseJsonStringBodyFuel]

theorem parseJsonStringBodyFuel_quoteChars (xs rest : List Char) :
    ∀ fuel, xs.length < fuel → parseJsonStringBodyFuel fuel (quoteChars xs ++ '"' :: rest) = some (xs, rest) := by
  induction xs with
  | nil => intro fuel hfuel; cases fuel with | zero => omega | succ k => simp [quoteChars, parseJsonStringBodyFuel]
  | cons c cs ih =>
    intro fuel hfuel; cases fuel with
    | zero => omega
    | succ k => simp only [List.length_cons] at hfuel; simp only [quoteChars, List.append_assoc, parseJsonStringBodyFuel_quoteChar, ih k (by omega), Option.map_some]

theorem parseJsonStringBody_quoteChars (xs rest : List Char) : parseJsonStringBody (quoteChars xs ++ '"' :: rest) = some (xs, rest) := by
  unfold parseJsonStringBody; apply parseJsonStringBodyFuel_quoteChars
  have hge := quoteChars_length_ge xs; simp only [List.length_append, List.length_cons]; omega

theorem parseJsonStringChars_jsonQuote (s : String) (rest : List Char) : parseJsonStringChars ((jsonQuote s).toList ++ rest) = some (s.toList, rest) := by
  unfold jsonQuote
  have hlist : ("\"" ++ String.ofList (quoteChars s.toList) ++ "\"").toList ++ rest = '"' :: (quoteChars s.toList ++ '"' :: rest) := by
    simp only [String.toList_append, String.toList_ofList, List.append_assoc]; rfl
  rw [hlist]; exact parseJsonStringBody_quoteChars s.toList rest

theorem jsonUnquote_jsonQuote (s : String) : jsonUnquote (jsonQuote s) = some s := by
  unfold jsonUnquote; have h := parseJsonStringChars_jsonQuote s []; rw [List.append_nil] at h; rw [h]; simp [String.ofList_toList]

theorem quoteChar_control_starts_backslash (n : Nat) (hn : n < 32) : ∃ r, quoteChar (Char.ofNat n) = '\\' :: r := by
  have htn : (Char.ofNat n).toNat = n := char_toNat_ofNat_lt_32 n hn
  have hq : Char.ofNat n ≠ '"' := fun h => by have h1 := congrArg Char.toNat h; have h2 : ('"').toNat = 34 := rfl; rw [htn, h2] at h1; omega
  have hbs : Char.ofNat n ≠ '\\' := fun h => by have h1 := congrArg Char.toNat h; have h2 : ('\\').toNat = 92 := rfl; rw [htn, h2] at h1; omega
  exact ⟨quoteControlTail n, by simp only [quoteChar, hq, hbs, htn, hn, ↓reduceIte]⟩

theorem quoteChar_control_roundtrip (n : Nat) (hn : n < 32) :
    jsonUnquote (jsonQuote (String.singleton (Char.ofNat n))) = some (String.singleton (Char.ofNat n)) ∧
    (∀ ch ∈ (jsonQuote (String.singleton (Char.ofNat n))).toList, 32 ≤ ch.toNat) ∧
    (∃ r, quoteChar (Char.ofNat n) = '\\' :: r) :=
  ⟨jsonUnquote_jsonQuote _, jsonQuote_no_control _, quoteChar_control_starts_backslash n hn⟩

theorem quoteChar_control_roundtrip_nonvacuous :
    ∃ n : Nat, n < 32 ∧ ∃ ch, ch ∈ (jsonQuote (String.singleton (Char.ofNat n))).toList :=
  ⟨0, by decide, '"', by decide⟩

theorem quoteChar_rfc8259_escape (c : Char) (h : c = '"' ∨ c = '\\' ∨ c.toNat < 32) (rest : List Char) :
    ∃ tail, quoteChar c = '\\' :: tail ∧ decodeEscape (tail ++ rest) = some (c, rest) ∧
      (∀ ch ∈ tail, 32 ≤ ch.toNat) ∧
      ((c = '"' ∧ tail = ['"']) ∨ (c = '\\' ∧ tail = ['\\']) ∨
       (c.toNat = 8 ∧ tail = ['b']) ∨ (c.toNat = 9 ∧ tail = ['t']) ∨ (c.toNat = 10 ∧ tail = ['n']) ∨
       (c.toNat = 12 ∧ tail = ['f']) ∨ (c.toNat = 13 ∧ tail = ['r']) ∨
       (c.toNat < 32 ∧ tail = ['u', '0', '0', hexDigitChar (c.toNat / 16), hexDigitChar (c.toNat % 16)])) := by
  rcases h with rfl | rfl | hctrl
  · exact ⟨['"'], rfl, rfl, fun ch hch => by simp only [List.mem_singleton] at hch; subst hch; decide, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨['\\'], rfl, rfl, fun ch hch => by simp only [List.mem_singleton] at hch; subst hch; decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · have hq : c ≠ '"' := fun heq => by subst heq; exact absurd hctrl (by decide)
    have hbs : c ≠ '\\' := fun heq => by subst heq; exact absurd hctrl (by decide)
    refine ⟨quoteControlTail c.toNat, by simp only [quoteChar, hq, hbs, hctrl, ↓reduceIte], decodeEscape_quoteControlTail c hctrl rest, quoteControlTail_no_control c.toNat hctrl, ?_⟩
    unfold quoteControlTail
    repeat' split
    all_goals simp_all

theorem jsonQuote_inj {a b : String} (h : jsonQuote a = jsonQuote b) : a = b := by
  have h1 := jsonUnquote_jsonQuote a; rw [h, jsonUnquote_jsonQuote] at h1; exact Option.some.inj h1.symm

theorem quoteChars_inj {xs ys : List Char} (h : quoteChars xs = quoteChars ys) : xs = ys := by
  have hs := jsonQuote_inj (show jsonQuote (String.ofList xs) = jsonQuote (String.ofList ys) by unfold jsonQuote; simp only [String.toList_ofList, h])
  simpa only [String.toList_ofList] using congrArg String.toList hs

end Proofseam.KCheck.JsonCodec
