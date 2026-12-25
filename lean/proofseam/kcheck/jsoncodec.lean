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

theorem jsonQuote_no_control_nonvacuous : ∃ s : String, ∃ ch : Char, ch ∈ (jsonQuote s).toList :=
  ⟨"", '"', by decide⟩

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
    by_cases h8 : c.toNat = 8
    · exact Or.inr (Or.inr (Or.inl ⟨h8, by rw [h8]; rfl⟩))
    · by_cases h9 : c.toNat = 9
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, by rw [h9]; rfl⟩)))
      · by_cases h10 : c.toNat = 10
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h10, by rw [h10]; rfl⟩))))
        · by_cases h12 : c.toNat = 12
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, by rw [h12]; rfl⟩)))))
          · by_cases h13 : c.toNat = 13
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13, by rw [h13]; rfl⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hctrl, by simp only [quoteControlTail, h8, h9, h10, h12, h13, ↓reduceIte]⟩))))))

theorem jsonQuote_inj {a b : String} (h : jsonQuote a = jsonQuote b) : a = b := by
  have h1 := jsonUnquote_jsonQuote a; rw [h, jsonUnquote_jsonQuote] at h1; exact Option.some.inj h1.symm

theorem quoteChars_inj {xs ys : List Char} (h : quoteChars xs = quoteChars ys) : xs = ys := by
  have hs := jsonQuote_inj (show jsonQuote (String.ofList xs) = jsonQuote (String.ofList ys) by unfold jsonQuote; simp only [String.toList_ofList, h])
  simpa only [String.toList_ofList] using congrArg String.toList hs

def jsonTaggedRow (domain verdict tag : String) (tokens : List String) : String :=
  "[" ++ jsonQuote domain ++ "," ++ jsonQuote verdict ++ "," ++ jsonQuote tag ++ "," ++ jsonQuote (String.intercalate " " tokens) ++ "]"

def jsonBoolRow (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[" ++ jsonQuote domain ++ "," ++ toString verdict ++ "," ++ jsonQuote (String.intercalate " " tokens) ++ "]"

def takeUntilChar (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none | c :: cs => if c = sep then some ([], cs) else (takeUntilChar sep cs).map fun (p, r) => (c :: p, r)

def splitSpaceNonEmpty : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c = ' ' then [] :: splitSpaceNonEmpty cs else match splitSpaceNonEmpty cs with | [] => [[c]] | w :: ws => (c :: w) :: ws

def splitSpaceChars : List Char → List (List Char) | [] => [] | c :: cs => splitSpaceNonEmpty (c :: cs)
def parseBoolChars : List Char → Option Bool | ['t', 'r', 'u', 'e'] => some true | ['f', 'a', 'l', 's', 'e'] => some false | _ => none

def decodeBoolRowChars : List Char → Option (List Char × Bool × List (List Char))
  | '[' :: r0 =>
    parseJsonStringChars r0 >>= fun (domChars, r1) => match r1 with
      | ',' :: r2 => takeUntilChar ',' r2 >>= fun (verChars, r3) => parseBoolChars verChars >>= fun verdict =>
          parseJsonStringChars r3 >>= fun (payChars, r4) => if r4 = [']'] then some (domChars, verdict, splitSpaceChars payChars) else none
      | _ => none
  | _ => none

def decodeTaggedRowChars : List Char → Option (List Char × List Char × List Char × List (List Char))
  | '[' :: r0 =>
    parseJsonStringChars r0 >>= fun (domChars, r1) => match r1 with
      | ',' :: r2 => parseJsonStringChars r2 >>= fun (verChars, r3) => match r3 with
        | ',' :: r4 => parseJsonStringChars r4 >>= fun (tagChars, r5) => match r5 with
          | ',' :: r6 => parseJsonStringChars r6 >>= fun (payChars, r7) => if r7 = [']'] then some (domChars, verChars, tagChars, splitSpaceChars payChars) else none
          | _ => none
        | _ => none
      | _ => none
  | _ => none

def isCleanToken (s : String) : Bool := !s.toList.isEmpty && s.toList.all (fun c => c != ' ')

theorem isCleanToken_spec (t : String) (h : isCleanToken t = true) : t.toList ≠ [] ∧ ∀ c ∈ t.toList, c ≠ ' ' := by
  simp only [isCleanToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, bne_iff_ne] at h; exact h

theorem list_append_ne_of_zip_ne :
    ∀ (xs ys a b : List Char), (xs.zip ys).any (fun p => p.1 != p.2) = true → xs ++ a ≠ ys ++ b
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro heq; injection heq with hxy hrest
    exact h.elim (fun hne => hne hxy) (fun htail => list_append_ne_of_zip_ne xs ys a b htail hrest)

theorem jsonTaggedRow_ne_of_verdict_prefix (d v1 v2 t1 t2 : String) (p1 p2 : List String)
    (hne : ((("[" ++ jsonQuote d ++ "," ++ jsonQuote v1 ++ ",").toList).zip
      (("[" ++ jsonQuote d ++ "," ++ jsonQuote v2 ++ ",").toList)).any (fun p => p.1 != p.2) = true) :
    jsonTaggedRow d v1 t1 p1 ≠ jsonTaggedRow d v2 t2 p2 := by
  intro h; unfold jsonTaggedRow at h
  let pfx1 := "[" ++ jsonQuote d ++ "," ++ jsonQuote v1 ++ ","; let pfx2 := "[" ++ jsonQuote d ++ "," ++ jsonQuote v2 ++ ","
  let sfx1 := jsonQuote t1 ++ "," ++ jsonQuote (String.intercalate " " p1) ++ "]"; let sfx2 := jsonQuote t2 ++ "," ++ jsonQuote (String.intercalate " " p2) ++ "]"
  have hstr : pfx1 ++ sfx1 = pfx2 ++ sfx2 := by simp only [pfx1, pfx2, sfx1, sfx2, String.append_assoc] at h ⊢; exact h
  have hlist : pfx1.toList ++ sfx1.toList = pfx2.toList ++ sfx2.toList := by rw [← String.toList_append, ← String.toList_append]; exact congrArg String.toList hstr
  exact list_append_ne_of_zip_ne pfx1.toList pfx2.toList sfx1.toList sfx2.toList hne hlist

theorem jsonTaggedRow_ne_of_verdict_prefix_nonvacuous : ∃ d v1 v2 : String,
    ((("[" ++ jsonQuote d ++ "," ++ jsonQuote v1 ++ ",").toList).zip
      (("[" ++ jsonQuote d ++ "," ++ jsonQuote v2 ++ ",").toList)).any (fun p => p.1 != p.2) = true :=
  ⟨"", "a", "b", by decide⟩

theorem jsonTaggedRow_payload_inj {d v t : String} {p1 p2 : List String}
    (h : jsonTaggedRow d v t p1 = jsonTaggedRow d v t p2) : String.intercalate " " p1 = String.intercalate " " p2 := by
  unfold jsonTaggedRow at h; have hl := congrArg String.toList h; simp only [String.toList_append] at hl
  exact jsonQuote_inj (String.ext_iff.mpr (List.append_cancel_left (List.append_cancel_right hl)))

theorem takeUntilChar_append (sep : Char) (pfx rest : List Char) (h : sep ∉ pfx) : takeUntilChar sep (pfx ++ sep :: rest) = some (pfx, rest) := by
  induction pfx with
  | nil => simp [takeUntilChar]
  | cons c cs ih => have hne : c ≠ sep := fun heq => h (heq ▸ List.mem_cons_self); simp [takeUntilChar, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_clean (w : List Char) (h : ' ' ∉ w) : splitSpaceNonEmpty w = [w] := by
  induction w with
  | nil => rfl
  | cons c cs ih => have hne : c ≠ ' ' := fun heq => h (heq ▸ List.mem_cons_self); simp [splitSpaceNonEmpty, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_append_space (w rest : List Char) (h : ' ' ∉ w) : splitSpaceNonEmpty (w ++ ' ' :: rest) = w :: splitSpaceNonEmpty rest := by
  induction w with
  | nil => simp [splitSpaceNonEmpty]
  | cons c cs ih => have hne : c ≠ ' ' := fun heq => h (heq ▸ List.mem_cons_self); simp [splitSpaceNonEmpty, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_intercalate_cons (w : List Char) (ws : List (List Char)) (hclean : ∀ u ∈ w :: ws, ' ' ∉ u) :
    splitSpaceNonEmpty ([' '].intercalate (w :: ws)) = w :: ws := by
  induction ws generalizing w with
  | nil => simpa [List.intercalate] using splitSpaceNonEmpty_clean w (hclean w List.mem_cons_self)
  | cons w2 ws ih =>
    have hinter : [' '].intercalate (w :: w2 :: ws) = w ++ ' ' :: [' '].intercalate (w2 :: ws) := by simp [List.intercalate, List.intersperse]
    rw [hinter, splitSpaceNonEmpty_append_space w _ (hclean w List.mem_cons_self), ih w2 (fun u hu => hclean u (List.mem_cons_of_mem w hu))]

theorem splitSpaceChars_intercalate (ws : List (List Char)) (hnonempty : ∀ w ∈ ws, w ≠ []) (hclean : ∀ w ∈ ws, ' ' ∉ w) :
    splitSpaceChars ([' '].intercalate ws) = ws := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    cases hw : w with
    | nil => exact absurd hw (hnonempty w List.mem_cons_self)
    | cons c cs =>
      have hhead : ∃ c' cs', [' '].intercalate ((c :: cs) :: ws) = c' :: cs' := by
        cases ws with
        | nil => exact ⟨c, cs, by simp [List.intercalate]⟩
        | cons w2 ws2 => exact ⟨c, cs ++ ' ' :: [' '].intercalate (w2 :: ws2), by simp [List.intercalate, List.intersperse]⟩
      obtain ⟨c', cs', hcons⟩ := hhead; rw [hcons]; dsimp [splitSpaceChars]; rw [← hcons]
      exact splitSpaceNonEmpty_intercalate_cons (c :: cs) ws (by simpa [hw] using hclean)

private theorem splitSpaceChars_tokens (tokens : List String) (htoks : tokens.all isCleanToken = true) :
    splitSpaceChars (String.intercalate " " tokens).toList = tokens.map String.toList := by
  have ht : ∀ t ∈ tokens, t.toList ≠ [] ∧ ∀ c ∈ t.toList, c ≠ ' ' := fun t hm => isCleanToken_spec t (List.all_eq_true.mp htoks t hm)
  rw [String.toList_intercalate]
  exact splitSpaceChars_intercalate _
    (fun w hw => by obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hw; exact (ht t hm).1)
    (fun w hw => by obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hw; exact fun hsp => (ht t hm).2 ' ' hsp rfl)

theorem decodeBoolRowChars_jsonBoolRow (domain : String) (verdict : Bool) (tokens : List String) (htoks : tokens.all isCleanToken = true) :
    decodeBoolRowChars (jsonBoolRow domain verdict tokens).toList = some (domain.toList, verdict, tokens.map String.toList) := by
  unfold decodeBoolRowChars jsonBoolRow
  have hlist : ("[" ++ jsonQuote domain ++ "," ++ toString verdict ++ "," ++ jsonQuote (String.intercalate " " tokens) ++ "]").toList =
      '[' :: ((jsonQuote domain).toList ++ ',' :: ((toString verdict).toList ++ ',' :: ((jsonQuote (String.intercalate " " tokens)).toList ++ [']']))) := by
    simp only [String.toList_append, List.append_assoc, show ("[").toList = ['['] from rfl, show (",").toList = [','] from rfl, show ("]").toList = [']'] from rfl, List.cons_append, List.nil_append]
  have hvc : ',' ∉ (toString verdict).toList := by cases verdict <;> decide
  have hvp : parseBoolChars (toString verdict).toList = some verdict := by cases verdict <;> rfl
  rw [hlist]; dsimp only
  simp only [parseJsonStringChars_jsonQuote, takeUntilChar_append ',' (toString verdict).toList _ hvc, hvp, splitSpaceChars_tokens tokens htoks, some_bind, ↓reduceIte]

theorem decodeTaggedRowChars_jsonTaggedRow (domain verdict tag : String) (tokens : List String) (htoks : tokens.all isCleanToken = true) :
    decodeTaggedRowChars (jsonTaggedRow domain verdict tag tokens).toList = some (domain.toList, verdict.toList, tag.toList, tokens.map String.toList) := by
  unfold decodeTaggedRowChars jsonTaggedRow
  have hlist : ("[" ++ jsonQuote domain ++ "," ++ jsonQuote verdict ++ "," ++ jsonQuote tag ++ "," ++ jsonQuote (String.intercalate " " tokens) ++ "]").toList =
      '[' :: ((jsonQuote domain).toList ++ ',' :: ((jsonQuote verdict).toList ++ ',' :: ((jsonQuote tag).toList ++ ',' :: ((jsonQuote (String.intercalate " " tokens)).toList ++ [']'])))) := by
    simp only [String.toList_append, List.append_assoc, show ("[").toList = ['['] from rfl, show (",").toList = [','] from rfl, show ("]").toList = [']'] from rfl, List.cons_append, List.nil_append]
  rw [hlist]; dsimp only; simp only [parseJsonStringChars_jsonQuote, splitSpaceChars_tokens tokens htoks, some_bind, ↓reduceIte]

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

private theorem bits_all_clean (bs : List Bool) : (bs.map fun x => if x then '1' else '0').all (fun c => c != ' ') = true := by
  induction bs with | nil => rfl | cons x _ ih => cases x <;> exact ih

theorem isCleanToken_bits (bs : List Bool) (hne : bs ≠ []) : isCleanToken (String.intercalate "" (bs.map boolDigit)) = true := by
  rw [isCleanToken, bits_toList]; cases bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have h1 : ((if b then '1' else '0') != ' ') = true := by cases b <;> decide
    simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, List.all_cons, h1, bits_all_clean bs, Bool.and_self]

end Proofseam.KCheck.JsonCodec
