import proofseam.kcheck.jsoncodec.string

namespace Proofseam.KCheck.JsonCodec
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
  ⟨"", "t", "f", by decide⟩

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

end Proofseam.KCheck.JsonCodec
