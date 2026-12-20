import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

namespace Proofseam.Wire
open Lean

inductive TaggedValue where
  | none
  | bool (value : Bool)
  | int (value : Int)
  | str (value : String)
  | bytes (value : String)
  | list (value : List TaggedValue)
  | tuple (value : List TaggedValue)
  | struct (value : List (String × TaggedValue))
  | enum (value : String)

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

def parseNatDigits (ds : List Char) : Option Int :=
  match ds with
  | [] => none
  | '0' :: _ :: _ => none
  | _ =>
    let rec go (acc : Int) : List Char → Option Int
      | [] => some acc
      | c :: cs => match digit c with
        | some d => go (10 * acc + d) cs
        | none => none
    go 0 ds

def parseIntText (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | '-' :: ds => match ds with
    | [] => none
    | '0' :: _ => none
    | _ => (fun n => -n) <$> parseNatDigits ds
  | ds => parseNatDigits ds

def hexChar (c : Char) : Bool :=
  ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')

def hexText (s : String) : Bool :=
  s.length % 2 = 0 ∧ s.toList.all hexChar

def nonEmpty (label s : String) : Except String String :=
  if s.isEmpty then throw s!"empty {label}" else return s

mutual
def encodeValue : TaggedValue → Json
  | .none => Json.mkObj [("_tag", "none")]
  | .bool v => Json.mkObj [("_tag", "bool"), ("value", v)]
  | .int v => Json.mkObj [("_tag", "int"), ("value", toString v)]
  | .str v => Json.mkObj [("_tag", "str"), ("value", v)]
  | .bytes v => Json.mkObj [("_tag", "bytes"), ("value", v)]
  | .list xs => Json.mkObj [("_tag", "list"), ("value", Json.arr (encodeList xs).toArray)]
  | .tuple xs => Json.mkObj [("_tag", "tuple"), ("value", Json.arr (encodeList xs).toArray)]
  | .struct xs => Json.mkObj [("_tag", "struct"), ("value", Json.mkObj (encodeFields xs))]
  | .enum v => Json.mkObj [("_tag", "enum"), ("value", v)]
def encodeList : List TaggedValue → List Json
  | [] => []
  | x :: xs => encodeValue x :: encodeList xs
def encodeFields : List (String × TaggedValue) → List (String × Json)
  | [] => []
  | (k, v) :: xs => (k, encodeValue v) :: encodeFields xs
end

def objFields : Json → Except String (List (String × Json))
  | .obj kvs => return (kvs.foldl (fun acc k v => (k, v) :: acc) []).reverse
  | _ => throw "object expected"

mutual
def decodeValueFuel : Nat → Json → Except String TaggedValue
  | 0, _ => throw "depth"
  | fuel + 1, j => do
    let tag ← (← j.getObjVal? "_tag").getStr?
    match tag with
    | "none" => return .none
    | "bool" => return .bool (← (← j.getObjVal? "value").getBool?)
    | "int" =>
      let s ← (← j.getObjVal? "value").getStr?
      match parseIntText s with
      | some n => return .int n
      | none => throw "noncanonical int"
    | "str" => return .str (← (← j.getObjVal? "value").getStr?)
    | "bytes" =>
      let s ← (← j.getObjVal? "value").getStr?
      if hexText s then return .bytes s else throw "noncanonical bytes"
    | "list" => return .list (← decodeListFuel fuel (← (← j.getObjVal? "value").getArr?).toList)
    | "tuple" => return .tuple (← decodeListFuel fuel (← (← j.getObjVal? "value").getArr?).toList)
    | "struct" => return .struct (← decodeFieldsFuel fuel (← objFields (← j.getObjVal? "value")))
    | "enum" =>
      let s ← (← j.getObjVal? "value").getStr?
      return .enum (← nonEmpty "enum" s)
    | _ => throw "unknown tag"
def decodeListFuel : Nat → List Json → Except String (List TaggedValue)
  | _, [] => return []
  | fuel, x :: xs => return (← decodeValueFuel fuel x) :: (← decodeListFuel fuel xs)
def decodeFieldsFuel : Nat → List (String × Json) → Except String (List (String × TaggedValue))
  | _, [] => return []
  | fuel, (k, x) :: xs =>
    if k.isEmpty then throw "empty struct key" else return (k, ← decodeValueFuel fuel x) :: (← decodeFieldsFuel fuel xs)
end

def decodeValue (j : Json) : Except String TaggedValue :=
  decodeValueFuel 1024 j

inductive WorkerRequest where
  | echo (value : TaggedValue)
  | eval (input : TaggedValue)
  | checkQ (input output : TaggedValue)

inductive WorkerReply where
  | ok (value : TaggedValue)
  | err (code message : String)

def encodeRequest : WorkerRequest → Json
  | .echo value => Json.mkObj [("_tag", "echo"), ("value", encodeValue value)]
  | .eval input => Json.mkObj [("_tag", "eval"), ("input", encodeValue input)]
  | .checkQ input output => Json.mkObj [("_tag", "check_q"), ("input", encodeValue input), ("output", encodeValue output)]

def decodeRequest (j : Json) : Except String WorkerRequest := do
  match ← (← j.getObjVal? "_tag").getStr? with
  | "echo" => return .echo (← decodeValue (← j.getObjVal? "value"))
  | "eval" => return .eval (← decodeValue (← j.getObjVal? "input"))
  | "check_q" => return .checkQ (← decodeValue (← j.getObjVal? "input")) (← decodeValue (← j.getObjVal? "output"))
  | _ => throw "unknown request"

def encodeReply : WorkerReply → Json
  | .ok value => Json.mkObj [("_tag", "ok"), ("value", encodeValue value)]
  | .err code message => Json.mkObj [("_tag", "err"), ("code", code), ("message", message)]

def decodeReply (j : Json) : Except String WorkerReply := do
  match ← (← j.getObjVal? "_tag").getStr? with
  | "ok" => return .ok (← decodeValue (← j.getObjVal? "value"))
  | "err" =>
    return .err (← nonEmpty "code" (← (← j.getObjVal? "code").getStr?)) (← nonEmpty "message" (← (← j.getObjVal? "message").getStr?))
  | _ => throw "unknown reply"

def replyJson (eval : TaggedValue → WorkerReply) (line : String) : Json :=
  match Json.parse line with
  | .error message => encodeReply (.err "protocol_error" message)
  | .ok json =>
    match decodeRequest json with
    | .error message => encodeReply (.err "protocol_error" message)
    | .ok (.echo value) => encodeReply (.ok value)
    | .ok (.eval input) => encodeReply (eval input)
    | .ok (.checkQ _ _) => encodeReply (.err "unsupported" "check_q")

def chomp (line : String) : String :=
  let line := if line.back == '\n' then line.dropEnd 1 |>.copy else line
  if line.back == '\r' then line.dropEnd 1 |>.copy else line

def serveJsonl (eval : TaggedValue → WorkerReply) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeatM (fun (_ : Unit) => do
    let line ← input.getLine
    if line.isEmpty then
      return .inr ()
    else
      output.putStrLn (replyJson eval (chomp line)).compress
      output.flush
      return .inl ()) ()

theorem parseIntText_neg_zero : parseIntText "-0" = none := by decide

theorem parseIntText_leading_zero (cs : List Char) (h : cs ≠ []) :
    parseIntText (String.ofList ('0' :: cs)) = none := by
  rw [parseIntText, String.toList_ofList]
  cases cs with
  | nil => contradiction
  | cons => rfl

theorem parseIntText_neg_leading_zero (cs : List Char) :
    parseIntText (String.ofList ('-' :: '0' :: cs)) = none := by
  rw [parseIntText, String.toList_ofList]
  rfl

private theorem digit_decimal (d : Nat) (hd : d < 10) :
    digit d.digitChar = some d ∧ d.digitChar ≠ '-' := by
  exact (by decide : ∀ i : Fin 10, digit i.val.digitChar = some i.val ∧
    i.val.digitChar ≠ '-') ⟨d, hd⟩

private theorem read_decimal (n : Nat) (cs : List Char) :
    parseNatDigits.go 0 (Nat.toDigits 10 n ++ cs) = parseNatDigits.go n cs := by
  rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
  split
  next h =>
    simp [parseNatDigits.go, (digit_decimal n h).1]
  next h =>
    rw [List.append_assoc, read_decimal (n / 10), List.singleton_append,
      parseNatDigits.go, (digit_decimal (n % 10) (by omega)).1]
    have e : 10 * (↑(n / 10) : Int) + ↑(n % 10) = ↑n := by omega
    simp only [e]
termination_by n

private theorem decimal_head (n : Nat) (h : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '-' ∧ c ≠ '0' := by
  rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
  split
  next hl => exact ⟨_, [], rfl, (digit_decimal n hl).2, by simp [Nat.ne_of_gt h]⟩
  next hl =>
    obtain ⟨c, cs, he, hm, hz⟩ := decimal_head (n / 10) (by omega)
    rw [he]
    exact ⟨c, _, rfl, hm, hz⟩
termination_by n

private theorem parse_decimal (n : Nat) (h : 0 < n) :
    parseNatDigits (Nat.toDigits 10 n) = some (Int.ofNat n) := by
  have hr := read_decimal n []
  rw [List.append_nil, parseNatDigits.go.eq_1] at hr
  obtain ⟨c, cs, he, _, hz⟩ := decimal_head n h
  rw [he] at hr ⊢
  unfold parseNatDigits
  split <;> first | exact hr | grind

theorem parseIntText_toString (n : Int) : parseIntText (toString n) = some n := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change parseIntText (n+1).repr = _
      have hp := parse_decimal (n+1) (by omega)
      obtain ⟨c, cs, he, hm, _⟩ := decimal_head (n+1) (by omega)
      rw [parseIntText, Nat.toList_repr, he]
      rw [he] at hp
      split <;> first | exact hp | grind
  | negSucc n =>
    change parseIntText ("-" ++ (n+1).repr) = _
    have hp := parse_decimal (n+1) (by omega)
    obtain ⟨c, cs, he, _, hz⟩ := decimal_head (n+1) (by omega)
    rw [parseIntText, String.toList_append, Nat.toList_repr, he]
    rw [he] at hp
    rw [show "-".toList = ['-'] from rfl, List.singleton_append]
    split <;> try contradiction
    next ds e =>
      cases e
      split <;> first | rw [hp]; rfl | grind
    next h => exact False.elim (h _ rfl)

private theorem perm_of_subset {α : Type} {xs ys : List α} (hn : xs.Nodup)
    (hs : xs ⊆ ys) (hl : xs.length = ys.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have hp := List.perm_cons_erase (hs (List.mem_cons_self (a := a) (l := xs)))
    apply List.Perm.trans _ hp.symm
    apply List.Perm.cons
    apply ih ht
    · intro b hb
      have hm := hp.mem_iff.mp (hs (List.mem_cons_of_mem a hb))
      exact (List.mem_cons.mp hm).resolve_left (by rintro rfl; contradiction)
    · have := hp.length_eq
      simp only [List.length_cons] at *
      omega

def ordered {α : Type} (xs : List (String × α)) : Prop :=
  xs.Pairwise fun a b => compare a.1 b.1 = .lt

open Std.TreeMap.Raw in
private theorem ordered_toList (xs : List (String × Json)) (hs : ordered xs) :
    (ofList xs compare).toList = xs := by
  have hw : (ofList xs compare).WF := WF.ofList
  have hd : xs.Pairwise (fun a b => compare a.1 b.1 ≠ .eq) :=
    hs.imp fun h => by rw [h]; decide
  have hn : xs.Nodup := hd.imp fun h e => by subst e; simp at h
  symm
  refine List.Perm.eq_of_pairwise ?_ hs (ordered_keys_toList hw) ?_
  · intro a b _ _ hab hba
    have hg : compare b.1 a.1 = .gt := by rw [Std.OrientedCmp.eq_swap (cmp := compare), hab]; rfl
    rw [hg] at hba
    contradiction
  · apply perm_of_subset hn
    · rintro ⟨k, v⟩ hm
      exact (mem_toList_iff_getElem?_eq_some hw).mpr
        (getElem?_ofList_of_mem (by simp) hd hm)
    · rw [length_toList hw, size_ofList hd]

private theorem objFields_mkObj (xs : List (String × Json)) (hs : ordered xs) :
    objFields (Json.mkObj xs) = .ok xs := by
  rw [Json.mkObj, objFields, Std.TreeMap.Raw.foldl_eq_foldl_toList, ordered_toList xs hs]
  have aux (ys acc : List (String × Json)) :
      ys.foldl (fun a b => (b.1, b.2) :: a) acc = ys.reverse ++ acc := by
    induction ys generalizing acc <;> simp_all
  simp [aux]
  rfl

namespace TaggedValue

mutual
def depth : TaggedValue → Nat
  | .list xs | .tuple xs => listDepth xs
  | .struct xs => fieldsDepth xs
  | _ => 0
def listDepth : List TaggedValue → Nat
  | [] => 0
  | x :: xs => max (depth x + 1) (listDepth xs)
def fieldsDepth : List (String × TaggedValue) → Nat
  | [] => 0
  | (_, x) :: xs => max (depth x + 1) (fieldsDepth xs)
end

mutual
def WellFormed : TaggedValue → Prop
  | .bytes s => hexText s = true
  | .enum s => s.isEmpty = false
  | .list xs | .tuple xs => ListWellFormed xs
  | .struct xs => ordered xs ∧ FieldsWellFormed xs
  | _ => True
def ListWellFormed : List TaggedValue → Prop
  | [] => True
  | x :: xs => WellFormed x ∧ ListWellFormed xs
def FieldsWellFormed : List (String × TaggedValue) → Prop
  | [] => True
  | (k, x) :: xs => k.isEmpty = false ∧ WellFormed x ∧ FieldsWellFormed xs
end

end TaggedValue

open TaggedValue

private theorem ordered_encodeFields (xs : List (String × TaggedValue)) (hs : ordered xs) :
    ordered (encodeFields xs) := by
  have he : encodeFields xs = xs.map (fun p => (p.1, encodeValue p.2)) := by
    clear hs
    induction xs with
    | nil => rfl
    | cons p xs ih => cases p; simp [encodeFields, ih]
  rw [he, ordered, List.pairwise_map]
  exact hs

private theorem list_roundtrip (fuel : Nat)
    (ih : ∀ v : TaggedValue, v.WellFormed → v.depth < fuel →
      decodeValueFuel fuel (encodeValue v) = .ok v)
    (xs : List TaggedValue) (hw : ListWellFormed xs) (hd : listDepth xs ≤ fuel) :
    decodeListFuel fuel (encodeList xs) = .ok xs := by
  induction xs with
  | nil => rw [encodeList, decodeListFuel]; rfl
  | cons x xs ht =>
    rw [ListWellFormed] at hw
    rw [listDepth] at hd
    rw [encodeList, decodeListFuel, ih x hw.1 (by omega), ht hw.2 (by omega)]
    rfl

private theorem fields_roundtrip (fuel : Nat)
    (ih : ∀ v : TaggedValue, v.WellFormed → v.depth < fuel →
      decodeValueFuel fuel (encodeValue v) = .ok v)
    (xs : List (String × TaggedValue)) (hw : FieldsWellFormed xs) (hd : fieldsDepth xs ≤ fuel) :
    decodeFieldsFuel fuel (encodeFields xs) = .ok xs := by
  induction xs with
  | nil => rw [encodeFields, decodeFieldsFuel]; rfl
  | cons p xs ht =>
    obtain ⟨k, x⟩ := p
    rw [FieldsWellFormed] at hw
    rw [fieldsDepth] at hd
    rw [encodeFields, decodeFieldsFuel, hw.1, ite_eq_right (by decide),
      ih x hw.2.1 (by omega), ht hw.2.2 (by omega)]
    rfl

theorem decodeValueFuel_encodeValue_roundtrip (fuel : Nat) (v : TaggedValue)
    (hwf : v.WellFormed) (hfuel : v.depth < fuel) :
    decodeValueFuel fuel (encodeValue v) = .ok v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    rw [decodeValueFuel]
    cases v with
    | none | bool | str => rfl
    | int n =>
      change (match parseIntText (toString n) with
        | some m => Except.ok (TaggedValue.int m)
        | Option.none => Except.error "noncanonical int") = _
      rw [parseIntText_toString]
    | bytes s =>
      change (if hexText s then Except.ok (TaggedValue.bytes s)
        else Except.error "noncanonical bytes") = _
      rw [WellFormed] at hwf
      rw [ite_eq_left hwf]
    | enum s =>
      change (do return TaggedValue.enum (← nonEmpty "enum" s)) = _
      rw [WellFormed] at hwf
      rw [nonEmpty, hwf]
      rfl
    | list xs =>
      change (do return TaggedValue.list (← decodeListFuel fuel (encodeList xs).toArray.toList)) = _
      rw [depth] at hfuel
      rw [List.toList_toArray, list_roundtrip fuel ih xs hwf (by omega)]
      rfl
    | tuple xs =>
      change (do return TaggedValue.tuple (← decodeListFuel fuel (encodeList xs).toArray.toList)) = _
      rw [depth] at hfuel
      rw [List.toList_toArray, list_roundtrip fuel ih xs hwf (by omega)]
      rfl
    | struct xs =>
      change (do return TaggedValue.struct (← decodeFieldsFuel fuel
        (← objFields (Json.mkObj (encodeFields xs))))) = _
      rw [WellFormed] at hwf
      rw [depth] at hfuel
      rw [objFields_mkObj _ (ordered_encodeFields xs hwf.1)]
      change (do return TaggedValue.struct (← decodeFieldsFuel fuel (encodeFields xs))) = _
      rw [fields_roundtrip fuel ih xs hwf.2 (by omega)]
      rfl

theorem decodeValue_encodeValue_roundtrip (v : TaggedValue) (hwf : v.WellFormed)
    (hdepth : v.depth < 1024) : decodeValue (encodeValue v) = .ok v :=
  decodeValueFuel_encodeValue_roundtrip 1024 v hwf hdepth

def TaggedValue.ValidPayload (v : TaggedValue) : Prop :=
  v.WellFormed ∧ v.depth < 1024

def WorkerRequest.WellFormed : WorkerRequest → Prop
  | .echo v | .eval v => v.ValidPayload
  | .checkQ x y => x.ValidPayload ∧ y.ValidPayload

def WorkerReply.WellFormed : WorkerReply → Prop
  | .ok v => v.ValidPayload
  | .err code message => code.isEmpty = false ∧ message.isEmpty = false

private theorem payload_roundtrip (v : TaggedValue) (h : v.ValidPayload) :
    decodeValue (encodeValue v) = .ok v :=
  decodeValue_encodeValue_roundtrip v h.1 h.2

theorem decodeRequest_encodeRequest (req : WorkerRequest) (hwf : req.WellFormed) :
    decodeRequest (encodeRequest req) = .ok req := by
  cases req with
  | echo v =>
    change (do return WorkerRequest.echo (← decodeValue (encodeValue v))) = _
    rw [payload_roundtrip v hwf]
    rfl
  | eval v =>
    change (do return WorkerRequest.eval (← decodeValue (encodeValue v))) = _
    rw [payload_roundtrip v hwf]
    rfl
  | checkQ x y =>
    rw [WorkerRequest.WellFormed] at hwf
    change (do
      return WorkerRequest.checkQ (← decodeValue (encodeValue x))
        (← decodeValue (encodeValue y))) = _
    rw [payload_roundtrip x hwf.1, payload_roundtrip y hwf.2]
    rfl

theorem decodeReply_encodeReply (rep : WorkerReply) (hwf : rep.WellFormed) :
    decodeReply (encodeReply rep) = .ok rep := by
  cases rep with
  | ok v =>
    change (do return WorkerReply.ok (← decodeValue (encodeValue v))) = _
    rw [payload_roundtrip v hwf]
    rfl
  | err code message =>
    rw [WorkerReply.WellFormed] at hwf
    change (do
      return WorkerReply.err (← nonEmpty "code" code)
        (← nonEmpty "message" message)) = _
    rw [nonEmpty, nonEmpty, hwf.1, hwf.2]
    rfl

end Proofseam.Wire
