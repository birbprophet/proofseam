namespace Proofseam.Kcheck.Inductive

inductive Shape where
  | atom
  | family (member : Nat) (indices : Shape)
  | pi (domain body : Shape)
  | nested (left right : Shape)

inductive Absent : Shape → Prop where
  | atom : Absent .atom
  | pi {a b : Shape} : Absent a → Absent b → Absent (.pi a b)
  | nested {a b : Shape} : Absent a → Absent b → Absent (.nested a b)

inductive Positive (members : Nat) : Shape → Prop where
  | atom : Positive members .atom
  | family {i : Nat} {args : Shape} :
      i < members → Absent args → Positive members (.family i args)
  | pi {a b : Shape} : Absent a → Positive members b → Positive members (.pi a b)
  | nested {a b : Shape} :
      Positive members a → Positive members b → Positive members (.nested a b)

def free : Shape → Bool
  | .atom => true
  | .family _ _ => false
  | .pi a b | .nested a b => free a && free b

def strictPositivity (members : Nat) : Shape → Bool
  | .atom => true
  | .family i args => decide (i < members) && free args
  | .pi a b => free a && strictPositivity members b
  | .nested a b => strictPositivity members a && strictPositivity members b

theorem free_sound {s : Shape} (h : free s = true) : Absent s := by
  induction s with
  | atom => exact .atom
  | family => contradiction
  | pi _ _ left right =>
    have both := Bool.and_eq_true_iff.mp h
    exact .pi (left both.1) (right both.2)
  | nested _ _ left right =>
    have both := Bool.and_eq_true_iff.mp h
    exact .nested (left both.1) (right both.2)

theorem strictPositivity_sound {members : Nat} {s : Shape}
    (h : strictPositivity members s = true) : Positive members s := by
  induction s with
  | atom => exact .atom
  | family =>
    have both := Bool.and_eq_true_iff.mp h
    exact .family (of_decide_eq_true both.1) (free_sound both.2)
  | pi _ _ _ right =>
    have both := Bool.and_eq_true_iff.mp h
    exact .pi (free_sound both.1) (right both.2)
  | nested _ _ left right =>
    have both := Bool.and_eq_true_iff.mp h
    exact .nested (left both.1) (right both.2)

inductive Field where
  | proof (p : Prop)
  | indexed (position : Nat)
  | hidden

def forced : Field → Bool
  | .proof _ | .indexed _ => true
  | .hidden => false

def Payload {α : Type} (indices : Nat → α) : Field → Type
  | .proof p => PLift p
  | .indexed i => {x : α // x = indices i}
  | .hidden => α

def Fields {α : Type} (indices : Nat → α) : List Field → Type
  | [] => Unit
  | f :: fs => Payload indices f × Fields indices fs

def Alternatives {α : Type} (indices : Nat → α) : List (List Field) → Type
  | [] => Empty
  | fs :: rest => Fields indices fs ⊕ Alternatives indices rest

def largeElimination : List (List Field) → Bool
  | [] => true
  | [fs] => fs.all forced
  | _ => false

theorem fields_subsingleton {α : Type} (indices : Nat → α) {fs : List Field}
    (h : fs.all forced = true) : Subsingleton (Fields indices fs) := by
  induction fs with
  | nil => exact inferInstanceAs (Subsingleton Unit)
  | cons f fs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have head : Subsingleton (Payload indices f) := by
      cases f with
      | proof p => exact inferInstanceAs (Subsingleton (PLift p))
      | indexed i =>
        change Subsingleton {x : α // x = indices i}
        exact ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
      | hidden => exact False.elim (Bool.false_ne_true h.1)
    have tail := ih h.2
    exact inferInstanceAs (Subsingleton (Payload indices f × Fields indices fs))

theorem largeElimination_sound {α : Type} (indices : Nat → α) {ctors : List (List Field)}
    (h : largeElimination ctors = true) : Subsingleton (Alternatives indices ctors) := by
  match ctors with
  | [] => exact inferInstanceAs (Subsingleton Empty)
  | [fs] =>
    have unique := fields_subsingleton indices (fs := fs) h
    change Subsingleton (Fields indices fs ⊕ Empty)
    constructor
    rintro (x | x) (y | y)
    · exact congrArg Sum.inl (unique.elim x y)
    · exact nomatch y
    · exact nomatch x
    · exact nomatch x
  | _ :: _ :: _ => contradiction

structure Constructor where
  name : Nat
  fields : Nat

structure Rule where
  ctor : Nat
  arity : Nat

def checkRules : List Constructor → List Rule → Bool
  | [], [] => true
  | c :: cs, r :: rs =>
    decide (c.name = r.ctor ∧ c.fields = r.arity) && checkRules cs rs
  | _, _ => false

theorem rule_count {cs : List Constructor} {rs : List Rule} (h : checkRules cs rs = true) :
    cs.length = rs.length := by
  induction cs generalizing rs with
  | nil => cases rs <;> first | rfl | contradiction
  | cons c cs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

theorem rule_index_arity {cs : List Constructor} {rs : List Rule}
    (h : checkRules cs rs = true) {i : Nat} {c : Constructor} (found : cs[i]? = some c) :
    ∃ r, rs[i]? = some r ∧ c.name = r.ctor ∧ c.fields = r.arity := by
  induction cs generalizing i rs with
  | nil => simp at found
  | cons head cs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have both := Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
        have eq : head = c := Option.some.inj found
        subst c
        exact ⟨r, rfl, of_decide_eq_true both.1⟩
      | succ i => exact ih both.2 found

theorem major_index {α : Type} (params motives minors indices : List α) (major : α)
    (extra : List α) :
    (params ++ motives ++ minors ++ indices ++ major :: extra)[
      params.length + motives.length + minors.length + indices.length]? = some major := by
  let args := params ++ motives ++ minors ++ indices
  have len : args.length = params.length + motives.length + minors.length + indices.length := by
    simp [args, Nat.add_assoc]
  rw [← len]
  exact List.getElem?_append_right (Nat.le_refl args.length) |>.trans (by simp)

end Proofseam.Kcheck.Inductive
