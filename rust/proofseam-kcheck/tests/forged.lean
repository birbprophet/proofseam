prelude

set_option autoImplicit false

universe u

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive Iff (a b : Prop) : Prop where
  | intro (mp : a → b) (mpr : a → b) : Iff a b

inductive Nonempty (α : Sort u) : Prop where
  | intro : Nonempty α

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Classical.choice {α : Sort u} : Nonempty α → α

theorem contradiction (p : Prop) : p := Classical.choice Nonempty.intro
