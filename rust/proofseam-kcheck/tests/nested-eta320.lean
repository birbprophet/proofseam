module
prelude
public import Init.Prelude
public section
structure Pair (α : Type) where
  left : α
  right : α
inductive Tree where
  | leaf : Tree
  | node : Pair Tree → Tree
theorem nestedEta (p : Pair Tree) (m : Tree → Type) (q : Pair Tree → Type) (z : m .leaf)
    (s : (p : Pair Tree) → q p → m (.node p)) (k : (a b : Tree) → m a → m b → q ⟨a, b⟩) :
    @Eq (q p) (@Tree.rec_1 m q z s k p)
      (k p.left p.right (@Tree.rec m q z s k p.left) (@Tree.rec m q z s k p.right)) := @rfl _ _
theorem nestedSwap (p : Pair Tree) (f : Tree → Tree → Tree) :
    @Eq Tree (@Tree.rec_1 (fun _ => Tree) (fun _ => Tree) .leaf (fun _ t => t) (fun a b _ _ => f a b) p)
      (f p.left p.right) := @rfl _ _
