inductive RR where
  | leaf
  | mk (f : (x : optParam Nat 3) → RR)

inductive Marked (α : Type) (g : (y : optParam Nat 1) → Type) : (i : optParam Nat 2) → Type where
  | a (z : optParam Nat 3) : Marked α @g z
  | b (h : (w : optParam (optParam Nat 4) 5) → (v : (q : optParam Nat 6) → Nat) → Marked α @g w)
      (e : optParam (List (optParam Nat 8)) []) : Marked α @g 7
  | c (k : outParam (Marked α @g 1)) : Marked α @g 7
  | d (k : List (Marked α @g 1)) (m : (n : outParam Nat) → List (Marked α @g 1)) : Marked α @g 8

theorem iotaRR (f : Nat → RR) :
    RR.rec (motive := fun _ => Nat) 1 (fun _ ih => ih 5) (.mk f) =
      RR.rec (motive := fun _ => Nat) 1 (fun _ ih => ih 5) (f 5) := rfl
