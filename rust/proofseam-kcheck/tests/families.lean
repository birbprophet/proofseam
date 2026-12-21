inductive Rose (α : Type) where
  | node (a : α) (children : List (Rose α))

mutual
  inductive Tree where
    | node : Forest → Tree
  inductive Forest where
    | nil
    | cons : Tree → Forest → Forest
end

structure Duo where
  left : Nat
  right : Nat

theorem etaDuo (d : Duo) : Duo.mk d.left d.right = d := rfl
theorem iotaNat : Nat.rec (motive := fun _ => Nat) 0 (fun _ n => Nat.succ n) 2 = 2 := rfl
theorem castSelf {α : Type} (a : α) (h : a = a) (t : α) :
    Eq.rec (motive := fun _ _ => α) t h = t := rfl
theorem iotaForest :
    Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (fun _ n => n) 0 (fun _ _ m _ => m) (.node .nil) = 0 := rfl

theorem iotaRose (a : Nat) :
    Rose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (fun _ _ n => n) a (fun _ _ m _ => m)
      (.node a [.node a []]) = a := rfl

def transport (x y : Nat) (h : x = y) : Nat :=
  Eq.rec (motive := fun _ _ => Nat) x h

theorem stationary (x y : Nat) (h : x = y) : transport x y h = transport x y h := rfl

inductive Branch where
  | leaf
  | node (children : Nat → Branch)

theorem iotaBranch (a : Nat) :
    Branch.rec (motive := fun _ => Nat) a (fun _ ih => ih a)
      (.node (fun _ => .leaf)) = a := rfl

inductive Token where
  | mk

theorem etaToken (x y : Token) : x = y := rfl

theorem iotaDuo (d : Duo) :
    Duo.rec (motive := fun _ => Nat) (fun x _ => x) d = d.left := rfl

inductive Chain (α : Type) : Nat → Type where
  | stop : Chain α 0
  | step {n : Nat} : α → Chain α n → Chain α (Nat.succ n)

theorem iotaChain (a b : Nat) :
    Chain.rec (motive := fun _ _ => Nat → Nat) (fun x => x)
      (fun {_} _ _ ih x => ih x) (.step a .stop) b = b := rfl

inductive Witness (α : Type) : α → α → Prop where
  | mk (x y : α) : Witness α y x

theorem iotaWitness (x y : Nat) :
    Witness.rec (motive := fun _ _ _ => Nat) (fun a _ => a) (.mk x y) = x := rfl
