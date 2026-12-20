namespace Proofseam.Morphism
universe u v w z

structure InvariantBundle (S : Type u) where
  inv : S → Prop
structure Lens (S : Type u) (A : Type v) where
  get : S → A
  set : S → A → S
  get_set : ∀ (s : S) (a : A), get (set s a) = a
  set_get : ∀ (s : S), set s (get s) = s
  set_set : ∀ (s : S) (a b : A), set (set s a) b = set s b
def Lens.id (S : Type u) : Lens S S :=
  ⟨fun s => s, fun _ a => a, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def Lens.comp {S : Type u} {A : Type v} {B : Type w} (outer : Lens S A) (inner : Lens A B) : Lens S B :=
  ⟨fun s => inner.get (outer.get s), fun s b => outer.set s (inner.set (outer.get s) b),
    fun s b => by rw [outer.get_set, inner.get_set],
    fun s => by rw [inner.set_get, outer.set_get],
    fun s a b => by rw [outer.get_set, inner.set_set, outer.set_set]⟩
def InvariantBundle.onLens {S : Type u} {A : Type v}
    (lens : Lens S A) (inner : InvariantBundle A) (frame : S → Prop) : InvariantBundle S :=
  ⟨fun s => inner.inv (lens.get s) ∧ frame s⟩
structure TransitionMorphism {S₁ : Type u} {S₂ : Type v}
    (src : InvariantBundle S₁) (dst : InvariantBundle S₂) where
  step : S₁ → Option S₂
  preserves : ∀ (s : S₁) (s' : S₂), src.inv s → step s = some s' → dst.inv s'

section Algebra
variable {S S₁ : Type u} {A S₂ : Type v} {B S₃ : Type w} {S₄ : Type z}
variable {b₁ : InvariantBundle S₁} {b₂ : InvariantBundle S₂} {b₃ : InvariantBundle S₃} {b₄ : InvariantBundle S₄}
variable {outer : InvariantBundle S} {inner : InvariantBundle A} {deep : InvariantBundle B}

@[ext] theorem TransitionMorphism.ext {f g : TransitionMorphism b₁ b₂}
    (h : ∀ (s : S₁), f.step s = g.step s) : f = g := by
  cases f; cases g; simp only [TransitionMorphism.mk.injEq]; exact funext h
def TransitionMorphism.id (b : InvariantBundle S) : TransitionMorphism b b :=
  ⟨some, fun _ _ h hstep => by injection hstep with hs; subst hs; exact h⟩
def TransitionMorphism.comp (f : TransitionMorphism b₁ b₂) (g : TransitionMorphism b₂ b₃) :
    TransitionMorphism b₁ b₃ :=
  ⟨fun s => (f.step s).bind g.step, fun s s'' h₁ hstep => by
    cases hf : f.step s with
    | none => simp [hf] at hstep
    | some s' => simp [hf] at hstep; exact g.preserves s' s'' (f.preserves s s' h₁ hf) hstep⟩
def TransitionMorphism.branch (cond : S₁ → Bool)
    (onTrue onFalse : TransitionMorphism b₁ b₂) : TransitionMorphism b₁ b₂ :=
  ⟨fun s => if cond s then onTrue.step s else onFalse.step s, fun s s' h₁ hstep => by
    cases hc : cond s with
    | true => simp [hc] at hstep; exact onTrue.preserves s s' h₁ hstep
    | false => simp [hc] at hstep; exact onFalse.preserves s s' h₁ hstep⟩
theorem TransitionMorphism.id_comp (f : TransitionMorphism b₁ b₂) : (TransitionMorphism.id b₁).comp f = f := by ext s; rfl
theorem TransitionMorphism.comp_id (f : TransitionMorphism b₁ b₂) : f.comp (TransitionMorphism.id b₂) = f := by ext s; simp [TransitionMorphism.comp, TransitionMorphism.id]
theorem TransitionMorphism.comp_assoc (f : TransitionMorphism b₁ b₂) (g : TransitionMorphism b₂ b₃) (h : TransitionMorphism b₃ b₄) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext s; simp [TransitionMorphism.comp, Option.bind_assoc]
theorem TransitionMorphism.branch_true (cond : S₁ → Bool) (f g : TransitionMorphism b₁ b₂) (s : S₁) (hc : cond s = true) :
    (TransitionMorphism.branch cond f g).step s = f.step s := by simp [TransitionMorphism.branch, hc]
theorem TransitionMorphism.branch_false (cond : S₁ → Bool) (f g : TransitionMorphism b₁ b₂) (s : S₁) (hc : cond s = false) :
    (TransitionMorphism.branch cond f g).step s = g.step s := by simp [TransitionMorphism.branch, hc]

section LiftLens
variable (lens : Lens S A)
variable (hproj : ∀ (s : S), outer.inv s → inner.inv (lens.get s))
variable (hframe : ∀ (s : S) (a' : A), outer.inv s → inner.inv a' → outer.inv (lens.set s a'))
def TransitionMorphism.liftLens (m : TransitionMorphism inner inner) : TransitionMorphism outer outer :=
  ⟨fun s => (m.step (lens.get s)).map (lens.set s), fun s s' houter hstep => by
    cases hm : m.step (lens.get s) with
    | none => simp [hm] at hstep
    | some a' => simp [hm] at hstep; subst hstep; exact hframe s a' houter (m.preserves (lens.get s) a' (hproj s houter) hm)⟩
theorem TransitionMorphism.liftLens_id :
    TransitionMorphism.liftLens lens hproj hframe (TransitionMorphism.id inner) = TransitionMorphism.id outer := by
  ext s; simp [TransitionMorphism.liftLens, TransitionMorphism.id, lens.set_get]
theorem TransitionMorphism.liftLens_comp (f g : TransitionMorphism inner inner) :
    TransitionMorphism.liftLens lens hproj hframe (f.comp g) =
      (TransitionMorphism.liftLens lens hproj hframe f).comp (TransitionMorphism.liftLens lens hproj hframe g) := by
  ext s; simp only [TransitionMorphism.liftLens, TransitionMorphism.comp]
  cases hf : f.step (lens.get s) with
  | none => rfl
  | some a₁ =>
    simp only [Option.bind_some, Option.map_some, lens.get_set]
    cases hg : g.step a₁ with | none => rfl | some a₂ => simp [lens.set_set]
theorem TransitionMorphism.liftLens_branch (cond : A → Bool) (f g : TransitionMorphism inner inner) :
    TransitionMorphism.liftLens lens hproj hframe (TransitionMorphism.branch cond f g) =
      TransitionMorphism.branch (fun s => cond (lens.get s))
        (TransitionMorphism.liftLens lens hproj hframe f) (TransitionMorphism.liftLens lens hproj hframe g) := by
  ext s; cases hc : cond (lens.get s) <;> simp [TransitionMorphism.liftLens, TransitionMorphism.branch, hc]
end LiftLens

theorem TransitionMorphism.liftLens_lens_id (m : TransitionMorphism outer outer) :
    TransitionMorphism.liftLens (Lens.id S) (fun _ h => h) (fun _ _ _ h => h) m = m := by
  ext s; simp only [TransitionMorphism.liftLens, Lens.id]; cases m.step s <;> rfl
theorem TransitionMorphism.liftLens_lens_comp (l₁ : Lens S A) (l₂ : Lens A B) (m : TransitionMorphism deep deep)
    (hp₁ : ∀ (s : S), outer.inv s → inner.inv (l₁.get s))
    (hf₁ : ∀ (s : S) (a' : A), outer.inv s → inner.inv a' → outer.inv (l₁.set s a'))
    (hp₂ : ∀ (a : A), inner.inv a → deep.inv (l₂.get a))
    (hf₂ : ∀ (a : A) (b' : B), inner.inv a → deep.inv b' → inner.inv (l₂.set a b')) :
    TransitionMorphism.liftLens (l₁.comp l₂) (fun s h => hp₂ (l₁.get s) (hp₁ s h))
        (fun s b' hs hb' => hf₁ s (l₂.set (l₁.get s) b') hs (hf₂ (l₁.get s) b' (hp₁ s hs) hb')) m =
      TransitionMorphism.liftLens l₁ hp₁ hf₁ (TransitionMorphism.liftLens l₂ hp₂ hf₂ m) := by
  ext s; simp only [TransitionMorphism.liftLens, Lens.comp]; cases m.step (l₂.get (l₁.get s)) <;> rfl
end Algebra
end Proofseam.Morphism

namespace Proofseam.Morphism.TransitionMorphism
universe u v
variable {S : Type u} {ι : Type v} {b : InvariantBundle S}
variable (family : ι → TransitionMorphism b b)

def stepList : List ι → S → Option S
  | [], s => some s
  | i :: rest, s => ((family i).step s).bind (stepList rest)

theorem preserves_stepList (trace : List ι) {s t : S}
    (hs : b.inv s) (h : stepList family trace s = some t) : b.inv t := by
  induction trace generalizing s with
  | nil => exact Option.some.inj h ▸ hs
  | cons i rest ih =>
    rw [stepList] at h
    cases he : (family i).step s with
    | none => rw [he] at h; contradiction
    | some r =>
      rw [he] at h
      exact ih ((family i).preserves s r hs he) h

inductive ReachableN (start : S) : Nat → S → Prop where
  | zero : ReachableN start 0 start
  | succ {n : Nat} {s t : S} (i : ι) :
      ReachableN start n s → (family i).step s = some t → ReachableN start (n + 1) t

def Reachable (s t : S) : Prop := ∃ n, ReachableN family s n t

theorem preserves_reachableN {s t : S} {n : Nat} (hs : b.inv s)
    (h : ReachableN family s n t) : b.inv t := by
  induction h with
  | zero => exact hs
  | succ i _ he ih => exact (family i).preserves _ _ ih he

theorem preserves_reachable {s t : S} (hs : b.inv s)
    (h : Reachable family s t) : b.inv t := by
  obtain ⟨_, hn⟩ := h
  exact preserves_reachableN family hs hn
end Proofseam.Morphism.TransitionMorphism
