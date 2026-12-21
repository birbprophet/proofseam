namespace Proofseam.KCheck

inductive Level where
  | zero
  | succ (inner : Level)
  | max (lhs rhs : Level)
  | imax (lhs rhs : Level)
  | param (id : Nat)
deriving DecidableEq, Repr

namespace Level

def eval (env : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ inner => eval env inner + 1
  | .max lhs rhs => Nat.max (eval env lhs) (eval env rhs)
  | .imax lhs rhs =>
    let r := eval env rhs
    if r = 0 then 0 else Nat.max (eval env lhs) r
  | .param id => env id

def isNonZero : Level → Bool
  | .zero => false
  | .succ _ => true
  | .max lhs rhs => isNonZero lhs || isNonZero rhs
  | .imax _ rhs => isNonZero rhs
  | .param _ => false

def isAlwaysZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max lhs rhs => isAlwaysZero lhs && isAlwaysZero rhs
  | .imax _ rhs => isAlwaysZero rhs
  | .param _ => false

theorem isNonZero_sound : ∀ (l : Level), l.isNonZero = true → ∀ env, 0 < l.eval env
  | .zero, h, _ => Bool.noConfusion h
  | .succ inner, _, env => Nat.succ_pos (eval env inner)
  | .max lhs rhs, h, env => by
    simp only [isNonZero, Bool.or_eq_true] at h
    simp only [eval]
    cases h with
    | inl hl => exact Nat.lt_of_lt_of_le (isNonZero_sound lhs hl env) (Nat.le_max_left _ _)
    | inr hr => exact Nat.lt_of_lt_of_le (isNonZero_sound rhs hr env) (Nat.le_max_right _ _)
  | .imax lhs rhs, h, env => by
    simp only [isNonZero] at h
    have hr : 0 < eval env rhs := isNonZero_sound rhs h env
    simp only [eval]
    have hne : eval env rhs ≠ 0 := Nat.ne_of_gt hr
    rw [ite_eq_right hne]
    exact Nat.lt_of_lt_of_le hr (Nat.le_max_right _ _)
  | .param _, h, _ => Bool.noConfusion h

theorem isAlwaysZero_sound : ∀ (l : Level), l.isAlwaysZero = true → ∀ env, l.eval env = 0
  | .zero, _, _ => rfl
  | .succ _, h, _ => Bool.noConfusion h
  | .max lhs rhs, h, env => by
    simp only [isAlwaysZero, Bool.and_eq_true] at h
    simp only [eval, isAlwaysZero_sound lhs h.1 env, isAlwaysZero_sound rhs h.2 env]
    rfl
  | .imax _ rhs, h, env => by
    simp only [isAlwaysZero] at h
    simp only [eval, isAlwaysZero_sound rhs h env, ↓reduceIte]
  | .param _, h, _ => Bool.noConfusion h

def mkMax (lhs rhs : Level) : Level :=
  if lhs = rhs then lhs
  else if isAlwaysZero lhs then rhs
  else if isAlwaysZero rhs then lhs
  else match lhs, rhs with
    | .succ a, .succ b => .succ (mkMax a b)
    | _, _ => .max lhs rhs

def mkIMax (lhs rhs : Level) : Level :=
  if isAlwaysZero rhs then .zero
  else if isNonZero rhs then mkMax lhs rhs
  else if lhs = rhs || lhs = .zero || lhs = .succ .zero then rhs
  else .imax lhs rhs

def normalize : Level → Level
  | .zero => .zero
  | .param id => .param id
  | .succ inner => .succ (normalize inner)
  | .max lhs rhs => mkMax (normalize lhs) (normalize rhs)
  | .imax lhs rhs => mkIMax (normalize lhs) (normalize rhs)

private theorem nat_max_zero_left (n : Nat) : Nat.max 0 n = n := by
  simp only [Nat.max_def]
  simp only [Nat.zero_le, ↓reduceIte]

private theorem nat_max_zero_right (n : Nat) : Nat.max n 0 = n := by
  simp only [Nat.max_def]
  split
  · omega
  · rfl

private theorem nat_max_succ_succ (a b : Nat) : Nat.max (a + 1) (b + 1) = Nat.max a b + 1 := by
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem mkMax_sound (lhs rhs : Level) (env : Nat → Nat) :
    (mkMax lhs rhs).eval env = Nat.max (lhs.eval env) (rhs.eval env) := by
  induction lhs generalizing rhs with
  | succ a iha =>
    cases rhs with
    | succ b =>
      unfold mkMax
      split
      · rename_i heq
        rw [heq]
        exact (Nat.max_self _).symm
      · split
        · rename_i hz
          exact Bool.noConfusion hz
        · split
          · rename_i hz
            exact Bool.noConfusion hz
          · simp only [eval, iha b, nat_max_succ_succ]
    | _ =>
      unfold mkMax
      split
      · rename_i heq
        rw [heq]
        exact (Nat.max_self _).symm
      · split
        · rename_i hz
          exact Bool.noConfusion hz
        · split
          · rename_i hz
            rw [isAlwaysZero_sound _ hz env, nat_max_zero_right]
          · rfl
  | _ =>
    unfold mkMax
    split
    · rename_i heq
      rw [heq]
      exact (Nat.max_self _).symm
    · split
      · rename_i hz
        rw [isAlwaysZero_sound _ hz env, nat_max_zero_left]
      · split
        · rename_i hz
          rw [isAlwaysZero_sound _ hz env, nat_max_zero_right]
        · rfl

theorem mkIMax_sound (lhs rhs : Level) (env : Nat → Nat) :
    (mkIMax lhs rhs).eval env = (Level.imax lhs rhs).eval env := by
  unfold mkIMax
  split
  · rename_i hz
    simp only [eval, isAlwaysZero_sound rhs hz env, ↓reduceIte]
  · split
    · rename_i hnz
      have hr : 0 < rhs.eval env := isNonZero_sound rhs hnz env
      have hne : rhs.eval env ≠ 0 := Nat.ne_of_gt hr
      simp only [eval, mkMax_sound, hne, ↓reduceIte]
    · split
      · rename_i hor
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
        simp only [eval]
        rcases hor with (heq | hz) | hone
        · rw [heq]
          by_cases h : eval env rhs = 0
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, Nat.max_self]
        · rw [hz]
          simp only [eval, nat_max_zero_left]
          split <;> omega
        · rw [hone]
          simp only [eval, Nat.max_def]
          split
          · assumption
          · split <;> omega
      · rfl

theorem normalize_sound (l : Level) (env : Nat → Nat) :
    l.normalize.eval env = l.eval env := by
  induction l with
  | zero => rfl
  | param _ => rfl
  | succ inner ih => simp only [normalize, eval, ih]
  | max lhs rhs ihl ihr => simp only [normalize, eval, mkMax_sound, ihl, ihr]
  | imax lhs rhs ihl ihr => simp only [normalize, mkIMax_sound, eval, ihl, ihr]

def Leq (a b : Level) : Prop :=
  ∀ env, a.eval env ≤ b.eval env

theorem leq_refl (a : Level) : a.Leq a :=
  fun _ => Nat.le_refl _

theorem leq_trans {a b c : Level} (hab : a.Leq b) (hbc : b.Leq c) : a.Leq c :=
  fun env => Nat.le_trans (hab env) (hbc env)

theorem leq_zero_left (a : Level) : Leq .zero a :=
  fun _ => Nat.zero_le _

theorem leq_succ_self (a : Level) : a.Leq (.succ a) :=
  fun env => Nat.le_succ (a.eval env)

theorem leq_max_left (a b : Level) : a.Leq (.max a b) :=
  fun env => Nat.le_max_left (a.eval env) (b.eval env)

theorem leq_max_right (a b : Level) : b.Leq (.max a b) :=
  fun env => Nat.le_max_right (a.eval env) (b.eval env)

theorem leq_imax_max (a b : Level) : Leq (.imax a b) (.max a b) := by
  intro env
  simp only [eval]
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem normalize_leq_iff (a b : Level) :
    a.normalize.Leq b.normalize ↔ a.Leq b := by
  constructor
  · intro h env
    have ha := normalize_sound a env
    have hb := normalize_sound b env
    have hab := h env
    omega
  · intro h env
    have ha := normalize_sound a env
    have hb := normalize_sound b env
    have hab := h env
    omega

end Level

end Proofseam.KCheck
