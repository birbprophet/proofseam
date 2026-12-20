namespace Proofseam.CliGate

inductive TierId where
  | formalTs
  | witness
  | realize
  | verifier
  deriving DecidableEq

inductive TierStatus where
  | pass
  | fail
  | configError
  | skipped
  deriving DecidableEq

inductive PathCheck where
  | regularInRoot
  | symlinkRejected
  | outsideRootRejected
  | missing
  deriving DecidableEq

structure TierResult where
  tier : TierId
  status : TierStatus

structure CliConfig where
  requested : List TierId
  pathCheck : PathCheck

inductive ExitCode where
  | ok0
  | configErr1
  | verifyFail2
  deriving DecidableEq

def evaluateTier (path : PathCheck) (required : Bool) (status : TierStatus) : TierStatus :=
  match path with
  | .regularInRoot => status
  | .symlinkRejected | .outsideRootRejected => .configError
  | .missing => if required then .configError else .skipped

def CliConfig.evaluate (cfg : CliConfig) (r : TierResult) : TierResult :=
  { r with status := evaluateTier cfg.pathCheck (decide (r.tier ∈ cfg.requested)) r.status }

def aggregateCliExit (rs : List TierResult) : ExitCode :=
  let statuses := rs.map TierResult.status
  if .configError ∈ statuses then .configErr1
  else if .fail ∈ statuses then .verifyFail2
  else if .pass ∈ statuses then .ok0
  else .configErr1

theorem regular_preserves (required : Bool) (s : TierStatus) :
    evaluateTier .regularInRoot required s = s := rfl

theorem symlink_refused (required : Bool) (s : TierStatus) :
    evaluateTier .symlinkRejected required s = .configError := rfl

theorem outside_root_refused (required : Bool) (s : TierStatus) :
    evaluateTier .outsideRootRejected required s = .configError := rfl

theorem configured_missing_refused (s : TierStatus) :
    evaluateTier .missing true s = .configError := rfl

theorem optional_missing_skipped (s : TierStatus) :
    evaluateTier .missing false s = .skipped := rfl

theorem ok0_iff (rs : List TierResult) :
    aggregateCliExit rs = .ok0 ↔
      (∃ r ∈ rs, r.status = .pass) ∧
      (∀ r ∈ rs, r.status ≠ .configError) ∧ (∀ r ∈ rs, r.status ≠ .fail) := by
  simp only [aggregateCliExit, List.mem_map]
  repeat' split
  all_goals grind

theorem empty_refused : aggregateCliExit [] ≠ .ok0 := by decide

theorem all_skipped_refused (rs : List TierResult) (h : ∀ r ∈ rs, r.status = .skipped) :
    aggregateCliExit rs ≠ .ok0 := by
  intro ok
  obtain ⟨r, hr, hp⟩ := ((ok0_iff rs).mp ok).1
  exact TierStatus.noConfusion ((h r hr).symm.trans hp)

theorem failure_refused {rs : List TierResult} {r : TierResult}
    (hr : r ∈ rs) (hf : r.status = .fail) : aggregateCliExit rs ≠ .ok0 :=
  fun ok => ((ok0_iff rs).mp ok).2.2 r hr hf

theorem config_error_dominates {rs : List TierResult} {r : TierResult}
    (hr : r ∈ rs) (hc : r.status = .configError) : aggregateCliExit rs = .configErr1 := by
  have h : .configError ∈ rs.map TierResult.status := List.mem_map.mpr ⟨r, hr, hc⟩
  simp [aggregateCliExit, h]

theorem verifyFail2_iff (rs : List TierResult) :
    aggregateCliExit rs = .verifyFail2 ↔
      (∃ r ∈ rs, r.status = .fail) ∧ (∀ r ∈ rs, r.status ≠ .configError) := by
  simp only [aggregateCliExit, List.mem_map]
  repeat' split
  all_goals grind

theorem aggregate_perm {rs₁ rs₂ : List TierResult} (h : List.Perm rs₁ rs₂) :
    aggregateCliExit rs₁ = aggregateCliExit rs₂ := by
  have hm (s : TierStatus) := (h.map TierResult.status).mem_iff (a := s)
  simp only [aggregateCliExit, hm]

theorem rejected_path_exit {cfg : CliConfig} {rs : List TierResult}
    (hp : cfg.pathCheck = .symlinkRejected ∨ cfg.pathCheck = .outsideRootRejected)
    (hne : rs ≠ []) : aggregateCliExit (rs.map cfg.evaluate) = .configErr1 := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs hne
  refine config_error_dominates (r := cfg.evaluate r) (List.mem_map_of_mem hr) ?_
  rcases hp with h | h <;> simp [CliConfig.evaluate, evaluateTier, h]

theorem configured_missing_exit_of_mem {cfg : CliConfig} {rs : List TierResult}
    {r : TierResult} (hp : cfg.pathCheck = .missing) (hr : r ∈ rs)
    (hreq : r.tier ∈ cfg.requested) : aggregateCliExit (rs.map cfg.evaluate) = .configErr1 := by
  refine config_error_dominates (r := cfg.evaluate r) (List.mem_map_of_mem hr) ?_
  simp [CliConfig.evaluate, evaluateTier, hp, hreq]

theorem unrequested_missing_refused {cfg : CliConfig} {rs : List TierResult}
    (hp : cfg.pathCheck = .missing) (hreq : ∀ r ∈ rs, r.tier ∉ cfg.requested) :
    aggregateCliExit (rs.map cfg.evaluate) = .configErr1 := by
  have skipped : ∀ r ∈ rs.map cfg.evaluate, r.status = .skipped := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    simp [CliConfig.evaluate, evaluateTier, hp, hreq q hq]
  cases h : aggregateCliExit (rs.map cfg.evaluate) with
  | configErr1 => rfl
  | ok0 => exact absurd h (all_skipped_refused _ skipped)
  | verifyFail2 =>
    obtain ⟨r, hr, hf⟩ := ((verifyFail2_iff _).mp h).1
    exact TierStatus.noConfusion ((skipped r hr).symm.trans hf)

theorem regular_evaluate_exit (cfg : CliConfig) (rs : List TierResult)
    (hp : cfg.pathCheck = .regularInRoot) :
    aggregateCliExit (rs.map cfg.evaluate) = aggregateCliExit rs := by
  have : rs.map cfg.evaluate = rs := by
    conv => rhs; rw [← List.map_id rs]
    exact List.map_congr_left fun r _ => by simp [CliConfig.evaluate, evaluateTier, hp]
  rw [this]

theorem multi_tier_ok :
    aggregateCliExit [⟨.formalTs, .pass⟩, ⟨.witness, .skipped⟩, ⟨.realize, .pass⟩] = .ok0 := by decide

theorem empty_exit : aggregateCliExit [] = .configErr1 := by decide

theorem skipped_exit :
    aggregateCliExit [⟨.formalTs, .skipped⟩, ⟨.verifier, .skipped⟩] = .configErr1 := by decide

theorem symlink_exit :
    aggregateCliExit [⟨.formalTs, .fail⟩, ⟨.witness, evaluateTier .symlinkRejected false .pass⟩] =
      .configErr1 := by decide

theorem outside_root_exit :
    aggregateCliExit [⟨.verifier, evaluateTier .outsideRootRejected true .pass⟩] =
      .configErr1 := by decide

theorem single_failure_exit :
    aggregateCliExit [⟨.realize, .pass⟩, ⟨.verifier, .fail⟩] = .verifyFail2 := by decide

theorem configured_missing_exit :
    aggregateCliExit [⟨.formalTs, .pass⟩,
      CliConfig.evaluate ⟨[.witness], .missing⟩ ⟨.witness, .skipped⟩] = .configErr1 := by decide

end Proofseam.CliGate
