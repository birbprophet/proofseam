namespace Proofseam.Merkle

abbrev Digest := List Nat

structure HashModel where
  combine : Digest × Digest → Digest

def CollisionFree (H : HashModel) : Prop := Function.Injective H.combine

structure ProofInputs where
  specHash : Digest
  toolchainHash : Digest
  premiseHash : Digest
  artifactHash : Digest
  deriving DecidableEq

inductive MerkleTree where
  | leaf (digest : Digest)
  | node (left right : MerkleTree)

def rootHash (H : HashModel) : MerkleTree → Digest
  | .leaf d => d
  | .node l r => H.combine (rootHash H l, rootHash H r)

def inputTree (i : ProofInputs) : MerkleTree :=
  .node (.node (.leaf i.specHash) (.leaf i.toolchainHash))
        (.node (.leaf i.premiseHash) (.leaf i.artifactHash))

inductive ReceiptStatus where
  | proven | assumed | unverified | inconclusive
  deriving DecidableEq

structure CacheEntry where
  key : Digest
  status : ReceiptStatus
  inputs : ProofInputs
  deriving DecidableEq

structure ReceiptCache where
  verified : ProofInputs → ReceiptStatus → Prop
  entries : List CacheEntry

def CacheWellFormed (H : HashModel) (cache : ReceiptCache) : Prop :=
  ∀ e ∈ cache.entries, e.key = rootHash H (inputTree e.inputs) ∧
    cache.verified e.inputs e.status

def lookupProven (H : HashModel) (cache : ReceiptCache) (req : ProofInputs) :
    Option CacheEntry :=
  cache.entries.find? fun e =>
    decide (e.key = rootHash H (inputTree req) ∧ e.status = .proven)

def provenEntry (H : HashModel) (req : ProofInputs) : CacheEntry :=
  ⟨rootHash H (inputTree req), .proven, req⟩

def insertProven (H : HashModel) (cache : ReceiptCache) (req : ProofInputs) : ReceiptCache :=
  { cache with entries := provenEntry H req :: cache.entries }

variable {H : HashModel} {cache : ReceiptCache} {req : ProofInputs} {e : CacheEntry}

theorem inputRoot_injective (hf : CollisionFree H) :
    Function.Injective (fun i => rootHash H (inputTree i)) := by
  rintro ⟨a, b, c, d⟩ ⟨w, x, y, z⟩ h
  change H.combine (H.combine (a, b), H.combine (c, d)) =
    H.combine (H.combine (w, x), H.combine (y, z)) at h
  obtain ⟨l, r⟩ := Prod.mk.inj (hf h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf l)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf r)
  rfl

theorem lookup_match (hit : lookupProven H cache req = some e) :
    e ∈ cache.entries ∧ e.key = rootHash H (inputTree req) ∧ e.status = .proven := by
    have matched := List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit, of_decide_eq_true matched⟩

theorem cache_soundness (hf : CollisionFree H) (wf : CacheWellFormed H cache)
    (hit : lookupProven H cache req = some e) :
    e.inputs = req ∧ e.status = .proven := by
  obtain ⟨mem, key, status⟩ := lookup_match hit
  exact ⟨inputRoot_injective hf ((wf e mem).1.symm.trans key), status⟩

theorem lookup_verified (hf : CollisionFree H) (wf : CacheWellFormed H cache)
    (hit : lookupProven H cache req = some e) : cache.verified req .proven := by
  obtain ⟨inputs, status⟩ := cache_soundness hf wf hit
  rw [← inputs, ← status]
  exact (wf e (lookup_match hit).1).2

theorem lookup_iff (hf : CollisionFree H) (wf : CacheWellFormed H cache) :
    lookupProven H cache req = some e ↔
      e ∈ cache.entries ∧ e.key = rootHash H (inputTree req) ∧ e.status = .proven := by
  refine ⟨lookup_match, ?_⟩
  rintro ⟨mem, key, status⟩
  cases hit : lookupProven H cache req with
  | none =>
    have miss := List.find?_eq_none.mp hit e mem
    exact False.elim (miss (decide_eq_true ⟨key, status⟩))
  | some found =>
    have inputs := inputRoot_injective hf ((wf e mem).1.symm.trans key)
    obtain ⟨fi, fs⟩ := cache_soundness hf wf hit
    have fk := (lookup_match hit).2.1
    cases found
    cases e
    simp_all

theorem non_proven_never_hit (h : e.status ≠ .proven) :
    lookupProven H cache req ≠ some e :=
  fun hit => h (lookup_match hit).2.2

theorem insert_preserves (wf : CacheWellFormed H cache) (v : cache.verified req .proven) :
    CacheWellFormed H (insertProven H cache req) := by
  intro entry mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact ⟨rfl, v⟩
  · exact wf entry old

theorem lookup_after_insert :
    lookupProven H (insertProven H cache req) req = some (provenEntry H req) := by
  simp [lookupProven, insertProven, provenEntry]

def Invalidates (H : HashModel) (old new : ProofInputs) : Prop :=
  rootHash H (inputTree old) ≠ rootHash H (inputTree new) ∧
    (∀ (c : ReceiptCache) (e : CacheEntry), e.key = rootHash H (inputTree old) →
      lookupProven H c new ≠ some e) ∧
    ∀ (c : ReceiptCache) (e : CacheEntry), CacheWellFormed H c →
      lookupProven H c new = some e → e.inputs ≠ old

theorem strict_invalidation (hf : CollisionFree H) {old new : ProofInputs}
    (changed : old ≠ new) : Invalidates H old new := by
  have sep : rootHash H (inputTree old) ≠ rootHash H (inputTree new) :=
    fun eq => changed (inputRoot_injective hf eq)
  refine ⟨sep, fun _ _ key hit => sep (key.symm.trans (lookup_match hit).2.1), ?_⟩
  intro _ _ wf hit same
  exact changed (same.symm.trans (cache_soundness hf wf hit).1)

theorem spec_invalidation (hf : CollisionFree H) {d : Digest}
    (changed : req.specHash ≠ d) :
    Invalidates H req { req with specHash := d } :=
  strict_invalidation hf fun eq => changed (congrArg ProofInputs.specHash eq)

theorem toolchain_invalidation (hf : CollisionFree H) {d : Digest}
    (changed : req.toolchainHash ≠ d) :
    Invalidates H req { req with toolchainHash := d } :=
  strict_invalidation hf fun eq => changed (congrArg ProofInputs.toolchainHash eq)

theorem premise_invalidation (hf : CollisionFree H) {d : Digest}
    (changed : req.premiseHash ≠ d) :
    Invalidates H req { req with premiseHash := d } :=
  strict_invalidation hf fun eq => changed (congrArg ProofInputs.premiseHash eq)

theorem artifact_invalidation (hf : CollisionFree H) {d : Digest}
    (changed : req.artifactHash ≠ d) :
    Invalidates H req { req with artifactHash := d } :=
  strict_invalidation hf fun eq => changed (congrArg ProofInputs.artifactHash eq)

def lengthHash : HashModel :=
  ⟨fun (l, r) => l.length :: (l ++ r)⟩

theorem lengthHash_collisionFree : CollisionFree lengthHash := by
  rintro ⟨a, b⟩ ⟨c, d⟩ eq
  change a.length :: (a ++ b) = c.length :: (c ++ d) at eq
  obtain ⟨len, rest⟩ := List.cons.inj eq
  obtain ⟨rfl, rfl⟩ := List.append_inj rest len
  rfl

private def sample : ProofInputs := ⟨[1], [2], [3], [4]⟩

private def sampleCache : ReceiptCache :=
  ⟨fun i s => i = sample ∧ s = .proven, [provenEntry lengthHash sample]⟩

theorem sample_wellFormed : CacheWellFormed lengthHash sampleCache := by
  simp [CacheWellFormed, sampleCache, provenEntry]

theorem hit_witness :
    lookupProven lengthHash sampleCache sample = some (provenEntry lengthHash sample) := by
  decide

theorem spec_miss_witness :
    lookupProven lengthHash sampleCache { sample with specHash := [5] } = none := by
  decide

theorem toolchain_miss_witness :
    lookupProven lengthHash sampleCache { sample with toolchainHash := [5] } = none := by
  decide

theorem premise_miss_witness :
    lookupProven lengthHash sampleCache { sample with premiseHash := [5] } = none := by
  decide

theorem artifact_miss_witness :
    lookupProven lengthHash sampleCache { sample with artifactHash := [5] } = none := by
  decide

theorem rejection_witness :
    lookupProven lengthHash
      ⟨fun i s => i = sample ∧ s ≠ .proven,
        [.assumed, .unverified, .inconclusive].map (fun s : ReceiptStatus =>
          ⟨rootHash lengthHash (inputTree sample), s, sample⟩)⟩ sample = none := by
  decide

theorem lengthHash_spec_invalidation :
    Invalidates lengthHash sample { sample with specHash := [5] } :=
  spec_invalidation lengthHash_collisionFree (by decide)

def constHash : HashModel := ⟨fun _ => []⟩

private def constCache : ReceiptCache :=
  ⟨fun i s => i = sample ∧ s = .proven, [provenEntry constHash sample]⟩

theorem collision_counter_model :
    ¬ CollisionFree constHash ∧ CacheWellFormed constHash constCache ∧
    lookupProven constHash constCache { sample with specHash := [5] } =
      some (provenEntry constHash sample) ∧
    ¬ Invalidates constHash sample { sample with specHash := [5] } := by
  refine ⟨fun hf => ?_, by simp [CacheWellFormed, constCache, provenEntry], by decide,
    fun inv => inv.1 rfl⟩
  have := hf (a₁ := ([], [0])) (a₂ := ([], [])) rfl
  simp at this

end Proofseam.Merkle
