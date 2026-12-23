import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  DRIVER_CACHE,
  withTempProject,
  writeLeanFile,
} from "./assay-harness.ts";

it.live(
  "classifies elaborated theorem universality soundly under real Lean",
  () =>
    withTempProject({
      prefix: "assay-univ-mbt-",
      use: (dir) =>
        Effect.gen(function* () {
          const samples: Array<number> = [];
          const verdict = yield* checkTape({
            seed: 0xa55a_1001,
            runs: 8,
            gen: (t) => t.int(1, 25),
            prop: (k) =>
              Effect.sync(() => {
                samples.push(k);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const ks = Arr.dedupe(samples).slice(0, 4);
          const blocks = Arr.map(
            ks,
            (k, idx) => `
def emit_${idx} (x : Nat) : Nat := x + ${k}

theorem genuine_emit_${idx} (x : Nat) : emit_${idx} x = x + ${k} := rfl

theorem genuine_pure_${idx} (x : Nat) : x + ${k} ≥ ${k} := by omega

theorem genuine_neg_${idx} (x : Nat) : ¬ emit_${idx} x = 0 := by
  intro h
  dsimp [emit_${idx}] at h
  omega

theorem genuine_neg_hyp_conj_${idx} (x : Nat) (h : ¬ emit_${idx} x = 0) :
    ¬ emit_${idx} x = 0 ∧ emit_${idx} x = x + ${k} := ⟨h, rfl⟩

theorem bad_ground_${idx} : emit_${idx} 0 = ${k} := rfl

theorem bad_unused_${idx} (_ : Nat) : emit_${idx} 0 = ${k} := rfl

theorem bad_refl_${idx} (x : Nat) : emit_${idx} x = emit_${idx} x := rfl

theorem bad_taut_imp_${idx} (x : Nat) (h : emit_${idx} x = x + ${k}) :
    emit_${idx} x = x + ${k} := h

theorem bad_shared_hyp_neutral_${idx} (x : Nat) (_ : emit_${idx} x = emit_${idx} x) :
    x < x + ${k} := by omega

theorem bad_disj_neutral_${idx} (x : Nat) :
    emit_${idx} x = 0 ∨ x < x + ${k} := Or.inr (by omega)

theorem bad_dead_beta_${idx} (x : Nat) :
    emit_${idx} ((fun _ => 0) x) = ${k} := rfl

theorem bad_whnf_const_${idx} (x : Nat) :
    emit_${idx} (Function.const Nat 0 x) = ${k} := rfl

theorem bad_discard_const_eq_${idx} (x : Nat) :
    Function.const Nat x (emit_${idx} x) = x := rfl

theorem bad_discard_const_ineq_${idx} (x : Nat) :
    Function.const Nat (x + ${k}) (emit_${idx} x) ≥ ${k} := by
  change x + ${k} ≥ ${k}
  omega

theorem bad_discard_prod_${idx} (x : Nat) :
    (x, emit_${idx} x).1 = x := rfl

theorem bad_id_wrap_${idx} (x : Nat) :
    emit_${idx} x = id (emit_${idx} x) := rfl

theorem bad_id_wrap_conj_${idx} (x : Nat) :
    emit_${idx} x = id (emit_${idx} x) ∧ x + ${k} ≥ ${k} := ⟨rfl, by omega⟩

theorem bad_const_wrap_conj_${idx} (x : Nat) :
    emit_${idx} x = Function.const Nat (emit_${idx} x) x ∧ x + ${k} ≥ ${k} := ⟨rfl, by omega⟩

theorem bad_neg_hyp_${idx} (x : Nat) (h : ¬ emit_${idx} x = 0) :
    ¬ emit_${idx} x = 0 := h

theorem bad_neg_hyp_ne_${idx} (x : Nat) (h : emit_${idx} x ≠ 0) :
    ¬ id (emit_${idx} x) = 0 := h

theorem bad_neg_hyp_sym_${idx} (x : Nat) (h : ¬ 0 = emit_${idx} x) :
    ¬ emit_${idx} x = 0 := fun heq => h heq.symm

theorem bad_neg_hyp_or_${idx} (x : Nat) (h : ¬ emit_${idx} x = 0) :
    ¬ (emit_${idx} x = 0 ∨ emit_${idx} x = 0) := fun hOr => hOr.elim h h

def emitBudget_${idx} {n : Nat} (x : Nat) : Nat := x + n + ${k}

theorem bad_budget_refl_${idx} (x : Nat) :
    @emitBudget_${idx} (Nat.repeat id ${100000 + k} 0) x = @emitBudget_${idx} 0 x := by
  rw [repeat_id]

theorem bad_budget_hyp_${idx} (x : Nat)
    (h : @emitBudget_${idx} (Nat.repeat id ${100000 + k} 0) x = x + ${k}) :
    @emitBudget_${idx} 0 x = x + ${k} := by
  rw [repeat_id] at h
  exact h

theorem bad_budget_neg_hyp_${idx} (x : Nat)
    (h : ¬ @emitBudget_${idx} (Nat.repeat id ${100000 + k} 0) x = 0) :
    ¬ @emitBudget_${idx} 0 x = 0 := by
  rw [repeat_id] at h
  exact h

theorem genuine_survives_eq_${idx} (x : Nat) :
    @emitBudget_${idx} (Nat.repeat id ${k} x) x = x + x + ${k} := by
  rw [repeat_id]
  rfl

theorem bad_budget_survives_eq_${idx} (x : Nat) :
    @emitBudget_${idx} (Nat.repeat id ${100000 + k} x) x = x + x + ${k} := by
  rw [repeat_id]
  rfl

theorem genuine_survives_neg_${idx} (x : Nat) :
    ¬ @emitBudget_${idx} (Nat.repeat id ${k} x) x = 0 := by
  rw [repeat_id]
  intro h
  dsimp [emitBudget_${idx}] at h
  omega

theorem bad_budget_survives_neg_${idx} (x : Nat) :
    ¬ @emitBudget_${idx} (Nat.repeat id ${100000 + k} x) x = 0 := by
  rw [repeat_id]
  intro h
  dsimp [emitBudget_${idx}] at h
  omega
`
          );
          const src = `inductive Tag where
  | ok
  | bad
  deriving BEq, DecidableEq

instance : ToString Tag where
  toString
    | .ok => "ok"
    | .bad => "bad"

theorem genuine_inst_univ (t : Tag) :
    toString t = match t with | .ok => "ok" | .bad => "bad" := by
  cases t <;> rfl

def emitProof (_ : True) : Nat := 1

theorem bad_proof_const (x : Nat) :
    emitProof (Function.const Nat trivial x) = 1 := rfl

theorem repeat_id (n a : Nat) : Nat.repeat id n a = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih a
${Arr.join(blocks, "\n")}`;
          writeLeanFile({ dir, rel: "UnivCheck.lean", content: src });
          const audit = yield* V.runStrictLeanAudit({
            config: {
              projectDir: dir,
              workspaceDir: dir,
              sandboxMode: "strict",
              driverCache: DRIVER_CACHE,
            },
            request: {
              moduleName: "UnivCheck",
              specHash: "unpinned",
              sourcePath: "UnivCheck.lean",
            },
          }).pipe(Effect.provide(NodeServices.layer));
          const byName = new Map(
            Arr.map(audit.elaboratedTheorems ?? [], (t) => [t.name, t] as const)
          );
          assert.strictEqual(
            byName.get("genuine_inst_univ")?.universality,
            "universal"
          );
          assert.strictEqual(
            byName.get("bad_proof_const")?.universality,
            "groundRfl"
          );
          for (let idx = 0; idx < ks.length; idx += 1) {
            assert.strictEqual(
              byName.get(`genuine_emit_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`genuine_pure_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`genuine_neg_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`genuine_neg_hyp_conj_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`bad_ground_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_unused_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_refl_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_taut_imp_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_shared_hyp_neutral_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_disj_neutral_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_dead_beta_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_whnf_const_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_discard_const_eq_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_discard_const_ineq_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_discard_prod_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_id_wrap_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_id_wrap_conj_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_const_wrap_conj_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_neg_hyp_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_neg_hyp_ne_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_neg_hyp_sym_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_neg_hyp_or_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_budget_refl_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_budget_hyp_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`bad_budget_neg_hyp_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`genuine_survives_eq_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`bad_budget_survives_eq_${idx}`)?.universality,
              "groundRfl"
            );
            assert.strictEqual(
              byName.get(`genuine_survives_neg_${idx}`)?.universality,
              "universal"
            );
            assert.strictEqual(
              byName.get(`bad_budget_survives_neg_${idx}`)?.universality,
              "groundRfl"
            );
          }
        }),
    }),
  120_000
);
