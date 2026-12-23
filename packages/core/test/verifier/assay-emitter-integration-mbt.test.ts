import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const DRIVER_CACHE = V.makeLeanDriverCache();

const withTempProject = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      return yield* use(dir);
    })
  );

const writeLeanFile = (dir: string, rel: string, content: string) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
};

it.live(
  "classifies elaborated theorem universality soundly under real Lean",
  () =>
    withTempProject("assay-univ-mbt-", (dir) =>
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
        writeLeanFile(dir, "UnivCheck.lean", src);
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
      })
    ),
  120_000
);

it.live(
  "discovers emitters by metadata and keeps authored instances in compiledDefs",
  () =>
    withTempProject("assay-meta-mbt-", (dir) =>
      Effect.gen(function* () {
        const params: Array<{
          readonly step: number;
          readonly extraIdx: number;
        }> = [];
        const tapeVerdict = yield* checkTape({
          seed: 0xa55a_1102,
          runs: 8,
          gen: (t) => ({
            step: t.int(1, 20),
            extraIdx: t.int(1, 50),
          }),
          prop: (p) =>
            Effect.sync(() => {
              params.push(p);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );
        const picked = params[0] ?? { step: 1, extraIdx: 1 };
        const extraName = `extraTarget_${String(picked.extraIdx)}`;
        const src = `inductive Mode where
  | fast
  | safe
  deriving BEq, DecidableEq

def instCustomEmitter (x : Nat) : Nat := x + ${picked.step}

instance : ToString Mode where
  toString
    | .fast => "fast"
    | .safe => "safe"

def isFastMode (m : Mode) : Prop := m = .fast

abbrev ModeAlias := Mode

private def secretHelper (x : Nat) : Nat := x + ${picked.step + 1}

theorem instCustomEmitter_spec (x : Nat) : instCustomEmitter x = x + ${picked.step} := rfl

theorem instToStringMode_spec (m : Mode) :
    toString m = match m with | .fast => "fast" | .safe => "safe" := by
  cases m <;> rfl
`;
        writeLeanFile(dir, "MetaMod.lean", src);
        const audit = yield* V.runStrictLeanAudit({
          config: {
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: "strict",
            driverCache: DRIVER_CACHE,
          },
          request: {
            moduleName: "MetaMod",
            specHash: "unpinned",
            sourcePath: "MetaMod.lean",
          },
        }).pipe(Effect.provide(NodeServices.layer));
        const emitters = V.selectModuleEmitterTargets({
          audit,
          moduleName: "MetaMod",
        });
        assert.deepStrictEqual(emitters, [
          "instCustomEmitter",
          "instToStringMode",
        ]);
        const compiledByName = new Map(
          Arr.map(audit.compiledDefs, (d) => [d.name, d] as const)
        );
        for (const emitter of emitters) {
          assert.isTrue(
            compiledByName.has(emitter),
            `eligible emitter ${emitter} missing from compiledDefs`
          );
        }
        assert.strictEqual(
          compiledByName.get("instCustomEmitter")?.kind,
          "def"
        );
        assert.strictEqual(
          compiledByName.get("instToStringMode")?.kind,
          "instance"
        );
        assert.isFalse(compiledByName.has("instBEqMode"));
        assert.isFalse(compiledByName.has("instDecidableEqMode"));
        const combined = V.resolveAssayTargets({
          audit,
          moduleName: "MetaMod",
          assayTargets: ["instCustomEmitter", extraName],
          checkEmitters: true,
        });
        assert.deepStrictEqual(combined, [
          "instCustomEmitter",
          extraName,
          "instToStringMode",
        ]);
      })
    ),
  120_000
);

it.live(
  "enforces real sandboxed multi-module Assay acceptance, hole refusal, unioned targets, and warning rejection",
  () =>
    withTempProject("assay-real-mbt-", (dir) =>
      Effect.gen(function* () {
        const cases: Array<{
          readonly step: number;
          readonly alt: number;
          readonly samples: number;
        }> = [];
        const tapeVerdict = yield* checkTape({
          seed: 0xa55a_1103,
          runs: 8,
          gen: (t) => ({
            step: t.int(1, 9),
            alt: t.int(2, 12),
            samples: t.int(30, 50),
          }),
          prop: (c) =>
            Effect.sync(() => {
              cases.push(c);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );
        const picked = cases[0] ?? { step: 1, alt: 2, samples: 40 };
        const config = {
          projectDir: dir,
          workspaceDir: dir,
          sandboxMode: "strict" as const,
          driverCache: DRIVER_CACHE,
        };
        writeLeanFile(
          dir,
          "Base.lean",
          `def baseStep (x : Nat) : Nat := x + ${picked.step}\n`
        );
        writeLeanFile(
          dir,
          "SoundEmitter.lean",
          `import Base

def emitScore (b : Bool) (x : Nat) : Nat :=
  if b then baseStep x else x + ${picked.alt}

theorem emitScore_spec (b : Bool) (x : Nat) :
    emitScore b x = if b then x + ${picked.step} else x + ${picked.alt} := by
  cases b <;> rfl
`
        );
        const soundRes = yield* VG.verifyModuleWithAssayGate({
          config,
          request: {
            moduleName: "SoundEmitter",
            specHash: "unpinned",
            sourcePath: "SoundEmitter.lean",
          },
          checkEmitters: true,
          samples: picked.samples,
        }).pipe(Effect.provide(NodeServices.layer));
        assert.isTrue(soundRes.ok);
        assert.deepStrictEqual(soundRes.targets, ["emitScore"]);
        assert.isDefined(soundRes.assay);
        assert.isTrue(V.assayGatePassed(soundRes.assay.reports));
        assert.strictEqual(soundRes.assay.reports[0]?.verdict, "sound");
        assert.strictEqual(soundRes.assay.reports[0]?.holes, 0);
        assert.isAbove(soundRes.assay.reports[0]?.killed ?? 0, 0);
        assert.deepStrictEqual(soundRes.assay.reports[0]?.warnings, []);

        const budgetRes = yield* VG.verifyModuleWithAssayGate({
          config: { ...config, maxTcbLoc: 2200 + picked.step },
          request: {
            moduleName: "SoundEmitter",
            specHash: "unpinned",
            sourcePath: "SoundEmitter.lean",
          },
          checkEmitters: true,
          samples: picked.samples,
        }).pipe(Effect.provide(NodeServices.layer));
        assert.isTrue(budgetRes.ok);
        assert.notStrictEqual(
          budgetRes.audit.receipt.specHash,
          soundRes.audit.receipt.specHash
        );

        writeLeanFile(
          dir,
          "ExternalEmitter.lean",
          `import ExtDep

def externalEmit (x : Nat) : Nat := x + ${picked.step}
`
        );
        const externalRes = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config: {
              ...config,
              leanPaths: [dir],
              leanDeps: [{ root: "ExtDep" }],
            },
            request: {
              moduleName: "ExternalEmitter",
              specHash: "unpinned",
              sourcePath: "ExternalEmitter.lean",
            },
            targets: ["externalEmit"],
            samples: picked.samples,
          }).pipe(Effect.provide(NodeServices.layer))
        );
        assert.isTrue(Result.isFailure(externalRes));
        if (Result.isFailure(externalRes))
          assert.strictEqual(externalRes.failure.code, "unaudited-import");

        writeLeanFile(
          dir,
          "LeakyEmitter.lean",
          `import Base

def goodEmit (x : Nat) : Nat := baseStep x

def leakyEmit (flag : Bool) : Nat :=
  if flag then 1 else 2

theorem goodEmit_spec (x : Nat) : goodEmit x = x + ${picked.step} := rfl

theorem leakyEmit_pos (flag : Bool) : leakyEmit flag > 0 := by
  cases flag <;> decide
`
        );
        const unionRes = yield* VG.verifyModuleWithAssayGate({
          config,
          request: {
            moduleName: "LeakyEmitter",
            specHash: "unpinned",
            sourcePath: "LeakyEmitter.lean",
          },
          assayTargets: ["goodEmit"],
          checkEmitters: true,
          samples: picked.samples,
        }).pipe(Effect.provide(NodeServices.layer));
        assert.isFalse(unionRes.ok);
        assert.deepStrictEqual(unionRes.targets, ["goodEmit", "leakyEmit"]);
        assert.isDefined(unionRes.assay);
        assert.isFalse(V.assayGatePassed(unionRes.assay.reports));
        const leakyReport = Arr.findFirst(
          unionRes.assay.reports,
          (r) => r.target === "leakyEmit"
        );
        assert.strictEqual(leakyReport._tag, "Some");
        if (leakyReport._tag === "Some") {
          assert.strictEqual(leakyReport.value.verdict, "vacuous");
          assert.isAbove(leakyReport.value.holes, 0);
        }

        writeLeanFile(
          dir,
          "WarnEmitter.lean",
          `def warnEmit (x unusedVar : Nat) : Nat := x + 1

theorem warnEmit_spec (x y : Nat) : warnEmit x y = x + 1 := rfl
`
        );
        const warnRes = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config,
            request: {
              moduleName: "WarnEmitter",
              specHash: "unpinned",
              sourcePath: "WarnEmitter.lean",
            },
            targets: ["warnEmit"],
            samples: 20,
          }).pipe(Effect.provide(NodeServices.layer))
        );
        assert.isTrue(Result.isFailure(warnRes));
        if (Result.isFailure(warnRes)) {
          assert.strictEqual(warnRes.failure.code, "process-failed");
          assert.isTrue(Str.includes("unusedVar")(warnRes.failure.message));
        }

        const noSandbox = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config: { ...config, sandboxMode: "off" },
            request: {
              moduleName: "SoundEmitter",
              specHash: "unpinned",
              sourcePath: "SoundEmitter.lean",
            },
            targets: ["emitScore"],
          }).pipe(Effect.provide(NodeServices.layer))
        );
        assert.isTrue(Result.isFailure(noSandbox));
        if (Result.isFailure(noSandbox))
          assert.strictEqual(noSandbox.failure.code, "sandbox-unavailable");

        const emptyTargets = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config,
            request: {
              moduleName: "SoundEmitter",
              specHash: "unpinned",
              sourcePath: "SoundEmitter.lean",
            },
            targets: [],
          }).pipe(Effect.provide(NodeServices.layer))
        );
        assert.isTrue(Result.isFailure(emptyTargets));
        if (Result.isFailure(emptyTargets))
          assert.strictEqual(emptyTargets.failure.code, "invalid-input");

        const missingTarget = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config,
            request: {
              moduleName: "SoundEmitter",
              specHash: "unpinned",
              sourcePath: "SoundEmitter.lean",
            },
            targets: ["doesNotExist"],
            samples: 10,
          }).pipe(Effect.provide(NodeServices.layer))
        );
        assert.isTrue(Result.isFailure(missingTarget));
        if (Result.isFailure(missingTarget))
          assert.strictEqual(missingTarget.failure.code, "process-failed");
      })
    ),
  120_000
);

it.effect(
  "rejects any warning, hole, zero-kill, count mismatch, or non-zero exit in Assay output parsing",
  () =>
    Effect.gen(function* () {
      assert.isFalse(V.assayGatePassed([]));
      const warnKinds = [
        "unused variable `x`",
        "declaration uses deprecated constant",
        "linter.unusedVariables: unused",
        "no broken version was killed",
        "custom elaborator diagnostic",
      ] as const;
      const verdict = yield* checkTape({
        seed: 0xa55a_2002,
        runs: 200,
        gen: (t) => {
          const clean = t.int(0, 1) === 1;
          return {
            killed: clean ? t.int(1, 12) : t.int(0, 12),
            holes: clean ? 0 : t.int(0, 3),
            untested: clean ? 0 : t.int(0, 3),
            equivalent: t.int(0, 3),
            timedOut: clean ? 0 : t.int(0, 2),
            stillborn: t.int(0, 2),
            hasWarn: t.int(0, 1) === 1,
            warnText: t.pick(warnKinds) ?? warnKinds[0],
            extraTotal: clean ? 0 : t.int(0, 2),
          };
        },
        prop: (c) =>
          Effect.sync(() => {
            const sum =
              c.killed +
              c.holes +
              c.untested +
              c.equivalent +
              c.timedOut +
              c.stillborn;
            const total = sum + c.extraTotal;
            const lines: Array<string> = [];
            if (c.hasWarn)
              lines.push(`AssayProbe_0.lean:5:0: warning: ${c.warnText}`);
            if (c.holes > 0)
              lines.push("AssayProbe_0.lean:6:0: error: hole: branch swap");
            lines.push(
              `${String(total)} mutants: ${String(c.killed)} killed, ${String(c.holes)} holes, ${String(c.untested)} untested, ${String(c.equivalent)} equivalent, ${String(c.timedOut)} timed out, ${String(c.stillborn)} stillborn`
            );
            const report = V.parseAssayOutput({
              target: "emit",
              output: Arr.join(lines, "\n"),
            });
            const shouldBeSound =
              c.extraTotal === 0 &&
              total > 0 &&
              c.killed > 0 &&
              c.holes === 0 &&
              c.untested === 0 &&
              c.timedOut === 0 &&
              !c.hasWarn;
            assert.strictEqual(report.verdict === "sound", shouldBeSound);
            assert.strictEqual(V.assayGatePassed([report]), shouldBeSound);
            if (c.hasWarn) {
              assert.isAbove(report.warnings.length, 0);
              assert.isTrue(
                Arr.some(report.warnings, (w) => Str.includes(c.warnText)(w))
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
