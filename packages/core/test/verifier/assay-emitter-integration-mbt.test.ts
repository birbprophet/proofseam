import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { withTempProject, writeLeanFile } from "./assay-harness.ts";

const DRIVER_CACHE = V.makeLeanDriverCache();

it.live(
  "enforces real sandboxed multi-module Assay acceptance, hole refusal, unioned targets, and warning rejection",
  () =>
    withTempProject("assay-real-mbt-")((dir) =>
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
        writeLeanFile(dir)(
          "Base.lean",
          `def baseStep (x : Nat) : Nat := x + ${picked.step}\n`
        );
        writeLeanFile(dir)(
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

        writeLeanFile(dir)(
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

        writeLeanFile(dir)(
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

        writeLeanFile(dir)(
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
