import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { withSoundEmitter, writeLeanFile } from "./assay-harness.ts";

it.live(
  "enforces real sandboxed multi-module Assay acceptance, hole refusal, and unioned targets",
  () =>
    withSoundEmitter(({ dir, config, picked }) =>
      Effect.gen(function* () {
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

        writeLeanFile({
          dir,
          rel: "LeakyEmitter.lean",
          content: `import Base

def goodEmit (x : Nat) : Nat := baseStep x

def leakyEmit (flag : Bool) : Nat :=
  if flag then 1 else 2

theorem goodEmit_spec (x : Nat) : goodEmit x = x + ${picked.step} := rfl

theorem leakyEmit_pos (flag : Bool) : leakyEmit flag > 0 := by
  cases flag <;> decide
`,
        });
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
      })
    ),
  120_000
);
