import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { withSoundEmitter, writeLeanFile } from "./assay-harness.ts";

it.live(
  "refuses external imports, warnings, a missing sandbox, and empty or missing Assay targets",
  () =>
    withSoundEmitter(({ dir, config, picked }) =>
      Effect.gen(function* () {
        writeLeanFile({
          dir,
          rel: "ExternalEmitter.lean",
          content: `import ExtDep

def externalEmit (x : Nat) : Nat := x + ${picked.step}
`,
        });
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

        writeLeanFile({
          dir,
          rel: "WarnEmitter.lean",
          content: `def warnEmit (x unusedVar : Nat) : Nat := x + 1

theorem warnEmit_spec (x y : Nat) : warnEmit x y = x + 1 := rfl
`,
        });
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
