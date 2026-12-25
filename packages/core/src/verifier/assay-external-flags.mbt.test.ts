import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

const NO_LEAN = "/nonexistent/lake";

it.live(
  "refuses supplied external dependency options that no module imports",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const dir = fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "assay-flags-"))
        );
        fs.writeFileSync(
          path.join(dir, "Plain.lean"),
          "def emit (x : Nat) : Nat := x\n"
        );
        return dir;
      }),
      (dir) =>
        Effect.gen(function* () {
          const gate = (
            extra: Partial<V.Lean4VerifierConfig>,
            emission?: V.ModuleDefinitionHoleGateInput["emission"]
          ) =>
            V.runModuleDefinitionHoleGate({
              config: {
                projectDir: dir,
                workspaceDir: dir,
                lakeCommand: NO_LEAN,
                ...extra,
              },
              request: {
                moduleName: "Plain",
                specHash: "unpinned",
                sourcePath: "Plain.lean",
              },
              targets: ["emit"],
              emission,
            }).pipe(Effect.provide(NodeServices.layer), Effect.result);
          const verdict = yield* checkTape({
            seed: 0x185b_0003,
            runs: 40,
            gen: (t) => ({
              deps: t.int(0, 2),
              paths: t.int(0, 2),
              reuse: t.int(0, 1) === 1,
              emptyLists: t.int(0, 1) === 1,
            }),
            prop: ({ deps, paths, reuse, emptyLists }) =>
              Effect.gen(function* () {
                const leanPaths = Arr.map(Arr.range(1, 2), (i) =>
                  path.join(dir, `lib${String(i)}`)
                ).slice(0, paths);
                const leanDeps =
                  leanPaths.length > 0 || reuse
                    ? Arr.map(Arr.range(1, 2), (i) => ({
                        root: `Ext${String(i)}`,
                      })).slice(0, deps)
                    : [];
                const supplied =
                  leanPaths.length > 0 || leanDeps.length > 0 || reuse;
                const result = yield* gate({
                  ...(leanPaths.length > 0 || emptyLists ? { leanPaths } : {}),
                  ...(leanDeps.length > 0 || emptyLists ? { leanDeps } : {}),
                  ...(reuse ? { oleanDir: dir, reuseOleans: true } : {}),
                });
                assert.isTrue(Result.isFailure(result));
                if (Result.isFailure(result))
                  assert.strictEqual(
                    /supplied external dependency options/u.test(
                      result.failure.message
                    ),
                    supplied,
                    result.failure.message
                  );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const artifactDigest = C.sha256Digest("artifact");
          const emissions = yield* checkTape({
            seed: 0x185b_0007,
            runs: 40,
            gen: (t) => ({
              badEntry: t.int(0, 1) === 1,
              seed: t.pick([-1, -7, 0.5, 0, 3] as const) ?? 0,
            }),
            prop: ({ badEntry, seed }) =>
              Effect.gen(function* () {
                const result = yield* gate(
                  {},
                  { entry: badEntry ? "a) b" : "emit", seed, artifactDigest }
                );
                assert.isTrue(Result.isFailure(result));
                if (Result.isFailure(result))
                  assert.strictEqual(
                    result.failure.message === "Invalid emission request",
                    badEntry || seed < 0 || seed === 0.5,
                    result.failure.message
                  );
              }),
          });
          assert.strictEqual(
            emissions._tag,
            "Passed",
            JSON.stringify(emissions)
          );
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  60_000
);
