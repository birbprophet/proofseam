import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import { mintAntiTheaterReceipt } from "./anti-theater-mint.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { project, withFixture } from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const SPECS = `noncomputable def pick : Nat := Classical.choice ⟨0⟩
def bump (n : Nat) : Nat := n + 1
@[simp] theorem bump_eq (n : Nat) : bump n = n + 1 := rfl
`;

it.live(
  "refuses a Classical.choice specification as an emitter target on every gate",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({ root, name: "specs", files: { Main: SPECS } });
          const request = {
            moduleName: "Main",
            specHash: "unpinned",
            sourcePath: "Main.lean",
          } as const;
          const config = {
            projectDir: dir,
            workspaceDir: dir,
            driverCache: cache,
          };
          const report = yield* V.runStrictLeanAudit({ config, request });
          assert.deepStrictEqual(
            Arr.map(
              Arr.filter(report.elaboratedDefs ?? [], (d) => d.isChoiceSpec),
              (d) => d.name
            ),
            ["pick"]
          );
          const verdict = yield* exhaustive({
            axes: { target: ["pick", "bump"] as const },
            prop: ({ target }) =>
              Effect.sync(() => {
                const error = V.choiceTargetError({
                  audit: report,
                  moduleName: "Main",
                  targets: ["bump", target],
                });
                assert.strictEqual(
                  error?.code,
                  target === "bump" ? undefined : "definition-choice",
                  target
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const [gated, minted] = yield* Effect.all(
            [
              Effect.result(
                VG.verifyModuleWithAssayGate({
                  config,
                  request,
                  assayTargets: ["pick"],
                })
              ),
              Effect.result(
                mintAntiTheaterReceipt({
                  projectDir: dir,
                  moduleName: "Main",
                  specHash: C.Sha256Digest.make(report.receipt.specHash),
                  target: "pick",
                  theorem: "bump_eq",
                  entry: "bump",
                  seed: 1,
                  artifactPath: path.join(dir, "Main.lean"),
                  driverCache: cache,
                })
              ),
            ],
            { concurrency: 2 }
          );
          assert.isTrue(Result.isFailure(gated));
          if (Result.isFailure(gated)) {
            assert.strictEqual(gated.failure.code, "definition-choice");
            assert.include(gated.failure.message, "emitter target");
          }
          assert.isTrue(Result.isFailure(minted));
          if (Result.isFailure(minted))
            assert.include(minted.failure.message, "emitter target");
        }).pipe(Effect.provide(LeanServices.layer)),
    }),
  TIMEOUT
);
