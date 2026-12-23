import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { scanClosure } from "../../src/verifier/lean-audit.ts";
import { resolveDepPolicy } from "../../src/verifier/olean-deps.ts";
import { failFast } from "../fail-fast.ts";
import {
  LINES,
  project,
  settled,
  source,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

const inspect = (dir: string, cache: V.LeanDriverCache, maxTcbLoc?: number) =>
  V.inspectStatements({
    config: {
      projectDir: dir,
      workspaceDir: dir,
      driverCache: cache,
      maxTcbLoc,
    },
    request: {
      moduleName: "Main",
      sourcePath: "Main.lean",
      theorems: ["Main.t0"],
    },
  }).pipe(Effect.provide(NodeServices.layer), Effect.result);

export const shownBudget = (theorems: number) =>
  it.live(
    `shows statements exactly when its measured lines fit the default or configured budget with ${String(theorems)} theorems`,
    () =>
      withFixture({
        deps: [],
        run: (root, cache) =>
          Effect.gen(function* () {
            const verdict = yield* exhaustive({
              axes: {
                theorems: [theorems],
                budget: ["exact", "below", "default"] as const,
              },
              prop: failFast(({ budget }) =>
                Effect.gen(function* () {
                  const label = `${String(theorems)} ${budget}`;
                  const loc = theorems * LINES;
                  const maxTcbLoc = {
                    default: undefined,
                    below: loc - 1,
                    exact: loc,
                  }[budget];
                  const limit = maxTcbLoc ?? 2200;
                  const dir = project({
                    root,
                    name: String(theorems),
                    files: { Main: source(theorems) },
                  });
                  const shown = yield* settled(inspect(dir, cache, maxTcbLoc));
                  assert.strictEqual(
                    Result.isSuccess(shown),
                    loc <= limit,
                    label
                  );
                  if (Result.isSuccess(shown))
                    assert.strictEqual(
                      shown.success.specHash,
                      scanClosure({
                        c: { workspaceDir: dir },
                        dir,
                        req: {
                          moduleName: "Main",
                          specHash: "unpinned",
                          sourcePath: "Main.lean",
                        },
                        policy: resolveDepPolicy({ maxTcbLoc }),
                      }).specHash,
                      label
                    );
                  if (Result.isFailure(shown))
                    assert.strictEqual(
                      shown.failure.code,
                      "budget-exceeded",
                      label
                    );
                })
              ),
            });
            assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          }),
      }),
    TIMEOUT
  );
