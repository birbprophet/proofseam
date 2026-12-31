import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import { scanClosure } from "./lean-audit.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { resolveDepPolicy } from "./olean-deps.ts";
import {
  LINES,
  project,
  settled,
  source,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const THEOREMS = [2, 460] as const;
const BUDGETS = ["default", "below", "exact"] as const;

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
  }).pipe(Effect.provide(LeanServices.layer), Effect.result);

it.live(
  "shows statements exactly when its measured lines fit the default or configured budget",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dirs = new Map(
            Arr.map(THEOREMS, (theorems) => [
              theorems,
              project({
                root,
                name: String(theorems),
                files: { Main: source(theorems) },
              }),
            ])
          );
          const cases = Arr.flatMap(THEOREMS, (theorems) =>
            Arr.map(BUDGETS, (budget) => ({ theorems, budget }))
          );
          const outcomes = new Map(
            yield* Effect.forEach(
              cases,
              ({ theorems, budget }) => {
                const label = `${String(theorems)} ${budget}`;
                const loc = theorems * LINES;
                const maxTcbLoc = {
                  default: undefined,
                  below: loc - 1,
                  exact: loc,
                }[budget];
                const dir = dirs.get(theorems) ?? root;
                return Effect.map(
                  settled(inspect(dir, cache, maxTcbLoc)),
                  (shown) => [label, shown] as const
                );
              },
              { concurrency: 3 }
            )
          );
          const verdict = yield* exhaustive({
            axes: {
              theorems: THEOREMS,
              budget: BUDGETS,
            },
            prop: ({ theorems, budget }) =>
              Effect.gen(function* () {
                const label = `${String(theorems)} ${budget}`;
                const loc = theorems * LINES;
                const maxTcbLoc = {
                  default: undefined,
                  below: loc - 1,
                  exact: loc,
                }[budget];
                const limit = maxTcbLoc ?? 2200;
                const dir = dirs.get(theorems) ?? root;
                const shown = outcomes.get(label);
                if (shown === undefined) return yield* Effect.die(label);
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
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
