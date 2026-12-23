import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

import { failFast } from "../fail-fast.ts";
import {
  accepted,
  audit,
  LINES,
  project,
  refused,
  source,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

export const closureBudget = (theorems: number) =>
  it.live(
    `accepts a closure exactly when its measured lines fit the default or configured budget with ${String(theorems)} theorems`,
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
                  const result = yield* audit({
                    dir,
                    cache,
                    config: { maxTcbLoc },
                  });
                  if (loc > limit) {
                    refused({
                      result,
                      code: "budget-exceeded",
                      message: /TCB LOC \d+ exceeds budget/,
                      label,
                    });
                    return;
                  }
                  const receipt = yield* accepted({ result, label });
                  assert.deepStrictEqual(
                    [
                      receipt.tcbLoc,
                      receipt.deBruijnBudgetLoc,
                      receipt.theoremCount,
                    ],
                    [loc, limit, theorems],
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
