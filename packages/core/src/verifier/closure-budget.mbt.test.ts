import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  accepted,
  audit,
  LINES,
  project,
  refused,
  source,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const THEOREMS = [2, 460] as const;
const BUDGETS = ["default", "below", "exact"] as const;

it.live(
  "accepts a closure exactly when its measured lines fit the default or configured budget",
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
          const results = new Map(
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
                  audit({
                    dir,
                    cache,
                    config: { maxTcbLoc },
                  }),
                  (result) => [label, result] as const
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
                const result = results.get(label);
                if (result === undefined) return yield* Effect.die(label);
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
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
