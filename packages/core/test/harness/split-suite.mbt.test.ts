import { assert, it as vitest } from "@effect/vitest";
import { exhaustive as reference } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.ts";
import { casesOf, it, splitSuite } from "../split-suite.ts";

const SIZE = 5;
const AT = [0, 1, 2, 3, 4] as const;
const BITS = [false, true] as const;

vitest.effect(
  "stopping at the first failure never changes whether a check passes or which case it blames",
  () =>
    Effect.gen(function* () {
      const verdict = yield* reference({
        axes: { a: BITS, b: BITS, c: BITS, d: BITS, e: BITS, defect: BITS },
        prop: ({ a, b, c, d, e, defect }) =>
          Effect.gen(function* () {
            const fails = [a, b, c, d, e];
            const run = (check: typeof reference, seen: Array<number>) =>
              Effect.result(
                check({
                  axes: { at: AT },
                  prop: ({ at }) =>
                    Effect.suspend(() => {
                      seen.push(at);
                      if (fails[at] !== true) return Effect.void;
                      return defect
                        ? Effect.die(`failed ${String(at)}`)
                        : Effect.fail(`failed ${String(at)}`);
                    }),
                })
              );
            const [all, some] = [new Array<number>(), new Array<number>()];
            const expected = yield* run(reference, all);
            const actual = yield* run(exhaustive, some);
            assert.strictEqual(
              Result.isSuccess(actual),
              Result.isSuccess(expected)
            );
            assert.lengthOf(all, SIZE);
            const first = fails.indexOf(true);
            assert.lengthOf(some, first < 0 ? SIZE : first + 1);
            if (Result.isFailure(actual) && Result.isFailure(expected))
              assert.deepStrictEqual(
                actual.failure.combination,
                expected.failure.combination
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

const NAMES = ["first", "second"] as const;
vitest.effect(
  "a split refuses a name its suite does not have, or has twice",
  () =>
    Effect.gen(function* () {
      const verdict = yield* reference({
        axes: { fault: ["test", "case", "nothing kept", "twice"] as const },
        prop: ({ fault }) =>
          Effect.gen(function* () {
            const outcome = yield* Effect.result(
              Effect.tryPromise({
                try: () =>
                  splitSuite({
                    tests: [`absent ${fault}`],
                    ...(fault === "test" || fault === "twice"
                      ? {}
                      : { cases: ["absent case"] }),
                    suite: () => {
                      if (fault === "nothing kept") casesOf(NAMES);
                      for (let i = 0; i < (fault === "twice" ? 2 : 0); i += 1)
                        it.effect("repeated", () => Effect.void);
                      return Promise.resolve();
                    },
                  }),
                catch: String,
              })
            );
            assert.include(
              Result.isFailure(outcome) ? outcome.failure : "accepted",
              {
                test: "the suite has no test: absent test",
                case: "the suite has no case: absent case",
                "nothing kept": "the split keeps no case",
                twice: "two tests are named: repeated",
              }[fault]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
