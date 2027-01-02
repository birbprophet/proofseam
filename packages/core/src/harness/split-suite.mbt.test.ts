import { assert, it as vitest } from "@effect/vitest";
import { exhaustive as reference } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  casesOf,
  collectRegistered,
  it,
  partitionControls,
  selectSplit,
} from "../split-suite.fake.ts";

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

const REGISTRARS = [it.effect, it.live] as const;
const offer = (name: string): void => {
  REGISTRARS[name.length % 2]?.(name, () => Effect.void);
};
const REQUESTS = {
  complete: {
    tests: ["one", "two"],
    cases: ["alpha"],
    load: () => {
      offer("two");
      offer("one");
      offer("three");
      casesOf(["alpha", "beta"]);
    },
    outcome: "one two",
  },
  partitioned: {
    tests: ["delegated", "retained", "liveDelegated", "liveRetained"],
    cases: undefined,
    load: () => {
      const controls = partitionControls(["delegated", "liveDelegated"]);
      controls.effect("retained", () => Effect.void);
      controls.effect("delegated", () => Effect.void);
      controls.live("liveRetained", () => Effect.void);
      controls.live("liveDelegated", () => Effect.void);
    },
    outcome: "delegated retained liveDelegated liveRetained",
  },
  "loading fails": {
    tests: ["one"],
    cases: ["alpha"],
    load: () => {
      offer("one");
      casesOf(["alpha"]);
      throw new Error("the suite did not load");
    },
    outcome: "the suite did not load",
  },
  "absent test": {
    tests: ["one"],
    cases: undefined,
    load: () => {
      offer("two");
    },
    outcome: "the suite has no test: one",
  },
  "absent case": {
    tests: ["one"],
    cases: ["alpha"],
    load: () => {
      offer("one");
    },
    outcome: "the suite has no case: alpha",
  },
  "no case kept": {
    tests: ["one"],
    cases: ["alpha"],
    load: () => {
      casesOf(["beta"]);
    },
    outcome: "the split keeps no case",
  },
  "test registered twice": {
    tests: ["one"],
    cases: undefined,
    load: () => {
      offer("one");
      offer("one");
    },
    outcome: "two tests are named: one",
  },
  "test asked twice": {
    tests: ["one", "one"],
    cases: undefined,
    load: () => {
      offer("one");
    },
    outcome: "the split asks for a test twice",
  },
  "case asked twice": {
    tests: ["one"],
    cases: ["alpha", "alpha"],
    load: () => {
      offer("one");
      casesOf(["alpha"]);
    },
    outcome: "the split asks for a case twice",
  },
  "no test asked": {
    tests: [],
    cases: undefined,
    load: () => {
      offer("one");
    },
    outcome: "the split asks for no test",
  },
  "no case asked": {
    tests: ["one"],
    cases: [],
    load: () => {
      offer("one");
    },
    outcome: "the split asks for no case",
  },
  nested: {
    tests: ["one"],
    cases: undefined,
    load: () => selectSplit({ tests: ["two"], suite: () => Promise.resolve() }),
    outcome: "another split is loading",
  },
} as const;
const REQUEST_KEYS = [
  "complete",
  "partitioned",
  "loading fails",
  "absent test",
  "absent case",
  "no case kept",
  "test registered twice",
  "test asked twice",
  "case asked twice",
  "no test asked",
  "no case asked",
  "nested",
] as const satisfies ReadonlyArray<keyof typeof REQUESTS>;
type Names = readonly [string, ...ReadonlyArray<string>];
const isNames = (_names: ReadonlyArray<string>): _names is Names => true;

const outcomeOf = (key: (typeof REQUEST_KEYS)[number]) =>
  Effect.gen(function* () {
    const {
      tests,
      cases,
      load,
    }: {
      readonly tests: ReadonlyArray<string>;
      readonly cases: ReadonlyArray<string> | undefined;
      readonly load: () => unknown;
    } = REQUESTS[key];
    const selected = yield* Effect.result(
      Effect.tryPromise({
        try: () =>
          selectSplit({
            ...(isNames(tests) ? { tests } : {}),
            ...(cases !== undefined && isNames(cases) ? { cases } : {}),
            suite: async () => {
              await Promise.resolve();
              await load();
            },
          }),
        catch: (error) =>
          error instanceof Error ? error.message : String(error),
      })
    );
    return Result.isFailure(selected)
      ? selected.failure
      : Arr.join(
          Arr.map(selected.success, ({ name }) => name),
          " "
        );
  });

vitest.effect(
  "a split selects or refuses the same way whatever the split before it did",
  () =>
    Effect.gen(function* () {
      const verdict = yield* reference({
        axes: { before: REQUEST_KEYS, after: REQUEST_KEYS },
        prop: ({ before, after }) =>
          Effect.gen(function* () {
            assert.strictEqual(
              yield* outcomeOf(before),
              REQUESTS[before].outcome
            );
            assert.deepStrictEqual(casesOf(["alpha", "beta"]), [
              "alpha",
              "beta",
            ]);
            assert.strictEqual(
              yield* outcomeOf(after),
              REQUESTS[after].outcome,
              `${after} after ${before}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

const PLAN_ENV = "FORMAL_MUTANT_PLAN";
const setPlanEnv = (value: string | undefined): void => {
  if (value === undefined) delete process.env[PLAN_ENV];
  else process.env[PLAN_ENV] = value;
};

vitest.effect(
  "partitionControls filters delegated tests only under FORMAL_MUTANT_PLAN",
  () =>
    Effect.gen(function* () {
      const verdict = yield* reference({
        axes: {
          plan: ["absent", "present"] as const,
          mode: ["effect", "live"] as const,
        },
        prop: ({ plan, mode }) =>
          Effect.sync(() => {
            const previous = process.env[PLAN_ENV];
            try {
              setPlanEnv(plan === "present" ? "plan.json" : undefined);
              const registered = collectRegistered(() => {
                const controls = partitionControls(["delegated"]);
                if (mode === "effect") {
                  controls.effect("retained", () => Effect.void);
                  controls.effect("delegated", () => Effect.void);
                } else {
                  controls.live("retained", () => Effect.void);
                  controls.live("delegated", () => Effect.void);
                }
              });
              assert.deepStrictEqual(
                registered,
                plan === "present" ? ["retained"] : ["retained", "delegated"],
                `${plan} ${mode}`
              );
            } finally {
              setPlanEnv(previous);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
