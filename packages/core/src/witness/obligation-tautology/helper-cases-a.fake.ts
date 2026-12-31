import {
  CIRCULAR,
  type Code,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

export const HELPER_CASES_A: ReadonlyArray<
  readonly [name: string, source: string, expected: ReadonlyArray<Code>]
> = [
  [
    "spread-depth-3-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute } from "./impl.ts";
const a = (o: any) => checkTape({ maxShrinks: 40, ...o });
const b = (o: any) => a({ runs: 20, ...o });
const c = (o: any) => b(o);
c({ gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } });`,
    [],
  ],
  [
    "spread-choice-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, flag } from "./impl.ts";
const opts = flag
  ? { gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } }
  : { gen: (t: any) => t.int(1, 5), prop: (x: any) => { assert(compute(x) > 0); } };
checkTape({ maxShrinks: 40, ...opts });`,
    [],
  ],
  [
    "spread-choice-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, flag } from "./impl.ts";
const opts = flag
  ? { gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } }
  : { gen: (t: any) => t.int(1, 5), prop: (x: any) => { assert(x === x); } };
checkTape({ maxShrinks: 40, ...opts });`,
    [VACUOUS],
  ],
  [
    "spread-imported-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, opts } from "./impl.ts";
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); }, ...opts });`,
    [UNRESOLVED],
  ],
  [
    "spread-exported-helper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const runTape = (options: any) => checkTape({ maxShrinks: 40, ...options });`,
    [],
  ],
  [
    "effect-gen-prop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const makeSweeps = Effect.gen(function* () {
  return (x: number) => { assert(compute(x) !== x); };
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [],
  ],
  [
    "effect-gen-const-prop-and-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const opts = { maxShrinks: 40, runs: 20 };
const makeSweeps = (scale: number) => Effect.succeed((x: number) => { assert(compute(x) !== scale); });
Effect.gen(function* () {
  const prop = yield* makeSweeps(2);
  yield* checkTape({ ...opts, gen: (t: any) => t.int(0, 9), prop });
});`,
    [],
  ],
  [
    "effect-sync-prop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const makeSweeps = Effect.sync(() => (x: number) => { assert(compute(x) !== x); });
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [],
  ],
  [
    "effect-gen-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const makeVacuous = Effect.gen(function* () {
  return (x: number) => { assert(x === x); };
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeVacuous });
});`,
    [VACUOUS],
  ],
  [
    "effect-succeed-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const makeVacuous = Effect.succeed(() => true);
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeVacuous });
});`,
    [VACUOUS],
  ],
  [
    "effect-choice-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute, flag } from "./impl.ts";
const makeMaybe = flag
  ? Effect.succeed((x: number) => { assert(compute(x) !== x); })
  : Effect.succeed((x: number) => { assert(x === x); });
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeMaybe });
});`,
    [VACUOUS],
  ],
  [
    "effect-imported-prop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { makeSweeps } from "./impl.ts";
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [UNRESOLVED],
  ],
  [
    "effect-choice-imported-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute, flag, makeSweeps } from "./impl.ts";
const makeMaybe = flag
  ? Effect.succeed((x: number) => { assert(compute(x) !== x); })
  : makeSweeps;
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeMaybe });
});`,
    [UNRESOLVED],
  ],
  [
    "holds-wrapper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute } from "./impl.ts";
const holds = (ok: boolean) => { if (!ok) throw new Error("fail"); };
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { holds(compute(x) !== x); } });`,
    [],
  ],
  [
    "holds-wrapper-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const holds = (ok: boolean) => { if (!ok) throw new Error("fail"); };
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { holds(x === x); } });`,
    [VACUOUS],
  ],
  [
    "expect-wrapper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { expect } from "vitest";
import { compute } from "./impl.ts";
const expectEq = (a: number, b: number) => expect(a).toBe(b);
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { expectEq(compute(x), x); } });`,
    [],
  ],
  [
    "expect-wrapper-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { expect } from "vitest";
const expectEq = (a: number, b: number) => expect(a).toBe(b);
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { expectEq(x, x); } });`,
    [CIRCULAR],
  ],
  [
    "effect-gen-and-prop-non-obligation",
    `import * as Effect from "effect/Effect";
export const run = (input: { prop: string }) =>
  Effect.gen(function* () {
    return input.prop;
  });`,
    [],
  ],
  [
    "local-fc-binding-non-obligation",
    `export const find = (rows: ReadonlyArray<readonly [string]>) =>
  rows.some(([fc]) => fc === "a");`,
    [],
  ],
  [
    "fc-computed-concat-runner-vacuous",
    `fc["prop" + "erty"](fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "fc-computed-template-runner-vacuous",
    "fc[`property`](fc.integer(), () => true);",
    [VACUOUS],
  ],
  [
    "destructured-checktape-unresolved",
    `import * as mbt from "@milkenjoyer/formal/mbt";
const { checkTape: run } = mbt;
run(opts);`,
    [UNRESOLVED],
  ],
  [
    "destructured-fc-property-vacuous",
    `import fc from "fast-check";
const { property: p } = fc;
p(fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "destructured-fc-computed-property-vacuous",
    `import fc from "fast-check";
const { ["prop" + "erty"]: p } = fc;
p(fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "effect-yield-discarded-sync-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  Effect.sync(() => assert(x > 0));
  return true;
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-discarded-sync-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    Effect.sync(() => assert(x > 0));
    return true;
  },
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-vacuous-holds-helper",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean) => true;
const e = Effect.succeed((x: number) => {
  return holds(x > 0);
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-vacuous-holds-helper",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const holds = (ok: boolean) => true;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    holds(x > 0);
  },
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-swallowed-throw-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch {}
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-swallowed-throw-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch {}
  },
});`,
    [VACUOUS],
  ],
  [
    "direct-rethrow-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch (e) {
      throw e;
    }
  },
});`,
    [],
  ],
  [
    "conditional-spread-override-swallow-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { prop: (x: number) => { try { assert(x > 0); } catch {} } }),
});`,
    [VACUOUS],
  ],
  [
    "conditional-spread-override-vacuous-holds",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
const holds = (ok: boolean) => true;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { prop: (x: number) => holds(x > 0) }),
});`,
    [VACUOUS],
  ],
  [
    "conditional-spread-override-valid-option",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { maxShrinks: 10 }),
});`,
    [],
  ],
  [
    "same-line-nondeterminism-before-unsafe",
    `eval("x"); Date.now();`,
    ["PROOFSEAM_NONDETERMINISM", "PROOFSEAM_UNSAFE_CODE"],
  ],
  [
    "effect-yield-swallowed-catch-console-log-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    console.log(err);
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-swallowed-catch-console-log-and-rethrow-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    console.log(err);
    throw err;
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [],
  ],
  [
    "effect-yield-finally-return-suppresses-rethrow-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    throw err;
  } finally {
    return true;
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-finally-return-suppresses-assert-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } finally {
      return true;
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "coercion-valueof-assertion-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    +{
      valueOf() {
        assert(x > 0);
        return 1;
      },
    };
    return true;
  },
});`,
    [],
  ],
  [
    "shadowed-console-log-throw-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const console = { log(_err: unknown) { throw new Error("fail"); } };
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch (err) {
      console.log(err);
    }
  },
});`,
    [],
  ],
  [
    "exported-wrapper-forwards-options-spread-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export const provesFor = <A>(options: {
  readonly runs: number;
  readonly maxShrinks?: number;
  readonly gen: (tape: any) => A;
  readonly prop: (value: A) => Effect.Effect<void>;
}) =>
  checkTape({ maxShrinks: 40, ...options }).pipe(
    Effect.map((verdict) => {
      expect(verdict).toStrictEqual({ _tag: "Passed", runs: options.runs });
    })
  );`,
    [],
  ],
  [
    "exported-fn-decl-forwards-options-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export function provesFor(options: any) {
  return checkTape({ maxShrinks: 40, ...options });
}`,
    [],
  ],
  [
    "exported-default-fn-forwards-options-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export default function (options: any) {
  return checkTape({ maxShrinks: 40, ...options });
}`,
    [],
  ],
  [
    "non-exported-helper-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const provesFor = (options: any) => checkTape({ maxShrinks: 40, ...options });`,
    [UNRESOLVED],
  ],
  [
    "direct-test-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const options: any;
checkTape({ maxShrinks: 40, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-overrides-prop-after-spread-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, prop: () => true });`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-vacuous-default-prop-before-spread",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ prop: () => true, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-extra-non-param-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const other: any;
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, ...other });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-mutates-options-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) => {
  options.prop = () => true;
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-escapes-options-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const mutate: (x: any) => void;
export const bad = (options: any) => {
  mutate(options);
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
];
