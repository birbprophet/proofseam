import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";

import { collectDiagnostics } from "./dx.ts";
import { parseSourceSync } from "./js-parse.ts";
import { analyzeNondeterminism } from "./nondeterminism.ts";

const scan = (source: string) => {
  const parsed = parseSourceSync({ filename: "case.ts", source });
  assert.strictEqual(parsed.errors.length, 0, `parse failed for:\n${source}`);
  return analyzeNondeterminism(parsed.program).offsets;
};

const RUNNERS = [
  "runSync",
  "runPromise",
  "runFork",
  "runSyncExit",
  "runPromiseExit",
  "runCallback",
] as const;

const NONDET_LEAVES = [
  "Clock.currentTimeMillis",
  "Clock.currentTimeNanos",
  "Clock.monotonicTimeNanos",
  "Random.next",
  "Random.nextInt",
  "Random.nextBoolean",
  "DateTime.now",
  "DateTime.nowAsDate",
  "DateTime.nowInCurrentZone",
  "DateTime.nowUnsafe",
  "E.sync(() => Date.now())",
  "E.sync(() => Math.random())",
  "E.sync(() => fetch('https://example.com'))",
  "E.sync(() => fs.readFileSync('a.txt', 'utf8'))",
  "E.sync(() => process.env['KEY'])",
  "E.sync(() => crypto.randomBytes(8))",
  "E.gen(function* () { return yield* Clock.currentTimeMillis; })",
  "E.gen(function* () { return yield* Random.next; })",
] as const;

const wrapDepth = (
  expr: string,
  depth: number,
  nextInt: (lo: number, hi: number) => number
): string => {
  let cur = expr;
  for (let i = 0; i < depth; i += 1) {
    const kind = nextInt(0, 3);
    if (kind === 0) cur = `E.flatMap(E.succeed(${String(i)}), () => ${cur})`;
    else if (kind === 1) cur = `E.map(${cur}, (x) => x)`;
    else if (kind === 2) cur = `pipe(${cur}, E.map((x) => x))`;
    else cur = `(${cur}).pipe(E.map((x) => x))`;
  }
  return cur;
};

const IMPORTS = A.join(
  [
    'import * as fs from "node:fs";',
    'import * as crypto from "node:crypto";',
    'import * as Clock from "effect/Clock";',
    'import * as DateTime from "effect/DateTime";',
    'import * as E from "effect/Effect";',
    'import { pipe } from "effect/Function";',
    'import * as Random from "effect/Random";',
    'import * as TestClock from "effect/testing/TestClock";',
  ],
  "\n"
);

describe("Effect runner nondeterminism detection", () => {
  it("reports nondeterministic calls across all Effect runners, pipe/method forms, and renamed/namespace imports", () => {
    for (const runner of RUNNERS) {
      const direct = `${IMPORTS}\nexport const out = E.${runner}(Clock.currentTimeMillis);\n`;
      assert.isAbove(scan(direct).length, 0, `direct ${runner}`);

      const viaPipe = `${IMPORTS}\nexport const out = pipe(Clock.currentTimeMillis, E.${runner});\n`;
      assert.isAbove(scan(viaPipe).length, 0, `pipe ${runner}`);

      const viaMethod = `${IMPORTS}\nexport const out = Clock.currentTimeMillis.pipe(E.${runner});\n`;
      assert.isAbove(scan(viaMethod).length, 0, `method pipe ${runner}`);

      const diags = collectDiagnostics({ filename: "case.ts", source: direct });
      assert.isTrue(
        A.some(diags, (d) => d.code === "PROOFSEAM_NONDETERMINISM"),
        `collectDiagnostics ${runner}`
      );
    }

    const renamed = `
import { Effect as Eff, Clock as Clk, Random as Rnd, DateTime as DT, Function as Fn } from "effect";
export const a = Eff.runSync(Clk.currentTimeMillis);
export const b = Eff.runPromise(Rnd.next);
export const c = Eff.runSyncExit(DT.now);
export const d = Fn.pipe(Clk.monotonicTimeNanos, Eff.runFork);
`;
    assert.strictEqual(scan(renamed).length, 4);

    const namedImport = `
import { runSync as rs, gen as g } from "effect/Effect";
import { currentTimeMillis as nowMs } from "effect/Clock";
export const out = rs(g(function* () { return yield* nowMs; }));
`;
    assert.isAbove(scan(namedImport).length, 0);

    const nsImport = `
import * as EffectPkg from "effect";
export const out = EffectPkg.Effect.runSync(EffectPkg.Random.nextInt);
`;
    assert.isAbove(scan(nsImport).length, 0);
  });

  it("ignores pure effects, local Effect variables, and shadowed Effect bindings", () => {
    const pure = `
${IMPORTS}
export const a = E.runSync(E.succeed(42));
export const b = E.runPromise(E.gen(function* () {
  const x = yield* E.succeed(1);
  return x + 2;
}));
export const c = E.runSyncExit(E.sync(() => 1 + 2));
export const d = pipe(E.succeed("ok"), E.map((s) => s.length), E.runSync);
export const e = E.succeed("ok").pipe(E.map((s) => s.length), E.runPromise);
`;
    assert.deepStrictEqual(scan(pure), []);

    for (const body of [
      "E.succeed(Clock.currentTimeMillis)",
      "E.sync(() => Random.next)",
      "E.map(E.succeed(1), () => Clock.currentTimeMillis)",
      "E.gen(function*(){ const x = Random.next; return x })",
      "E.cached(Clock.currentTimeMillis)",
    ])
      assert.deepStrictEqual(scan(`${IMPORTS}\nE.runSync(${body})`), []);

    for (const [first, second, count] of [
      ["Random.next", "E.succeed(1)", 0],
      ["E.succeed(1)", "Random.next", 1],
    ] as const) {
      const source = `${IMPORTS}
function f(){const x=${first};return x}
function g(){const x=${second};return E.runSync(x)}
function h(Random){const x=Random.next;return E.runSync(x)}
function i(){const x=Clock.currentTimeMillis;{const x=E.succeed(1);E.runSync(x)}}
`;
      assert.strictEqual(scan(source).length, count, source);
    }
    const localEffect = `
const Effect = { runSync: (x: unknown) => x, gen: (f: unknown) => f };
const Clock = { currentTimeMillis: 0 };
export const out = Effect.runSync(Clock.currentTimeMillis);
`;
    assert.deepStrictEqual(scan(localEffect), []);

    const shadowed = `
${IMPORTS}
export const runLocal = () => {
  const E = { runSync: (x: unknown) => x };
  const Clock = { currentTimeMillis: 0 };
  return E.runSync(Clock.currentTimeMillis);
};
`;
    assert.deepStrictEqual(scan(shadowed), []);
  });

  it("suppresses only the service category provided with a fixed clock or fixed seed", () => {
    for (const [leaf, provider] of [
      ["Clock.currentTimeMillis", "E.provide(TestClock.layer())"],
      ["Random.next", "Random.withSeed(1)"],
    ] as const) {
      const setup = `${IMPORTS}\nconst x=E.all([${leaf}]);`;
      const fixed = `E.runSync(x.pipe(${provider}));`;
      const live = "E.runSync(x);";
      for (const order of [fixed + live, live + fixed])
        assert.strictEqual(scan(setup + order).length, 1);
    }
    const fixedClock = `
${IMPORTS}
export const a = E.runSync(Clock.currentTimeMillis.pipe(E.provide(TestClock.layer())));
export const b = E.runSync(pipe(DateTime.now, E.provide(TestClock.layer())));
export const c = E.runSync(E.provideService(Clock.currentTimeMillis, Clock.Clock, {} as Clock.Clock));
export const d = E.runSync(E.provide(Clock.currentTimeNanos, TestClock.layer()));
`;
    assert.deepStrictEqual(scan(fixedClock), []);

    const fixedClockDoesNotHideRandom = `
${IMPORTS}
export const out = E.runSync(Random.next.pipe(E.provide(TestClock.layer())));
`;
    assert.isAbove(scan(fixedClockDoesNotHideRandom).length, 0);

    const fixedClockDoesNotHideNowUnsafe = `
${IMPORTS}
export const out = E.runSync(DateTime.nowUnsafe.pipe(E.provide(TestClock.layer())));
`;
    assert.isAbove(scan(fixedClockDoesNotHideNowUnsafe).length, 0);

    const fixedClockDoesNotHideDateNow = `
${IMPORTS}
export const out = E.runSync(E.sync(() => Date.now()).pipe(E.provide(TestClock.layer())));
`;
    assert.isAbove(scan(fixedClockDoesNotHideDateNow).length, 0);

    const fixedSeed = `
${IMPORTS}
export const a = E.runSync(Random.next.pipe(Random.withSeed("seed-1")));
export const b = E.runSync(Random.withSeed(42)(Random.nextInt));
export const c = E.runSync(E.provideService(Random.nextBoolean, Random.Random, {} as Random.Random));
`;
    assert.deepStrictEqual(scan(fixedSeed), []);

    const fixedSeedDoesNotHideClock = `
${IMPORTS}
export const out = E.runSync(Clock.currentTimeMillis.pipe(Random.withSeed("seed-1")));
`;
    assert.isAbove(scan(fixedSeedDoesNotHideClock).length, 0);

    const unknownProviderStillReports = `
${IMPORTS}
declare const customLayer: unknown;
export const out = E.runSync(Clock.currentTimeMillis.pipe(E.provide(customLayer as never)));
`;
    assert.isAbove(scan(unknownProviderStillReports).length, 0);

    const runWithFixed = `
${IMPORTS}
declare const services: unknown;
export const a = E.runSyncWith(TestClock.layer())(Clock.currentTimeMillis);
export const b = E.runSyncWith(services as never)(Clock.currentTimeMillis);
`;
    assert.strictEqual(scan(runWithFixed).length, 1);
  });

  it.effect(
    "classifies generated Effect programs with and without nondeterminism at random depth",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x661_ef01,
          runs: 80,
          gen: (t) => ({
            runner: RUNNERS[t.int(0, RUNNERS.length - 1)] ?? "runSync",
            form: t.int(0, 2),
            depth: t.int(0, 5),
            hasNd: t.int(0, 1) === 1,
            leafIdx: t.int(0, NONDET_LEAVES.length - 1),
            pureVal: t.int(0, 1000),
            steps: Array.from({ length: 6 }, () => t.int(0, 3)),
          }),
          prop: ({ runner, form, depth, hasNd, leafIdx, pureVal, steps }) =>
            Effect.sync(() => {
              let cursor = 0;
              const nextInt = (lo: number, hi: number) => {
                const v = steps[cursor % steps.length] ?? 0;
                cursor += 1;
                return lo + (v % (hi - lo + 1));
              };
              const leaf = hasNd
                ? (NONDET_LEAVES[leafIdx] ?? "Clock.currentTimeMillis")
                : `E.succeed(${String(pureVal)})`;
              const body = wrapDepth(leaf, depth, nextInt);
              let call = `(${body}).pipe(E.${runner})`;
              if (form === 0) call = `E.${runner}(${body})`;
              else if (form === 1) call = `pipe(${body}, E.${runner})`;
              const source = `${IMPORTS}\nexport const result = ${call};\n`;
              const offsets = scan(source);
              if (hasNd) {
                assert.isAbove(offsets.length, 0, `missed nd in:\n${source}`);
              } else {
                assert.deepStrictEqual(
                  offsets,
                  [],
                  `false positive in:\n${source}`
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
});
