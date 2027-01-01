import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  ACQUIRE,
  HOPS,
  ndOps,
  ROOTS,
  SOURCES,
  WRAPS,
} from "./fixtures.fake.ts";

const { assertMarked, breakLines, linesOf, padded } = ndOps;

const DATES = [
  "Date",
  "globalThis.Date",
  "(Date)",
  'globalThis["Date"]',
  "D",
] as const;

const QUIET = [
  "clock.now();",
  "Math.max(1, 2);",
  "const { max, floor } = Math; max(1, floor(2));",
  "const { now } = clock; now();",
  "const { random } = (Math = stub);",
  "const o = { now() { return 1; }, random: 2 }; o.now();",
  "performance.mark(name);",
  "process.argv.length;",
  "crypto.subtle.digest(name, bytes);",
  'Math["max"](1, 2);',
  'Math["m" + "ax"](1, 2);',
  "Math[0];",
  "Date.parse(text); Date.UTC(2025, 1);",
  "value instanceof Date;",
  'import { createHash, createHmac, randomBytes } from "node:crypto"; createHash("sha256"); randomBytes(8);',
  'import type { randomUUID } from "node:crypto";',
  'import { type randomUUID } from "node:crypto";',
  'export type { randomUUID } from "node:crypto";',
  'export { type randomUUID } from "node:crypto";',
  "type Now = typeof Date.now;",
  'const text = "Date.now() Math.random()";',
] as const;

const LOUD = [
  "Date.now();",
  "const { random } = Math;",
  "new Date();",
  "performance.now();",
  "performance.timeOrigin;",
  "crypto.randomUUID();",
  "crypto.randomInt(8);",
  "process.hrtime.bigint();",
  "Math[max]();",
  "const { [key]: r } = Math;",
  "Reflect.construct(Date, []);",
  "Date.bind(null);",
] as const;

const WRITES: ReadonlyArray<(target: string) => string> = [
  (t) => `${t} = stub;`,
  (t) => `(${t} as any) = stub;`,
  (t) => `({ a: ${t} } = stub);`,
  (t) => `({ a: ${t} = 1 } = stub);`,
  (t) => `({ ...${t} } = stub);`,
  (t) => `[${t}] = stub;`,
  (t) => `[, [...${t}]] = stub;`,
  (t) => `for (${t} of stubs) use();`,
  (t) => `for (${t} in stubs) use();`,
];

const READS: ReadonlyArray<(target: string) => string> = [
  (t) => `held = ${t};`,
  (t) => `${t} = ${t};`,
  (t) => `${t} += stub;`,
  (t) => `${t} ??= stub;`,
  (t) => `${t} &&= stub;`,
  (t) => `${t}++;`,
  (t) => `held[${t}()] = stub;`,
  (t) => `({ [${t}()]: held } = stub);`,
  (t) => `({ a: held = ${t}() } = stub);`,
  (t) => `for (held of ${t}()) use();`,
];

export const testDateCallAndConstruction = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0005,
      runs: 2_000,
      gen: (t) => ({
        date: t.pick(DATES) ?? "Date",
        built: t.int(0, 3) > 0,
        args: Arr.makeBy(t.int(0, 3), (i) => ({
          spread: t.int(0, 1) === 1,
          text: t.pick(["0", '"2025-01-01"', "epochMs"]) ?? `${i}`,
        })),
        bare: t.int(0, 1) === 1,
      }),
      prop: ({ date, built, args, bare }) =>
        Effect.sync(() => {
          const list = Arr.join(
            Arr.map(args, (a) => (a.spread ? `...parts` : a.text)),
            ", "
          );
          const call = built && bare && args.length === 0 ? "" : `(${list})`;
          const code = `const D = Date;\nconst value = ${built ? "new " : ""}${date}${call};`;
          const mayReadClock = !built || Arr.every(args, (a) => a.spread);
          assert.deepStrictEqual(linesOf(code), mayReadClock ? [2] : [], code);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testWrappedAndAliasedSources = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0004,
      runs: 6_000,
      gen: (t) => ({
        source: t.pick(SOURCES) ?? "Date.now",
        root: t.pick(ROOTS) ?? "",
        wraps: Arr.makeBy(t.int(0, 3), () => t.int(0, WRAPS.length - 1)),
        hops: Arr.makeBy(t.int(0, 3), () => t.int(0, HOPS.length - 1)),
        acquire: t.int(0, ACQUIRE.length - 1),
        reversed: t.int(0, 1) === 1,
        pad: t.int(0, 3),
        breaks: Arr.makeBy(7, () => t.int(0, 2) === 0),
      }),
      prop: ({ source, root, wraps, hops, acquire, reversed, pad, breaks }) =>
        Effect.sync(() => {
          const [base, key] = Str.split(".")(source);
          const wrapped = Arr.reduce(
            wraps,
            `${root}${base}`,
            (inner, w) => WRAPS[w]?.(inner) ?? inner
          );
          const setup = Arr.map(
            hops,
            (h, i) => HOPS[h]?.(`m${i + 1}`, i === 0 ? wrapped : `m${i}`) ?? ""
          );
          const held = hops.length === 0 ? wrapped : `m${hops.length}`;
          assertMarked(
            padded(
              pad,
              breakLines(
                Arr.join(
                  [
                    ...(reversed ? Arr.reverse(setup) : setup),
                    ACQUIRE[acquire]?.(held, key ?? "") ?? "",
                  ],
                  "\n"
                ),
                breaks
              )
            )
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.deepStrictEqual(linesOf('Math[("max")](1, 2);'), []);
    assert.deepStrictEqual(linesOf("Math[`max`](1, 2);"), []);
  });

export const testOverwritingVsReading = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0007,
      runs: 2_000,
      gen: (t) =>
        Arr.makeBy(t.int(1, 6), () => {
          const read = t.int(0, 1) === 1;
          return {
            read,
            form: t.int(0, (read ? READS : WRITES).length - 1),
            target: `${t.pick(ROOTS.slice(0, 6)) ?? ""}${t.pick(SOURCES) ?? "Date.now"}`,
          };
        }),
      prop: (rows) =>
        Effect.sync(() => {
          const code = Arr.join(
            Arr.map(
              rows,
              (r) => (r.read ? READS : WRITES)[r.form]?.(r.target) ?? ""
            ),
            "\n"
          );
          assert.deepStrictEqual(
            linesOf(code),
            Arr.flatMap(rows, (r, i) => (r.read ? [i + 1] : [])),
            code
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testMixedFileLines = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0001,
      runs: 1_500,
      gen: (t) =>
        Arr.makeBy(t.int(1, 12), () => {
          const loud = t.int(0, 2) === 0;
          return {
            loud,
            code: loud
              ? (t.pick(LOUD) ?? LOUD[0])
              : (t.pick(QUIET) ?? QUIET[0]),
          };
        }),
      prop: (rows) =>
        Effect.sync(() => {
          const source = Arr.join(
            Arr.map(rows, (r) => `{ ${r.code} }`),
            "\n"
          );
          const topLevel = Arr.join(
            Arr.map(rows, (r) => r.code),
            "\n"
          );
          const wanted = Arr.flatMap(rows, (r, i) => (r.loud ? [i + 1] : []));
          const usesModules = Arr.some(rows, (r) =>
            /^(?:import|export)/u.test(r.code)
          );
          const text = usesModules ? topLevel : source;
          assert.deepStrictEqual(linesOf(text, "a.mts"), wanted, text);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
