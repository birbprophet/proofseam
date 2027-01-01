import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { collectDiagnostics } from "../dx.ts";
import * as W from "../obligation-tautology.ts";
import {
  claimsEnd,
  CLONES,
  coerces,
  COPIED,
  hostileOps,
  PRESENCE,
  SURFACES,
} from "./hostile-fixtures.fake.ts";
import {
  type Cell,
  COERCIBLES,
  ERASERS,
  GROWTH,
  LOOSE_CHECKS,
  STRICT_CHECKS,
} from "./logic-mixed.fake.ts";
import { LOST, NEGATIVE_A } from "./negative-a.fake.ts";
import { NEGATIVE_B } from "./negative-b.fake.ts";
import { POSITIVE_A } from "./positive-a.fake.ts";
import { POSITIVE_B } from "./positive-b.fake.ts";
import { POSITIVE_C } from "./positive-c.fake.ts";
import {
  CIRCULAR,
  IMPORTS,
  it,
  MARK,
  OPEN_MARK,
  prop,
  scan,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { caseAt, steps } = sharedOps;

const { falsified } = hostileOps;

const POSITIVE = [...POSITIVE_A, ...POSITIVE_B, ...POSITIVE_C];
const NEGATIVE = [...NEGATIVE_A, ...NEGATIVE_B];

it.effect(
  "makes no claim about an object that a container may still reach after losing track of its fields",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { lost: LOST, captured: [false, true] },
        prop: ({ lost, captured }) =>
          Effect.sync(() => {
            const source = `${IMPORTS}${prop(`const m = { r: target };
const k = ${captured ? "m.r" : "target"}; ${lost}\nassert(m.r === k);`)}`;
            const found = Arr.map(scan(source), ({ code }) => code);
            assert.notInclude(found, CIRCULAR, source);
            assert.notInclude(found, VACUOUS, source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

const negativeCases = ({
  start,
  runs,
}: {
  readonly start: number;
  readonly runs: number;
}) =>
  checkTapeRuns({
    seed: 0x0246_0002 + start,
    runs,
    concurrency: 1,
    gen: (t, run) => ({
      make: caseAt(NEGATIVE, start + run),
      depth: t.int(1, 6),
    }),
    prop: ({ make, depth }) =>
      Effect.sync(() => {
        const source = `${IMPORTS}${make(depth)}`;
        assert.deepStrictEqual(scan(source), [], source);
      }),
  });

it.effect(
  "accepts falsifiable obligations that share the syntax of a tautology",
  () => negativeCases({ start: 0, runs: NEGATIVE.length * 2 }),
  30_000
);
it.effect(
  "checks representative falsifiable obligations at their replay seeds",
  () =>
    Effect.forEach(
      [0, 1, 4, 31, 38, 48, 62, 67, 73, 82, 102, 136],
      (start) => negativeCases({ start, runs: 1 }),
      { concurrency: 1, discard: true }
    ),
  30_000
);

const positiveCases = ({
  start,
  runs,
}: {
  readonly start: number;
  readonly runs: number;
}) =>
  checkTapeRuns({
    seed: 0x0246_0001 + start,
    runs,
    concurrency: 1,
    gen: (t, run) => ({
      entry: caseAt(POSITIVE, start + run),
      depth: t.int(1, 6),
      pad: t.int(0, 5),
    }),
    prop: ({ entry, depth, pad }) =>
      Effect.sync(() => {
        const [code, make] = entry;
        const marked = `${IMPORTS}${Str.repeat(pad)("\n")}${make(depth)}`;
        const lineAt = (mark: string) =>
          Arr.findFirstIndex(Str.split("\n")(marked), Str.includes(mark)).pipe(
            Option.map(Num.increment)
          );
        const [at, open] = [lineAt(MARK), lineAt(OPEN_MARK)];
        const source = Str.replace(
          OPEN_MARK,
          ""
        )(Str.replace(MARK, "")(marked));
        assert.isTrue(Option.isSome(at), marked);
        const key = (f: {
          readonly code: string;
          readonly line: number | undefined;
        }) => `${f.code}:${String(f.line)}`;
        assert.deepStrictEqual(
          Arr.sort(Arr.map(scan(source), key), Order.String),
          Arr.sort(
            [
              ...Arr.map(Option.toArray(at), (line) => key({ code, line })),
              ...Arr.map(Option.toArray(open), (line) =>
                key({ code: UNRESOLVED, line })
              ),
            ],
            Order.String
          ),
          source
        );
      }),
  });

it.effect(
  "flags every circular and vacuous obligation form at its exact line through random alias depths",
  () => positiveCases({ start: 0, runs: POSITIVE.length * 2 }),
  30_000
);
it.effect(
  "checks representative circular and vacuous obligations at their replay seeds",
  () =>
    Effect.forEach(
      [
        8, 21, 32, 34, 50, 53, 55, 69, 71, 76, 78, 80, 84, 114, 142, 145, 151,
        169, 186,
      ],
      (start) => positiveCases({ start, runs: 1 }),
      { concurrency: 1, discard: true }
    ),
  30_000
);

it.effect(
  "fails closed on unparsable and over-budget obligation files and gates analyze runs",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0246_0005,
        runs: 24,
        gen: (t) => ({
          cut: t.pick(["{", "(", "const = 1;", "`"]) ?? "{",
          head:
            t.pick([
              IMPORTS,
              "const plain = 1;\n",
              'import { runs } from "./helper.ts";\nruns({ gen: (t) => t.int(0, 9), prop: (x) => { ',
              'runs({ "g\\x65n": (t) => 1, ["prop"]: (x) => { ',
            ]) ?? IMPORTS,
        }),
        prop: ({ cut, head }) =>
          Effect.sync(() => {
            const source = `${head}${cut}`;
            assert.deepStrictEqual(
              scan(source),
              [{ code: UNRESOLVED, line: 1 }],
              source
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
  () =>
    checkTapeRuns({
      seed: 0x0246_0006,
      runs: SURFACES.length * 4,
      concurrency: 1,
      gen: (t, run) => ({
        surface: caseAt(SURFACES, run),
        depth: t.int(3, 5),
      }),
      prop: ({ surface, depth }) =>
        Effect.sync(() => {
          const { filename = "suite.mbt.test.ts", ...rest } = surface;
          const source = rest.source(depth);
          assert.deepStrictEqual(
            Arr.map(collectDiagnostics({ source, filename }), (f) => f.code),
            rest.codes,
            source
          );
          for (const [workLimit, kinds] of rest.limits ?? [])
            assert.deepStrictEqual(
              Arr.map(
                W.detectTautologicalObligations({
                  filename,
                  source,
                  workLimit,
                }),
                (f) => f.kind
              ),
              kinds
            );
        }),
    }),
  30_000
);

it.effect(
  "copies a property that may be absent only where JavaScript always copies it",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: { made: PRESENCE, clone: CLONES, fact: COPIED },
        prop: ({ made, clone, fact }) =>
          Effect.sync(() => {
            const [read, value] = Str.split(" === ")(fact);
            const program = `${made} ${clone}
const m = { r: ${read} }; const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, 24);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 40);
    }),
  30_000
);

it.effect(
  "keeps an alias claim after an assertion only when running that assertion changes no state",
  () =>
    Effect.gen(function* () {
      const checks = { ...LOOSE_CHECKS, ...STRICT_CHECKS };
      const seen = { changed: 0, kept: 0 };
      const verdict = yield* exhaustive({
        axes: {
          made: R.keys(COERCIBLES),
          check: R.keys(checks),
          right: [2, "1"] as const,
          swap: [false, true],
          captured: [false, true],
        },
        prop: ({ made, check, right, swap, captured }) =>
          Effect.sync(() => {
            const m: Cell = { r: 1 };
            const make: (cell: Cell) => unknown = COERCIBLES[made];
            const o = make(m);
            const reached = swap
              ? checks[check](right, o)
              : checks[check](o, right);
            if (!reached) return;
            const shown = JSON.stringify(right);
            const [a, b] = swap ? [shown, "o"] : ["o", shown];
            const source = `${IMPORTS}${prop(`const m = { r: target }; ${made}
const a = ${a}; const b = ${b}; const k = ${captured ? "m.r" : "target"}; ${check}
assert(m.r === k);`)}`;
            const end = Str.split("\n")(source).length - 1;
            const found = Arr.map(
              Arr.filter(scan(source), ({ line }) => line === end),
              ({ code }) => code
            );
            const changed = m.r !== 1;
            if (changed) assert.notInclude(found, CIRCULAR, source);
            if (changed) assert.notInclude(found, VACUOUS, source);
            const strict = Str.includes("trictEqual")(check);
            if ((strict && captured) || !coerces(make))
              assert.deepStrictEqual(found, [CIRCULAR], source);
            seen[changed ? "changed" : "kept"] += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.changed, seen.kept), 40);
    }),
  30_000
);

it.effect(
  "resolves values that double in size at every step within a work limit that grows linearly",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0246_000a,
        runs: 24,
        gen: (t) => ({
          growth: t.pick(R.keys(GROWTH)) ?? "sum",
          count: t.int(30, 80),
          erase: t.pick(ERASERS) ?? ERASERS[0],
        }),
        prop: ({ growth, count, erase }) =>
          Effect.sync(() => {
            const tuple = growth === "tuple";
            const rounds = tuple ? 8 : count;
            const compare = tuple
              ? "assert.deepStrictEqual(x, y);"
              : "assert(x === y);";
            const check = (setup: string, from: string, workLimit: number) => {
              const wrap = tuple ? `[${from}]` : from;
              const source = `${IMPORTS}${prop(`const m = { r: target }; ${setup}
let x = ${wrap}; let y = ${tuple ? "[target]" : "target"};
${steps(rounds, GROWTH[growth])}\n${compare}`)}`;
              const found = W.detectTautologicalObligations({
                filename: "suite.mbt.test.ts",
                source,
                workLimit,
              });
              return {
                source,
                found: Arr.map(found, (f) => f.kind),
                at: found[0]?.offset,
              };
            };
            const limit = 200_000;
            const erased = check(erase, "m.r", limit);
            assert.deepStrictEqual(erased.found, ["unresolved"], erased.source);
            assert.notStrictEqual(erased.at, 0, erased.source);
            const kept = check("", "m.r", limit);
            assert.strictEqual(kept.found.length, 1, kept.source);
            assert.notStrictEqual(kept.found[0], "unresolved", kept.source);
            const real = check(erase, "ext(1)", limit);
            assert.deepStrictEqual(real.found, [], real.source);
            if (tuple) {
              const converted = W.detectTautologicalObligations({
                filename: "suite.mbt.test.ts",
                source: `${IMPORTS}${prop(`const m = { r: target }; let x = [1];
let y = x;\n${steps(rounds, GROWTH.tuple)}\nconst z = x + 1; assert(m.r === target);`)}`,
                workLimit: limit,
              });
              assert.deepStrictEqual(
                Arr.map(converted, (f) => f.kind),
                ["circular-alias"]
              );
            }
            const chained = (step: string) =>
              Arr.map(
                W.detectTautologicalObligations({
                  filename: "suite.mbt.test.ts",
                  source: `${IMPORTS}${prop(
                    `let a = ext(0) < 1;\n${steps(count + 70, step)}\nassert(a);`
                  )}`,
                  workLimit: 10_000,
                }),
                (f) => f.kind
              );
            assert.deepStrictEqual(chained("a = ext(1) < 1;"), []);
            assert.deepStrictEqual(chained("a = a && ext(1) < 1;"), [
              "unresolved",
            ]);
            const starved = check(erase, "m.r", 50);
            assert.deepStrictEqual(
              starved.found,
              ["unresolved"],
              starved.source
            );
            assert.strictEqual(starved.at, 0, starved.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
