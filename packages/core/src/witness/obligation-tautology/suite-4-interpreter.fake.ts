import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import * as W from "../obligation-tautology.ts";
import {
  claimsEnd,
  COPIES,
  hostileOps,
  SETTERS,
  SOURCES,
} from "./hostile-fixtures.fake.ts";
import {
  interpreterOps,
  PRELUDE,
  showBody,
  showExpr,
} from "./interpreter.fake.ts";
import {
  CIRCULAR,
  IMPORTS,
  it,
  last,
  prop,
  scan,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { chain, tape } = sharedOps;

const { genBody, genExpr, interpret } = interpreterOps;

const { falsified } = hostileOps;

it.effect(
  "never flags an equality that an independent interpreter can falsify, and always flags its alias chain",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0, falsified: 0, circular: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0003,
        runs: 500,
        gen: (t) => ({
          body: genBody(t, 2),
          left: genExpr(t, 1),
          right: genExpr(t, 1),
          depth: t.int(1, 4),
          seed: t.next(),
          viaTape: t.int(0, 1) === 0,
        }),
        prop: ({ body, left, right, depth, seed, viaTape }) =>
          Effect.sync(() => {
            const wrap = (tail: string) => {
              const inner = `${PRELUDE}\n${showBody(body)}\n${tail}`;
              return `${IMPORTS}${
                viaTape
                  ? tape(
                      "return { target: t.big(), other: t.big() };",
                      `{ target, other }) => Effect.sync(() => {\n${inner}\n})`
                    )
                  : prop(inner)
              }`;
            };
            const direct = `assert.strictEqual(${showExpr(left)}, ${showExpr(right)});`;
            const source = wrap(direct);
            const flagged = Arr.some(
              scan(source),
              (f) => f.code !== UNRESOLVED
            );
            const outcomes = Arr.makeBy(16, (i) => {
              const [a, b] = interpret(body, [left, right], seed + i * 7919);
              return a === b;
            });
            const falsified = Arr.some(outcomes, (same) => !same);
            assert.isFalse(flagged && falsified, source);
            if (flagged) seen.flagged += 1;
            if (falsified) seen.falsified += 1;
            const subject = left.k === "field" ? showExpr(left) : "v1";
            const chained = wrap(
              `${chain(depth, subject)}assert.strictEqual(${last(depth)}, ${subject});`
            );
            const codes = Arr.map(scan(chained), (f) => f.code);
            assert.strictEqual(codes.length, 1, chained);
            const reshaped = Str.includes("defineProperty")(chained);
            assert.include(
              reshaped ? [CIRCULAR, VACUOUS, UNRESOLVED] : [CIRCULAR, VACUOUS],
              codes[0],
              chained
            );
            if (codes[0] === CIRCULAR) seen.circular += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 20);
      assert.isAtLeast(seen.falsified, 200);
      assert.isAtLeast(seen.circular, 300);
    }),
  30_000
);

const REENTRANT = Arr.map(
  [
    [
      '{ ...o0, ["__proto__"]: o2 }',
      "o2 = new Proxy(o1, {}); o0.c = () => { o2 = [o0[0], ...o1]; return v2; }; assert.strictEqual(o2.c, o2[0]);",
    ],
    [
      '{ ["__proto__"]: o0, get a() { o1.b = ext(v2); return v0; } }',
      "o0.length = o2; o2 = { b: v0 }; if (c()) { o2[v2] = o1[1]; } else { eq(o2, o2); } assert.strictEqual(o2[1], o0.b);",
    ],
    [
      "{ [v2]: [v0, o0], get a() { v2 = o2.a; return v0; } }",
      "o2 = c() ? o1 : o0; assert.strictEqual(o0[0], o2.c); assert.deepEqual(o2, o0);",
    ],
    [
      "{ set b(x) { v0 = o0.b; } }",
      "o0.__proto__ = o1; assert.strictEqual(o2[1], o0[1]);",
    ],
    [
      '{ ["__proto__"]: o0 }',
      "o0.a = () => { assert.deepEqual(o0, o1); return v0; }; o1.b = o1; assert.strictEqual(o1.b, o1.length); assert.deepEqual(o0, o0); return v0 === o0.a;",
    ],
    [
      "{ [v1]: o1[1], get a() { assert.deepEqual(o1, o2); return v0; } }",
      "o2.length = o1; assert.strictEqual(o2.length, o1.c);",
    ],
    [
      "{ [v0]: [v2, o0] }",
      'c() && (o2.length = () => { o1 = { ["__proto__"]: o1 }; return v1; }); ext(o1[1]); assert.strictEqual(o0.c, o2[0]);',
    ],
    [
      "{ a: o0.b, valueOf() { o2.c = v2; return 0; } }",
      "o2[v1] = c() ? o1 : o0; assert.strictEqual(o1.a, o2.length);",
    ],
    [
      "{ set c(x) { o1[0] = 1; }, get a() { eq(o0, o1); return v2; }, ...o0 }",
      "o2.length = o0; v2 = `${o2}`; assert.strictEqual(o0.a, o0.b);",
    ],
  ] as const,
  ([made, body]) =>
    `let v0 = target, v1 = other, v2 = v0; let o0 = { a: v0 }, o1 = ${made}, o2 = [v1];\n${body} assert.deepEqual(o0, o1); return v0 === o1.a;`
);
it.effect(
  "reaches the same findings at the same cost whether branches share state or copy it",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0 };
      const agree = (source: string) => {
        const analyze = (copiesEagerly: boolean, workLimit?: number) => {
          const results = W.detectTautologicalObligations({
            filename: "same.ts",
            source,
            workLimit,
            copiesEagerly,
          });
          assert.isFalse(
            Arr.some(results, (f) => f.refusal === true),
            source
          );
          return results;
        };
        const found = analyze(false, Number.POSITIVE_INFINITY);
        assert.isFalse(
          Arr.some(found, (f) => f.budget !== undefined),
          source
        );
        assert.deepStrictEqual(found, analyze(false), source);
        const isSpent = (copiesEagerly: boolean, limit: number) => {
          const results = analyze(copiesEagerly, limit);
          const spent = Arr.some(results, (f) => f.budget !== undefined);
          if (!spent) assert.deepStrictEqual(results, found, source);
          return spent;
        };
        assert.deepStrictEqual(found, analyze(true), source);
        let [low, high] = [0, 1 << 20];
        assert.isFalse(isSpent(false, high), source);
        assert.isFalse(isSpent(true, high), source);
        while (high - low > 1) {
          const middle = (low + high) >> 1;
          if (isSpent(false, middle)) low = middle;
          else high = middle;
        }
        assert.isTrue(isSpent(true, low), source);
        assert.isFalse(isSpent(true, high), source);
        if (found.length > 0) seen.flagged += 1;
      };
      const reentrant = yield* exhaustive({
        axes: { body: REENTRANT },
        prop: ({ body }) =>
          Effect.sync(() => {
            agree(`${IMPORTS}${prop(body)}`);
          }),
      });
      assert.strictEqual(reentrant._tag, "Passed", JSON.stringify(reentrant));
      const verdict = yield* checkTape({
        seed: 0x0222_0001,
        runs: 40,
        gen: (t) => {
          const [left, right] = [genExpr(t, 1), genExpr(t, 1)];
          const body = `${PRELUDE}\n${showBody(genBody(t, 3))}`;
          return `${IMPORTS}${prop(
            `${body}\nassert.strictEqual(v1, v1);\nassert.strictEqual(${showExpr(left)}, ${showExpr(right)});`
          )}`;
        },
        prop: (source) =>
          Effect.sync(() => {
            agree(source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 40);
    }),
  30_000
);

it.effect(
  "copies the characters of a string source through every setter they reach",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          setter: SETTERS,
          source: SOURCES,
          copy: COPIES,
          captured: [false, true],
        },
        prop: ({ setter, source: from, copy, captured }) =>
          Effect.sync(() => {
            const program = `const m = { r: target }; ${setter}
const k = ${captured ? "m.r" : "target"}; ${Str.replace("#", from)(copy)}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 12 : 3);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 60);
    }),
  30_000
);
