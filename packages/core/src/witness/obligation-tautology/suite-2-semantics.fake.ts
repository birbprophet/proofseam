import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  ARRANGED,
  claimsEnd,
  FACTS,
  hostileOps,
  INHERITED,
  LOOKUPS,
  LOSSES,
  MAYBE,
  MEMBERS,
  NAMES,
  OBSERVED,
  OWNERS,
  READS,
  RECEIVERS,
  TRAPS,
  USES,
} from "./hostile-fixtures.fake.ts";
import {
  commutesInJs,
  DECLARED,
  ERASERS,
  FLAGS,
  FREE,
  HOLDERS,
  IDENTITIES,
  type Length,
  LENGTH_CHECKS,
  type LengthCheck,
  LENGTHS,
  logicOps,
  LOOSE_CHECKS,
  LOOSE_FORMS,
  OPERANDS,
  OPERATORS,
  ORDERS,
  PRIMITIVES,
  showLength,
  showLogic,
  showMixed,
  showPrimitive,
  STEADY,
  STRICT_FORMS,
} from "./logic-mixed.fake.ts";
import {
  CIRCULAR,
  IMPORTS,
  it,
  prop,
  scan,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { genLogic, genMixed, mixedValue, resized, truthOf } = logicOps;

const { falsified } = hostileOps;

it.effect(
  "treats a proven comparison and a plain literal alike under every operator and allocation order",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          order: ORDERS,
          op: R.keys(OPERATORS),
          swapLeft: [false, true],
          swapRight: [false, true],
        },
        prop: ({ order, op, swapLeft, swapRight }) =>
          Effect.sync(() => {
            const side = (name: string, swap: boolean) => {
              const [a, b] = swap ? [name, "x"] : ["x", name];
              return op === "is"
                ? `Object.is(${a}, ${b})`
                : `(${a} ${op} ${b})`;
            };
            const setup = Arr.map(
              Str.split(" ")(order),
              (name) => DECLARED.get(name) ?? ""
            );
            const source = `${IMPORTS}${prop(
              `const m = { r: target };\n${Arr.join(setup, "\n")}\nassert(${side("ok", swapLeft)} === ${side("flag", swapRight)});`
            )}`;
            const found = Arr.map(scan(source), (f) => f.code);
            const expected = swapLeft === swapRight || commutesInJs(op);
            assert.strictEqual(found.length, expected ? 1 : 0, source);
            if (expected) assert.include([CIRCULAR, VACUOUS], found[0], source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          made: ARRANGED,
          seen: OBSERVED,
          value: ["0", "1", "2", "3", "9", "undefined"],
        },
        prop: ({ made, seen, value }) =>
          Effect.sync(() => {
            const program = `${made} ${seen} const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 24), source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "follows JavaScript when an array, a record, or an unknown value has its length assigned",
  () =>
    Effect.gen(function* () {
      let completedReached = 0;
      let completedNonConstant = 0;
      let completedUnproven = 0;
      let completedPositive = 0;
      const verdict = yield* exhaustive({
        axes: {
          size: LENGTHS,
          free: [false, true],
          holder: R.keys(HOLDERS),
          check: R.keys(LENGTH_CHECKS),
          erased: [false, true],
        },
        prop: ({ size, free, holder, check, erased }) =>
          Effect.sync(() => {
            const { source: made, make } = HOLDERS[holder];
            const holds: LengthCheck = LENGTH_CHECKS[check];
            const outcomes = (sizes: ReadonlyArray<Length>) =>
              Arr.flatMap(make, (one) =>
                Arr.flatMap(sizes, (v) =>
                  Option.match(resized(one, v), {
                    onNone: () => [],
                    onSome: (xs) => [holds(xs, v)],
                  })
                )
              );
            const every = Arr.every(outcomes(LENGTHS), (held) => held);
            const reached = outcomes([size]);
            const constant = free ? every : Arr.every(reached, (held) => held);
            const source = `${IMPORTS}${prop(`const m = { r: ${free ? "f(2)" : showLength(size)} };
${erased ? ERASERS[0] : ""}\nconst size = m.r; const xs = ${made}; xs.length = size;
assert(${check});`)}`;
            const found = Arr.map(scan(source), (f) => f.code);
            if (reached.length > 0) {
              if (!constant) {
                assert.deepStrictEqual(found, [], source);
                completedNonConstant += 1;
              }
              const unproven = erased && !every;
              if (unproven) {
                assert.notInclude(found, CIRCULAR, source);
                assert.notInclude(found, VACUOUS, source);
                completedUnproven += 1;
              }
              const dropped = unproven && check === "xs[1] === undefined";
              if (!free && holder !== "unknown" && constant && !dropped) {
                assert.strictEqual(found.length, 1, source);
                assert.strictEqual(found[0] === UNRESOLVED, unproven, source);
                completedPositive += 1;
              }
              completedReached += 1;
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completedReached, 720);
      assert.strictEqual(completedNonConstant, 524);
      assert.strictEqual(completedUnproven, 308);
      assert.strictEqual(completedPositive, 93);
    }),
  30_000
);

it.effect(
  "claims a Boolean expression only when its truth table is constantly true, and keeps claims through identities",
  () =>
    Effect.gen(function* () {
      const rows = Arr.makeBy(2 ** FREE, (row) => row);
      const seen = { claimed: 0, falsifiable: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0008,
        runs: 400,
        gen: (t) => ({
          logic: genLogic(t, 3),
          wraps: Arr.makeBy(
            t.int(1, 5),
            () => t.pick(IDENTITIES) ?? ((e: string) => e)
          ),
          steps: Arr.makeBy(t.int(0, 4), () => t.pick(STEADY) ?? STEADY[0]),
          erase: t.pick(ERASERS) ?? ERASERS[0],
          returned: t.int(0, 1) === 0,
        }),
        prop: ({ logic, wraps, steps, erase, returned }) =>
          Effect.sync(() => {
            const held = "const m = { r: target };";
            const free = Arr.join(
              Arr.makeBy(FREE, (n) => `const u${n} = ext(${n});`),
              " "
            );
            const codes = (setup: string, e: string) => {
              const kept = `let ok = ${e}; ${Arr.join(steps, " ")}`;
              const last = returned
                ? `assert(ext(target) === 1); ${kept} return ok;`
                : `${kept} assert(ok);`;
              const source = `${IMPORTS}${prop(`${setup}\n${free}\n${last}`)}`;
              return {
                source,
                found: Arr.map(scan(source), (f) => f.code),
              };
            };
            const shown = codes(held, showLogic(logic));
            const constant = Arr.every(rows, (row) => truthOf(logic, row));
            const claimed = shown.found.length > 0;
            assert.isFalse(claimed && !constant, shown.source);
            if (claimed) seen.claimed += 1;
            if (!constant) seen.falsifiable += 1;
            const wrap = (e: string) =>
              Arr.reduce(wraps, e, (inner, f) => f(inner));
            const kept = codes(held, wrap("(m.r === target)"));
            assert.strictEqual(kept.found.length, 1, kept.source);
            assert.include([CIRCULAR, VACUOUS], kept.found[0], kept.source);
            const lost = codes(`${held} ${erase}`, wrap("(m.r === target)"));
            assert.deepStrictEqual(lost.found, [UNRESOLVED], lost.source);
            const real = codes(held, wrap("(u0 === target)"));
            assert.deepStrictEqual(real.found, [], real.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsifiable), 40);
    }),
  30_000
);

it.effect(
  "runs a getter or setter that any read or write might reach",
  () =>
    Effect.gen(function* () {
      const seen = { falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          trap: TRAPS,
          loss: LOSSES,
          use: USES,
          captured: [false, true],
        },
        prop: ({ trap, loss, use, captured }) =>
          Effect.sync(() => {
            const program = `const m = { r: target }; ${trap} ${loss}
const k = ${captured ? "m.r" : "target"}; ${use}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(
              Str.replace(
                "expect(w).toEqual(1)",
                "assert.deepStrictEqual(w, 1)"
              )(program),
              claimed ? 12 : 3
            );
            assert.isFalse(claimed && wrong, source);
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.falsified, 500);
    }),
  30_000
);

it.effect(
  "never mistakes a property name for the bookkeeping of another property",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { name: NAMES, read: READS, split: [false, true] },
        prop: ({ name, read, split }) =>
          Effect.sync(() => {
            const key = split
              ? `"${Str.slice(0, 1)(name)}" + "${Str.slice(1)(name)}"`
              : `"${name}"`;
            const program = `const w = { [${key}]: target };
const m = { r: ${read} }; const k = target;`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 6), source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "never reads an inherited property as undefined where a branch may leave it unset",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          owner: OWNERS,
          maybe: MAYBE,
          name: INHERITED,
          lookup: LOOKUPS,
        },
        prop: ({ owner, maybe, name, lookup }) =>
          Effect.sync(() => {
            const named = Str.replaceAll("#", name);
            const program = `${owner} ${named(maybe)}
const m = { r: ${named(lookup)} }; const k = undefined;`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 24 : 4);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 20);
    }),
  30_000
);

it.effect(
  "claims an assertion over operands of any type only when JavaScript makes it hold for every input",
  () =>
    Effect.gen(function* () {
      const flags = Arr.makeBy(2 ** FLAGS.length, (row) => row);
      const rows = Arr.flatMap(OPERANDS, (a) =>
        Arr.map(OPERANDS, (b) => [a, b] as const)
      );
      const seen = { claimed: 0, truthyOnly: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_000b,
        runs: 150,
        gen: (t) => {
          const plain = t.int(0, 2) === 0;
          return {
            plain,
            e: genMixed(t, 3, plain),
            wanted: t.int(0, 1) === 0,
          };
        },
        prop: ({ plain, e, wanted }) =>
          Effect.sync(() => {
            const outcomes = Arr.flatMap(rows, (row) =>
              Arr.map(flags, (bits) => mixedValue(e, row, bits))
            );
            const claims = (check: string) => {
              const source = `${IMPORTS}${prop(`const v0 = f(0); const v1 = f(1);
const w0 = f(2); const w1 = f(3); const w2 = f(4);
const e = ${showMixed(e)};\n${check}`)}`;
              return { source, claimed: scan(source).length > 0 };
            };
            const truthy = claims(wanted ? "assert(e);" : "assert(!e);");
            const doubled = claims(`assert.strictEqual(!!e, ${wanted});`);
            assert.strictEqual(doubled.claimed, truthy.claimed, doubled.source);
            for (const [at, [form, holds]] of [
              ...STRICT_FORMS,
              ...LOOSE_FORMS,
            ].entries()) {
              const { source, claimed } = claims(form(wanted));
              const constant = Arr.every(outcomes, (v) => holds(v, wanted));
              assert.isFalse(claimed && !constant, source);
              if (plain && at < STRICT_FORMS.length)
                assert.strictEqual(claimed, truthy.claimed, source);
              if (claimed) seen.claimed += 1;
              if (truthy.claimed && !constant) seen.truthyOnly += 1;
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.truthyOnly), 50);
    }),
  30_000
);

it.effect(
  "copies fields in the order that JavaScript lists own keys",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0 };
      const verdict = yield* exhaustive({
        axes: {
          first: MEMBERS,
          second: MEMBERS,
          receiver: RECEIVERS,
          fact: FACTS,
        },
        prop: ({ first, second, receiver, fact }) =>
          Effect.sync(() => {
            const [read, value] = Str.split(" === ")(fact);
            const made = Str.replace("#", `{ ${first}, ${second} }`)(receiver);
            const program = `${made}
const m = { r: ${read} }; const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 8), source);
            if (claimed) seen.claimed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.claimed, 150);
    }),
  30_000
);

it.effect(
  "claims a loose comparison of primitives exactly when the assertion library always accepts it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          check: R.keys(LOOSE_CHECKS),
          left: [...PRIMITIVES, "flag"] as const,
          right: PRIMITIVES,
        },
        prop: ({ check, left, right }) =>
          Effect.sync(() => {
            const flag = left === "flag";
            const inputs = flag ? [true, false] : [left];
            const constant = Arr.every(inputs, (x) =>
              LOOSE_CHECKS[check](x, right)
            );
            const source = `${IMPORTS}${prop(`const a = ${flag ? "f(1) < 1" : showPrimitive(left)};
const b = ${showPrimitive(right)}; ${check}`)}`;
            assert.strictEqual(scan(source).length > 0, constant, source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
