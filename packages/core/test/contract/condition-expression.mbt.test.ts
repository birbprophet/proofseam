import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { conditionRefused } from "../../src/contract/condition-expression.ts";
import type { Tape } from "../tape-replay.ts";

type Scalar = string | number | boolean | null;
const LITERALS = [
  ["true", true],
  ["false", false],
  ["null", null],
  ["0", 0],
  ["1", 1],
  ["-2.5", -2.5],
  ["0x10", 16],
  ["1e1", 10],
  ["NaN", Number.NaN],
  ["Infinity", Number.POSITIVE_INFINITY],
  ["''", ""],
  ["'a'", "a"],
  ["'A'", "A"],
  ["'b'", "b"],
  ["'_'", "_"],
  ["'1'", "1"],
  ["' 0x10 '", " 0x10 "],
  ["'Infinity'", "Infinity"],
  ["'it''s'", "it's"],
  ["'false'", "false"],
  ["always()", true],
  ["ALWAYS( )", true],
  ["never()", false],
] as const satisfies ReadonlyArray<readonly [string, Scalar]>;
const UNICODE = [
  ["'ß'", "ß"],
  ["'SS'", "SS"],
  ["'ı'", "ı"],
  ["'I'", "I"],
  ["'É'", "É"],
  ["'é'", "é"],
  ["'\u00a01'", "\u00a01"],
] as const satisfies ReadonlyArray<readonly [string, Scalar]>;
const CONSTANTS = [...LITERALS, ...UNICODE];
const OPEN = [
  "github.ref",
  "matrix.shard['lean']",
  "needs.*.result",
  "success()",
  "failure()",
  "cancelled()",
  "contains('a', 'b')",
  "fromJSON('[1]')[0]",
  "always().x",
] as const;
const BOOLEANS = new Set<string>(["success()", "failure()", "cancelled()"]);
const VALUES: ReadonlyArray<Scalar> = [true, false, "", "a", 0, 1, null];
const BINARY = ["||", "&&", "==", "!=", "<", "<=", ">", ">="] as const;
type Operator = (typeof BINARY)[number];
const RANK: Readonly<Record<Operator, number>> = {
  "||": 1,
  "&&": 2,
  "==": 3,
  "!=": 3,
  "<": 4,
  "<=": 4,
  ">": 4,
  ">=": 4,
};

type Tree =
  | { readonly tag: "literal"; readonly index: number }
  | { readonly tag: "open"; readonly index: number }
  | { readonly tag: "not"; readonly of: Tree }
  | {
      readonly tag: "binary";
      readonly operator: Operator;
      readonly left: Tree;
      readonly right: Tree;
    };

const draw = (t: Tape, depth: number, open: boolean): Tree => {
  const kind = depth === 0 ? 0 : t.int(0, 4);
  if (kind >= 2)
    return {
      tag: "binary",
      operator: t.pick(BINARY) ?? "&&",
      left: draw(t, depth - 1, open),
      right: draw(t, depth - 1, open),
    };
  if (kind === 1) return { tag: "not", of: draw(t, depth - 1, open) };
  return open && t.int(0, 2) === 0
    ? { tag: "open", index: t.int(0, OPEN.length - 1) }
    : {
        tag: "literal",
        index: t.int(0, (open ? CONSTANTS : LITERALS).length - 1),
      };
};
const render = (tree: Tree, outer = 0): string => {
  if (tree.tag === "literal") return CONSTANTS[tree.index]?.[0] ?? "";
  if (tree.tag === "open") return OPEN[tree.index] ?? "";
  if (tree.tag === "not") return `!${render(tree.of, 9)}`;
  const rank = RANK[tree.operator];
  const text = `${render(tree.left, rank)} ${tree.operator} ${render(tree.right, rank + 1)}`;
  return rank < outer ? `(${text})` : text;
};

const truthy = (v: Scalar) =>
  v !== null && v !== false && v !== "" && v !== 0 && !Number.isNaN(v);
const toNumber = (v: Scalar): number =>
  typeof v === "string" && Str.trim(v) !== "" ? Number(v) : Number(v ?? 0);
const ordinal = (text: string): string =>
  Arr.join(
    Arr.map(Str.split("")(text), (ch) => {
      const upper = Str.toUpperCase(ch);
      return upper.length === 1 ? upper : ch;
    }),
    ""
  );
const relate = (operator: Operator, l: Scalar, r: Scalar): boolean => {
  const texts = typeof l === "string" && typeof r === "string";
  const [a, b] = texts ? [ordinal(l), ordinal(r)] : [toNumber(l), toNumber(r)];
  return {
    "==": a === b,
    "!=": a !== b,
    "<": a < b,
    "<=": a <= b,
    ">": a > b,
    ">=": a >= b,
    "&&": false,
    "||": false,
  }[operator];
};
const run = (tree: Tree, world: ReadonlyArray<Scalar>): Scalar => {
  if (tree.tag === "literal") return CONSTANTS[tree.index]?.[1] ?? null;
  if (tree.tag === "open") return world[tree.index] ?? null;
  if (tree.tag === "not") return !truthy(run(tree.of, world));
  const left = run(tree.left, world);
  if (tree.operator === "&&")
    return truthy(left) ? run(tree.right, world) : left;
  if (tree.operator === "||")
    return truthy(left) ? left : run(tree.right, world);
  return relate(tree.operator, left, run(tree.right, world));
};

it.effect(
  "a condition over constants is refused exactly when a reference evaluator finds it falsy",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x256_0005,
        runs: 4000,
        gen: (t) => ({ tree: draw(t, 3, false), wrap: t.int(0, 1) === 1 }),
        prop: ({ tree, wrap }) =>
          Effect.sync(() => {
            const text = render(tree);
            const never = !truthy(run(tree, []));
            seen.add(String(never));
            assert.strictEqual(
              conditionRefused(wrap ? `\${{ ${text} }}` : text),
              never,
              text
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["true", "false"]);
    }),
  30_000
);

it.effect(
  "a condition with unknowns is refused only when no sampled values make it hold",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x256_0006,
        runs: 4000,
        gen: (t) => ({
          tree: draw(t, 3, true),
          worlds: Arr.makeBy(20, () =>
            Arr.map(OPEN, (name) =>
              BOOLEANS.has(name) ? t.int(0, 1) === 1 : (t.pick(VALUES) ?? null)
            )
          ),
        }),
        prop: ({ tree, worlds }) =>
          Effect.sync(() => {
            const text = render(tree);
            const never = conditionRefused(text);
            seen.add(String(never));
            if (never)
              for (const world of worlds)
                assert.isFalse(truthy(run(tree, world)), text);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["true", "false"]);
    }),
  30_000
);

const nest = (depth: number, inner: string) =>
  `${Str.repeat(depth)("(")}${inner}${Str.repeat(depth)(")")}`;
const choices = (count: number, last: string) =>
  `(${Arr.join(
    [...Arr.makeBy(count, (k) => `success() && 'v${String(k)}'`), last],
    " || "
  )})`;
const EXAMPLES = {
  refused: [
    "",
    "${{ }}",
    "${{ 1 == 2 }}",
    "${{ 'a' == 'b' }}",
    "${{ !true }}",
    "${{ true && false }}",
    "${{ 1 > 2 }}",
    "1==2",
    "never()",
    "!always()",
    "github.ref == 'x' && false",
    "false && github.ref",
    "!(github.ref || true)",
    "(github.ref && 0) || ''",
    "(github.ref && false) == true",
    "(github.ref && false) > 0",
    "(github.ref && 'a') == 'b'",
    "(github.ref && null) != 0 && (github.ref && '') == 1",
    "!github.ref == 2",
    "(github.ref == 'x') == 'y'",
    "success() == 2",
    "failure() == 'a'",
    "Cancelled() > 1",
    "'a' != 'A'",
    "'_' < 'a'",
    "'ß' && false",
    "!'ß'",
    "'0x7fffffe' == 1",
    "0xfffffff == 1",
    `${choices(15, "false")} == 'x'`,
    `!${choices(15, "(success() && 'a' || 'b')")}`,
    "(success() || 0) == 2",
    "(success() && 3) == 4",
    "!(success() || 1)",
    nest(50, "false"),
    nest(51, "true"),
    `0xffffffff == -1 || ${nest(51, "true")}`,
    `true || @ ${nest(51, "true")}`,
    `'open ${nest(51, "true")}`,
    `${Str.repeat(51)("!")}true`,
    `${Str.repeat(26)("!(")}true`,
    `!github.ref != ${nest(51, "true")}`,
    `${Str.repeat(51)("x[")}0`,
  ],
  open: [
    "always()",
    "success() || failure()",
    "github.ref",
    "!github.ref",
    "github.ref || false",
    "'false'",
    "'a' == 'A'",
    "always(1) == 2",
    "always",
    "1 ==",
    "1 2",
    "(false",
    "false)",
    "false @",
    "github.",
    "${{ false }} x",
    "x[false",
    "f(false",
    "(github.ref && false) == false",
    "(github.ref && false) != false",
    "(github.ref || true) == false",
    "(github.ref || 'a') == ''",
    "(success() || github.ref) == 2",
    "(success() && github.ref) == 2",
    "(success() && 3) == 3",
    "(success() || 3) == 3",
    "success(1) == 2",
    `${choices(16, "false")} == 'x'`,
    choices(16, "false"),
    "github.ref != github.ref",
    "failure() && success()",
    "'ß' != 'SS'",
    "'ß' == 'SS'",
    "'SS' != 'ß'",
    "'é' != 'É'",
    "'ı' == 'I'",
    "'\u00a01' == 1",
    "'\ufeff' != 0",
    "0xffffffff == -1",
    "'0xffffffff' == -1",
    "'0Xg' == 1",
    "0o37777777777 == -1",
    "contains('a', 'b')",
    nest(50, "true"),
    nest(50, "1 != 2"),
    `0xffffffff == -1 || ${nest(50, "true")}`,
    `'${nest(51, "it''s")}'`,
    Arr.join(
      Arr.makeBy(60, () => "!github.ref"),
      " || "
    ),
    Arr.join(
      Arr.makeBy(60, () => "(github.ref) != 1"),
      " || "
    ),
    `${Str.repeat(50)("!")}true`,
  ],
} as const;

it.effect(
  "documented constant conditions are refused, and open or malformed ones are left to the pin",
  () =>
    Effect.gen(function* () {
      for (const kind of ["refused", "open"] as const) {
        const verdict = yield* exhaustive({
          axes: { text: EXAMPLES[kind] },
          prop: ({ text }) =>
            Effect.sync(() =>
              assert.strictEqual(
                conditionRefused(text),
                kind === "refused",
                text
              )
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }
    }),
  30_000
);
