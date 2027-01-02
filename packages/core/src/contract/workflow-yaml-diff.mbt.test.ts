import * as fs from "node:fs";
import * as path from "node:path";
import { isDeepStrictEqual } from "node:util";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { parseWorkflowYaml } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import type { Tape } from "../tape-replay.fake.ts";
import { decodeReference } from "./workflow-yaml-oracle.fake.ts";

const agrees = (raw: string): boolean => {
  const actual = parseWorkflowYaml(raw);
  if (Result.isFailure(actual)) return false;
  const expected = decodeReference(raw);
  assert.isTrue(
    expected.ok && isDeepStrictEqual(actual.success, expected.value),
    `accepted input diverges from YAML 1.2: ${JSON.stringify({ raw, actual: actual.success, expected })}`
  );
  return true;
};

const LONG_KEY = Str.repeat(1024)("k");
const CASES = {
  accepted: [
    'k: "a\\n\\r\\t\\b\\f\\/\\\\\\"\\u0041\\u2028 z"\n',
    'k: "a \t# b"  # c\n',
    "k: 'it''s # \\n'\n",
    '"on": push\nk: { "a": 1, b: [x, \'y\', "z"], }\n',
    "k: [a, [b, {c: d}], -1, 1.50, null, ~, Yes, off]\n",
    "k: 0\nj: -0\ni: 12.5\nh: v1.0\ng: 1.2.3\nf: 0x\ne: 1e\n",
    "k: yes\nj: off\ni: True\nh: FALSE\ng: NULL\nf:\n",
    "a: b:c\nd: e#f\ng: http://h/#i\n",
    "---\nk: 1 # c\n# d\n",
    "k: v\r\nj: |\r\n  a\r\n  b\r\n",
    "k:\n- a\n-\n  b: 1\n  c: 2\n-   d: 1\n    e: 2\n",
    "k: |\n  a\n   b\n\n  c\n\n\nj: 1\n",
    "k: |-\n  a\n\n\nj: 1\n",
    "k: |+\n  a\n\n\nj: 1\n",
    "k: |+\n  a\n",
    "k: |+\n  a\n\n",
    "k: |+\n",
    "k: |\n\n",
    "k: |2-\n    a\n  b\n",
    "k: |-2 # c\n    a\n  b\n",
    "k: >\n  a\n  b\n\n  c\n\n\n  d\n",
    "k: >\n  a\n    b\n    c\n  d\n",
    "k: >\n  a\n\n    b\n\n\n  c\n",
    "k: >\n  a\n  \tb\n  c\n",
    "k: >\n\n\n  a\n  b\n",
    "k: >-\n  a\n   \n  b\n",
    "k: >+\n  a\n  b\n\n\n",
    "k: |-\n  a",
    "- |\n a\n# c\n- >-\n b\n",
    "k: |\n  # a\n  --- b\n  c: d\n",
    `${LONG_KEY}: 1\n`,
    `"${Str.slice(2)(LONG_KEY)}": 1\n`,
    '"1": a\n"true": b\n"null": c\n"__proto__": d\n',
  ],
  refused: [
    "k: |\u00a0# c\n  a\n",
    "k: |2-\u00a0# c\n  a\n",
    "k: 1e3\n",
    "k: +1\n",
    "k: 012\n",
    "k: -01.5\n",
    "k: 0x1F\n",
    "k: 0o17\n",
    "k: .5\n",
    "k: 1.\n",
    "k: -.inf\n",
    "k: .NaN\n",
    `k: 1${Str.repeat(400)("0")}\n`,
    "k: [1e3]\n",
    "1: a\n",
    "true: a\n",
    "Null: a\n",
    "1.0: a\n",
    "k: { 1: a }\n",
    "k: { FALSE: a }\n",
    "k: a\ufffeb\n",
    "k: a\uffffb\n",
    "\ufeffk: a\n",
    "k: a\u0085b\n",
    "k: a\u2028j: b\n",
    "k: a\rj: b\n",
    `k${LONG_KEY}: 1\n`,
    `"${LONG_KEY}": 1\n`,
    `"${Str.slice(2)(LONG_KEY)}" : 1\n`,
    "|1\n  a\n",
    "|\n---\n",
    ">\na\n... \n",
    "k: |\n  a",
    "k: |+\n  a",
    "k: |\n  a\n   ",
    "k: |\n    \n  a\n",
    "k: |\n\t\n  a\n",
    "k: |\n  a\n\t\n",
    "k: |\n  a\n \t\n",
    "k: |1\n   \n",
    "k: >1\n  a\n   \n",
    "- \tk: a\n",
    "k: a\n  b\n",
    "k: 'a\n  b'\n",
    'k: "a\\\n  b"\n',
    'k: "\\x41"\n',
    'k: "\\U00000041"\n',
    'k: "\\0"\n',
    'k: "\\ud800"\n',
    "k: !!str 1\n",
    "k: !!bool 'true'\n",
    "k: &a 1\n",
    "k: *a\n",
    "<<: { k: 1 }\n",
    "k: { a: 1, 'a': 2 }\n",
    'k: 1\n"k": 2\n',
    "k: 1\n---\nk: 2\n",
    "k: 1\n...\n",
    "%YAML 1.1\n---\nk: yes\n",
    "? k\n: 1\n",
    "- - a\n",
    "k: [a: b]\n",
    "k: [a,\n  b]\n",
  ],
} as const;

it.effect(
  "documented YAML 1.2 constructs are decoded as the reference parser does or refused",
  () =>
    Effect.gen(function* () {
      const completedKinds = new Set<string>();
      for (const kind of ["accepted", "refused"] as const) {
        const completed = new Set<string>();
        const verdict = yield* exhaustive({
          axes: { raw: CASES[kind] },
          prop: ({ raw }) =>
            Effect.sync(() => {
              assert.strictEqual(
                agrees(raw),
                kind === "accepted",
                JSON.stringify(raw)
              );
              completed.add(raw);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...completed], [...CASES[kind]], kind);
        completedKinds.add(kind);
      }
      assert.sameMembers([...completedKinds], ["accepted", "refused"]);
    }),
  30_000
);

const some = (t: Tape, xs: ReadonlyArray<string>): string => t.pick(xs) ?? "";

const POSITIONS = {
  blockKey: (node: string) => `${node}: build\n`,
  nestedKey: (node: string) => `jobs:\n  - ${node}: build\n`,
  flowKey: (node: string) => `jobs: { ${node}: build }\n`,
  blockValue: (node: string) => `name: ${node}\n`,
  sequenceItem: (node: string) => `- ${node}\n`,
  flowItem: (node: string) => `name: [${node}]\n`,
} as const;
const POSITION_NAMES = Rec.keys(POSITIONS) as ReadonlyArray<
  keyof typeof POSITIONS
>;

it.effect(
  "the reference decoder accepts a key or value exactly when it has no anchor and no tag",
  () =>
    Effect.gen(function* () {
      const anchors = ["", "&key "] as const;
      const tags = [
        "",
        "!!str ",
        "! ",
        "!custom ",
        "!<tag:example.com,2026:x> ",
      ] as const;
      const texts = ["name", '"name"', "'name'"] as const;
      const bareDone = new Set<string>();
      const refusedDone = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          anchor: anchors,
          tag: tags,
          text: texts,
          position: POSITION_NAMES,
        },
        prop: ({ anchor, tag, text, position }) =>
          Effect.sync(() => {
            const key = `${anchor}|${tag}|${text}|${position}`;
            const raw = POSITIONS[position](`${anchor}${tag}${text}`);
            const bare = anchor === "" && tag === "";
            assert.strictEqual(decodeReference(raw).ok, bare, raw);
            assert.strictEqual(agrees(raw), bare, raw);
            (bare ? bareDone : refusedDone).add(key);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const wantBare: Array<string> = [];
      const wantRefused: Array<string> = [];
      for (const a of anchors)
        for (const t of tags)
          for (const x of texts)
            for (const p of POSITION_NAMES)
              (a === "" && t === "" ? wantBare : wantRefused).push(
                `${a}|${t}|${x}|${p}`
              );
      assert.sameMembers([...bareDone], wantBare);
      assert.sameMembers([...refusedDone], wantRefused);
    }),
  30_000
);

it.effect(
  "the reference decoder refuses a typed plain key and keeps the same key when quoted",
  () =>
    Effect.gen(function* () {
      const kinds = new Set<string>();
      let expectedBlock = 0;
      let expectedFlow = 0;
      let completedBlock = 0;
      let completedFlow = 0;
      const verdict = yield* checkTape({
        seed: 0x234_0003,
        runs: 120,
        gen: (t) => {
          const whole = String(t.int(-999, 999));
          const kind =
            t.pick(["int", "float", "bool", "null"] as const) ?? "int";
          const key = {
            int: whole,
            float: `${whole}.${String(t.int(1, 99))}`,
            bool: some(t, ["true", "True", "false", "FALSE"]),
            null: some(t, ["null", "Null", "~"]),
          }[kind];
          return { kind, key, flow: t.int(0, 1) === 1 };
        },
        prop: ({ kind, key, flow: inFlow }) =>
          Effect.sync(() => {
            if (inFlow) expectedFlow += 1;
            else expectedBlock += 1;
            const place = POSITIONS[inFlow ? "flowKey" : "blockKey"];
            assert.isFalse(decodeReference(place(key)).ok, key);
            assert.isFalse(agrees(place(key)), key);
            const entry = { [key]: "build" };
            assert.deepStrictEqual(decodeReference(place(`"${key}"`)), {
              ok: true,
              value: inFlow ? { jobs: entry } : entry,
            });
            assert.isTrue(agrees(place(`"${key}"`)), key);
            if (inFlow) completedFlow += 1;
            else completedBlock += 1;
            kinds.add(kind);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(expectedBlock, 1);
      assert.isAtLeast(expectedFlow, 1);
      assert.strictEqual(completedBlock, expectedBlock);
      assert.strictEqual(completedFlow, expectedFlow);
      assert.strictEqual(completedBlock + completedFlow, 120);
      assert.sameMembers([...kinds], ["int", "float", "bool", "null"]);
    }),
  30_000
);

const join = (
  t: Tape,
  parts: ReadonlyArray<string>,
  most: number,
  separator = ""
) =>
  Arr.join(
    Arr.makeBy(t.int(1, most), () => some(t, parts)),
    separator
  );

const WORDS = ["a", "make test", "é", "x:y", "b#c", " ", "\t", "1", "'", '"'];
const ESCAPES = [
  ...Arr.map(Str.split("")('nrtbf0aevNLP_/\\" x\t'), (char) => `\\${char}`),
  "\\x41",
  "\\u0041",
  "\\u000a",
  "\\u2029",
  "\\ud83d\\ude00",
  "\\u00",
  "\\U0001f600",
  "\\\n      ",
];
const PLAIN = [
  "on",
  "off",
  "yes",
  "No",
  "true",
  "FALSE",
  "~",
  "null",
  "",
  "0",
  "-1",
  "3.10",
  "1e3",
  "012",
  "0x1f",
  "0o7",
  ".5",
  "+1",
  ".inf",
  "a b",
  "a\u00a0# b",
  "a # b",
  "${{ github.ref == 'x' }}",
  "${{ a: b }}",
  "- a",
  "?a",
  "-a",
  ":a",
  "@a",
  "a:",
];
const KEYS = [
  "a",
  "b",
  "on",
  "a b",
  "a-b",
  '"a"',
  "'b'",
  '"\\u0061"',
  "1",
  "true",
  "null",
  "<<",
  "'<<'",
  "&x a",
  "*x",
  "!!str a",
  "a ",
  "é",
  "? a",
  "",
];
const flow = (t: Tape, depth: number): string => {
  const kind = depth > 2 ? 2 : t.int(0, 4);
  const gap = some(t, ["", " ", "\t"]);
  const entries = (one: () => string) =>
    Arr.join(
      Arr.makeBy(t.int(1, 3), one),
      some(t, [",", ", ", ", ", " , ", ",,"])
    );
  const tail = some(t, ["", "", "", ",", " "]);
  if (kind === 0) return `[${gap}${entries(() => flow(t, depth + 1))}${tail}]`;
  if (kind === 1)
    return `{${gap}${entries(
      () =>
        `${some(t, KEYS)}${some(t, [": ", ": ", ": ", ":", " : "])}${flow(t, depth + 1)}`
    )}${tail}}`;
  if (kind === 2) return some(t, PLAIN);
  if (kind === 3) return `"${join(t, ["a", "#", ", ", "]", "\\n"], 3)}"`;
  return `'${join(t, ["a", "''", ": ", "}", "\\"], 3)}'`;
};
const block = (t: Tape, indent: number): string => {
  const header = `${some(t, ["|", ">"])}${some(t, ["", "", "", "-", "+", "2", "1", "-2", "2+"])}${some(t, ["", "", "", " # c", "\u00a0# c", " "])}`;
  const lines = Arr.makeBy(
    t.int(0, 6),
    () =>
      `${Str.repeat(Math.max(0, indent + (t.pick([0, 0, 0, 0, 1, 2, -1, -2]) ?? 0)))(" ")}${some(t, ["", "", "a", "b c", "# d", "k: v", "\te", "- f", "---", "\t"])}`
  );
  return Arr.join([header, ...lines], some(t, ["\n", "\n", "\n", "\r\n"]));
};

const FAMILIES = {
  plain: (t: Tape) => some(t, PLAIN),
  single: (t: Tape) => `'${join(t, [...WORDS, "''", "\\", "\n"], 5)}'`,
  double: (t: Tape) =>
    `"${join(t, ["a", " ", "\t", "#", ...ESCAPES], 4)}"${some(t, ["", " # c", "#c"])}`,
  flow: (t: Tape) => flow(t, 0),
  block: (t: Tape, indent: number) => block(t, indent),
  node: (t: Tape) =>
    `${some(t, ["", "", "", "&a ", "*a ", "!!str ", "!!bool ", "! ", "!x "])}${some(t, PLAIN)}`,
} as const;
type Family = keyof typeof FAMILIES;
const FAMILY_NAMES = Rec.keys(FAMILIES) as ReadonlyArray<Family>;

const SLOTS = [
  "name",
  "trigger",
  "permission",
  "condition",
  "run",
  "env",
  "needs",
] as const;
const DEFAULTS: Readonly<Record<(typeof SLOTS)[number], string>> = {
  name: "ci",
  trigger: "{ branches: [main] }",
  permission: "read",
  condition: "github.ref == 'x'",
  run: "|\n          make test\n",
  env: '"1"',
  needs: "[prepare]",
};
const INDENT: Readonly<Record<(typeof SLOTS)[number], number>> = {
  name: 2,
  trigger: 4,
  permission: 4,
  condition: 6,
  run: 10,
  env: 8,
  needs: 6,
};
const workflow = (input: {
  readonly slot: (typeof SLOTS)[number];
  readonly node: string;
  readonly key: string;
  readonly opening: string;
  readonly ending: string;
}): string => {
  const at = (name: (typeof SLOTS)[number]) =>
    name === input.slot ? input.node : DEFAULTS[name];
  return `${input.opening}name: ${at("name")}
on:
  push: ${at("trigger")}
permissions:
  contents: ${at("permission")}
jobs:
  gate:
    needs: ${at("needs")}
    if: ${at("condition")}
    steps:
    - uses: a/b@v1
    - name: Test
      env:
        LEVEL: ${at("env")}
        ${input.key}: x
      run: ${at("run")}${input.ending}`;
};

const OPENINGS = ["---\n", "# c\n", "\ufeff", "%YAML 1.2\n---\n"];
const ENDINGS = [
  "",
  "\r\n",
  "\n...\n",
  "\n---\na: 1\n",
  "\n\tb: 1\n",
  "\u0085",
  "\u2028a: 1\n",
  "\rname: x\n",
];

const EXPECTED_WORKFLOW_ACCEPTED: Readonly<Record<Family, number>> = {
  plain: 53,
  single: 74,
  double: 18,
  flow: 50,
  block: 40,
  node: 19,
};
const EXPECTED_SLOT_ACCEPTED: Readonly<Record<(typeof SLOTS)[number], number>> =
  {
    name: 41,
    trigger: 44,
    permission: 41,
    condition: 29,
    run: 28,
    env: 32,
    needs: 39,
  };
const EXPECTED_WORKFLOW_TOTAL_ACCEPTED = 254;

it.effect(
  "generated workflows never decode differently from the reference parser",
  () =>
    Effect.gen(function* () {
      const runs = 900;
      const accepted = new Map<Family, number>();
      const acceptedSlots = new Map<(typeof SLOTS)[number], number>();
      const completedByFamily = new Map<Family, number>();
      const completedBySlot = new Map<(typeof SLOTS)[number], number>();
      let completedAccepted = 0;
      let completedRefused = 0;
      const verdict = yield* checkTape({
        seed: 0x234_0001,
        runs,
        gen: (t) => {
          const family = t.pick(FAMILY_NAMES) ?? "plain";
          const slot = t.pick(SLOTS) ?? "run";
          return {
            family,
            slot,
            raw: workflow({
              slot,
              node: FAMILIES[family](t, INDENT[slot]),
              key: t.int(0, 3) === 0 ? some(t, KEYS) : "OTHER",
              opening: t.int(0, 4) === 0 ? some(t, OPENINGS) : "",
              ending: t.int(0, 4) === 0 ? some(t, ENDINGS) : "\n",
            }),
          };
        },
        prop: ({ family, slot, raw }) =>
          Effect.sync(() => {
            if (agrees(raw)) {
              accepted.set(family, (accepted.get(family) ?? 0) + 1);
              acceptedSlots.set(slot, (acceptedSlots.get(slot) ?? 0) + 1);
              completedAccepted += 1;
            } else {
              completedRefused += 1;
            }
            completedByFamily.set(
              family,
              (completedByFamily.get(family) ?? 0) + 1
            );
            completedBySlot.set(slot, (completedBySlot.get(slot) ?? 0) + 1);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completedAccepted + completedRefused, runs);
      assert.strictEqual(completedAccepted, EXPECTED_WORKFLOW_TOTAL_ACCEPTED);
      assert.strictEqual(
        completedRefused,
        runs - EXPECTED_WORKFLOW_TOTAL_ACCEPTED
      );
      for (const family of FAMILY_NAMES) {
        const famAccepted = accepted.get(family) ?? 0;
        assert.strictEqual(
          famAccepted,
          EXPECTED_WORKFLOW_ACCEPTED[family],
          family
        );
        assert.isAbove(completedByFamily.get(family) ?? 0, famAccepted, family);
      }
      for (const slot of SLOTS) {
        const slotAccepted = acceptedSlots.get(slot) ?? 0;
        assert.strictEqual(slotAccepted, EXPECTED_SLOT_ACCEPTED[slot], slot);
        assert.isAbove(completedBySlot.get(slot) ?? 0, slotAccepted, slot);
      }
      assert.strictEqual(Num.sumAll(completedByFamily.values()), runs);
      assert.strictEqual(Num.sumAll(completedBySlot.values()), runs);
      assert.sameMembers([...acceptedSlots.keys()], [...SLOTS]);
    }),
  30_000
);

const TOKENS = [
  "\n",
  "\n",
  "\n  ",
  "\n    ",
  "\n- ",
  "\n  - ",
  "\r\n",
  "\r",
  " ",
  "  ",
  "\t",
  "\u00a0",
  "\u2029",
  "a",
  "b",
  "k: ",
  "j: ",
  "k:",
  "- ",
  "-",
  ": ",
  ":",
  "? ",
  "?",
  "#",
  " #",
  "{",
  "}",
  "[",
  "]",
  ",",
  "'",
  '"',
  "\\",
  "\\n",
  "|",
  ">",
  "|-",
  ">+",
  "|2",
  "---",
  "...",
  "&a ",
  "*a",
  "<<",
  "!!str ",
  "~",
  "true",
  "0",
  ".5",
  "1e3",
  "${{ ",
  " }}",
];
const STARTS = ["", "k: ", "- ", "k:\n  ", "k:\n  - ", "- k: ", "k:\n- "];
const ROOT = path.resolve(import.meta.dirname, "../../../../.github/workflows");
const REPOSITORY = Arr.map(
  Arr.filter(fs.readdirSync(ROOT), (file) => /\.ya?ml$/u.test(file)),
  (file) => fs.readFileSync(path.join(ROOT, file), "utf8")
);
const splice = (t: Tape, raw: string): string => {
  const at = t.int(0, raw.length);
  return `${Str.slice(0, at)(raw)}${some(t, TOKENS)}${Str.slice(at + t.int(0, 2))(raw)}`;
};
const excerpt = (t: Tape): string => {
  const lines = Str.split("\n")(t.pick(REPOSITORY) ?? "");
  const start = t.int(0, lines.length - 1);
  const taken = lines.slice(start, start + t.int(3, 12));
  const indent = Math.min(
    ...Arr.map(
      Arr.filter(taken, (line) => line !== ""),
      (line) => /^ */u.exec(line)?.[0].length ?? 0
    ),
    64
  );
  return `${Arr.join(
    Arr.map(taken, (line) => Str.slice(indent)(line)),
    "\n"
  )}\n`;
};
const SOURCES = {
  soup: (t: Tape) => `${some(t, STARTS)}${join(t, TOKENS, 9)}`,
  scalar: (t: Tape) =>
    `${some(t, STARTS)}${block(t, 2)}${some(t, ["", "\n", "\nj: 1\n", "\n- w\n"])}`,
  collection: (t: Tape) => `${some(t, STARTS)}${flow(t, 0)}\n`,
  repository: (t: Tape) => splice(t, excerpt(t)),
} as const;
const SOURCE_NAMES = Rec.keys(SOURCES) as ReadonlyArray<keyof typeof SOURCES>;

it.effect(
  "token streams and edited repository workflows never decode differently from the reference parser",
  () =>
    Effect.gen(function* () {
      assert.isAtLeast(REPOSITORY.length, 1);
      let completedRepo = 0;
      for (const raw of REPOSITORY) {
        assert.isTrue(agrees(raw));
        completedRepo += 1;
      }
      assert.strictEqual(completedRepo, REPOSITORY.length);
      const runs = 3000;
      const accepted = new Map<string, number>();
      const completedBySource = new Map<string, number>();
      let completedAccepted = 0;
      let completedRefused = 0;
      const verdict = yield* checkTape({
        seed: 0x234_0002,
        runs,
        gen: (t) => {
          const source = t.pick(SOURCE_NAMES) ?? "soup";
          return { source, raw: SOURCES[source](t) };
        },
        prop: ({ source, raw }) =>
          Effect.sync(() => {
            if (agrees(raw)) {
              accepted.set(source, (accepted.get(source) ?? 0) + 1);
              completedAccepted += 1;
            } else {
              completedRefused += 1;
            }
            completedBySource.set(
              source,
              (completedBySource.get(source) ?? 0) + 1
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completedAccepted + completedRefused, runs);
      assert.isAbove(completedAccepted, 0);
      assert.isAbove(completedRefused, 0);
      assert.strictEqual(Num.sumAll(completedBySource.values()), runs);
      for (const source of SOURCE_NAMES) {
        const sourceAccepted = accepted.get(source) ?? 0;
        assert.isAtLeast(sourceAccepted, 60, source);
        assert.isAbove(
          completedBySource.get(source) ?? 0,
          sourceAccepted,
          source
        );
      }
    }),
  30_000
);
