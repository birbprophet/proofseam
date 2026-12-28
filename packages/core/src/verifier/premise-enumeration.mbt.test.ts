import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { runDriverBatch } from "./driver-batch.fake.ts";
import { probeTheorems } from "./driver-probe.fake.ts";

const TIMEOUT = 120_000;
const RUNS = 70;
type Goal =
  | { readonly tag: "done" }
  | { readonly tag: "refute"; readonly bounds: ReadonlyArray<number> }
  | { readonly tag: "given"; readonly bound: number; readonly next: Goal }
  | { readonly tag: "hidden"; readonly next: Goal }
  | { readonly tag: "both"; readonly left: Goal; readonly right: Goal };
type Premise = readonly [string, string];

const PREFIXES: ReadonlyArray<readonly [string, ReadonlyArray<Premise>]> = [
  ["", []],
  [" (m : Nat)", []],
  [" (α : Type) (a : α)", [["a", "α"]]],
  [
    " (α : Type) [Inhabited α] (a : α)",
    [
      ["inst", "Inhabited α"],
      ["a", "α"],
    ],
  ],
  [" (s : Bundle)", [["s", "Bundle"]]],
  [" (e : Fin 0)", [["e", "Fin 0"]]],
  [" (u : Unit) (f : Nat → Nat)", []],
  [
    " (y z : Nat) (hy : y > 0) (hz : z > 0)",
    [
      ["hy", "y > 0"],
      ["hz", "z > 0"],
    ],
  ],
  [
    " (p q : x < 4)",
    [
      ["p", "x < 4"],
      ["q", "x < 4"],
    ],
  ],
];
const PRELUDE = `set_option linter.unusedVariables false
structure Bundle where
  size : Nat
  small : size < 9
theorem distinct (x y : Nat) (hx : x > 0) (hy : y > 0) : True := True.intro
theorem doubled (x y : Nat) (hx : x > 0) (hy : x > 0) : True := True.intro
theorem branches (x : Nat) : (x < 3 → True) ∧ (x < 3 → True) := ⟨fun _ => True.intro, fun _ => True.intro⟩
`;

const goalOf = (t: Tape, depth: number): Goal => {
  const kind = t.int(0, depth === 0 ? 2 : 6);
  if (kind === 0) return { tag: "done" };
  if (kind <= 2)
    return {
      tag: "refute",
      bounds: Arr.makeBy(kind, () => t.int(0, 6)),
    };
  if (kind <= 4)
    return { tag: "given", bound: t.int(0, 6), next: goalOf(t, depth - 1) };
  if (kind === 5) return { tag: "hidden", next: goalOf(t, depth - 1) };
  return {
    tag: "both",
    left: goalOf(t, depth - 1),
    right: goalOf(t, depth - 1),
  };
};

const render = (id: string, prefix: string, goal: Goal) => {
  const defs: Array<string> = [];
  const typeOf = (g: Goal): string => {
    switch (g.tag) {
      case "done":
        return "True";
      case "refute":
        return `¬ (x < x${Arr.join(
          Arr.map(Arr.drop(g.bounds, 1), (b) => ` ∧ x < ${String(b)}`),
          ""
        )})`;
      case "given":
        return `(∀ h${String(g.bound)} : x < ${String(g.bound)}, ${typeOf(g.next)})`;
      case "hidden": {
        const body = typeOf(g.next);
        const name = `${id}_goal${String(defs.length)}`;
        defs.push(`def ${name} (x : Nat) : Prop := ${body}`);
        return `${name} x`;
      }
      case "both":
        return `(${typeOf(g.left)} ∧ ${typeOf(g.right)})`;
    }
  };
  const proofOf = (g: Goal): string => {
    switch (g.tag) {
      case "done":
        return "True.intro";
      case "refute":
        return g.bounds.length === 1
          ? "(fun h => Nat.lt_irrefl x h)"
          : "(fun h => Nat.lt_irrefl x h.1)";
      case "given":
        return `(fun _ => ${proofOf(g.next)})`;
      case "hidden":
        return proofOf(g.next);
      case "both":
        return `(And.intro ${proofOf(g.left)} ${proofOf(g.right)})`;
    }
  };
  const type = typeOf(goal);
  return Arr.join(
    [...defs, `theorem ${id} (x : Nat)${prefix} : ${type} := ${proofOf(goal)}`],
    "\n"
  );
};

interface Placed {
  readonly place: string;
  readonly premise: Premise;
}

const listed = (
  goal: Goal,
  above: ReadonlyArray<Placed>,
  branch = ""
): ReadonlyArray<Placed> => {
  const placed = (index: number, premise: Premise): Placed => ({
    place: `${branch} ${String(above.length + index)}`,
    premise,
  });
  switch (goal.tag) {
    case "done":
      return above;
    case "refute":
      return [
        ...above,
        ...Arr.flatMap(Arr.drop(goal.bounds, 1), (b) => [
          placed(1, ["h", `x < ${String(b)}`]),
          placed(0, ["h", "x < x"]),
        ]),
      ];
    case "given":
      return listed(
        goal.next,
        [
          ...above,
          placed(0, [`h${String(goal.bound)}`, `x < ${String(goal.bound)}`]),
        ],
        branch
      );
    case "hidden":
      return listed(goal.next, above, branch);
    case "both":
      return [
        ...listed(goal.left, above, `${branch}L`),
        ...listed(goal.right, above, `${branch}R`),
      ];
  }
};

const Rows = Schema.fromJsonString(
  Schema.Array(Schema.Tuple([Schema.String, Schema.String, Schema.String]))
);

const premises = (direct: boolean) =>
  Effect.gen(function* () {
    const gen = (t: Tape) => ({
      prefix: t.int(0, PREFIXES.length - 1),
      goal: goalOf(t, 4),
    });
    const drawn = drawTapeRuns({ seed: 0x243_004, runs: RUNS, gen });
    const text = `${PRELUDE}${Arr.join(
      Arr.map(drawn, ({ value }, run) =>
        render(`t${String(run)}`, PREFIXES[value.prefix]?.[0] ?? "", value.goal)
      ),
      "\n"
    )}\n`;
    const out = direct
      ? yield* probeTheorems("premises")(text)
      : yield* Effect.flatMap(
          runDriverBatch([{ text, audit: true }]),
          ([outcome]) =>
            Effect.fromResult(outcome ?? Result.fail("missing outcome"))
        );
    const found = new Map<
      string,
      ReadonlyArray<readonly [string, string, string]>
    >();
    for (const line of Str.split("\n")(out)) {
      const [, name = "", raw = ""] = /^n:PREM:([^:]+):(.*)$/u.exec(line) ?? [];
      if (name === "") continue;
      assert.isFalse(found.has(name), name);
      found.set(name, yield* Schema.decodeEffect(Rows)(raw));
    }
    const texts = new Map<string, string>();
    const sizes = new Set<number>();
    const repeated = new Set<string>();
    yield* replayTapeRuns({
      drawn,
      gen,
      prop: ({ prefix, goal }, run) =>
        Effect.sync(() => {
          const id = `t${String(run)}`;
          const label = `${id} ${JSON.stringify({ prefix, goal })}`;
          const expected = Arr.map(
            Arr.dedupeWith(
              listed(
                goal,
                Arr.map(PREFIXES[prefix]?.[1] ?? [], (premise, i) => ({
                  place: `prefix ${String(i)}`,
                  premise,
                }))
              ),
              (a, b) => a.place === b.place
            ),
            ({ premise }) => premise
          );
          const rows = found.get(id) ?? [["", "missing", ""] as const];
          sizes.add(rows.length);
          assert.deepStrictEqual(
            Arr.map(rows, ([binder, text]) => [binder, text]),
            Arr.map(expected, ([binder, text]) => [binder, text]),
            label
          );
          const raws = Arr.map(rows, ([, , raw]) => raw);
          assert.strictEqual(new Set(raws).size, rows.length, label);
          if (new Set(Arr.map(rows, ([, text]) => text)).size < rows.length)
            repeated.add(id);
          for (const [, text, raw] of rows) {
            const key = `${String(prefix)} ${raw}`;
            assert.strictEqual(texts.get(key) ?? text, text, label);
            texts.set(key, text);
          }
        }),
    });
    for (const size of [0, 1, 2, 3]) assert.isTrue(sizes.has(size));
    assert.isAbove(repeated.size, 4);
    const [distinct, doubled, branches] = Arr.map(
      ["distinct", "doubled", "branches"],
      (name) => found.get(name) ?? []
    );
    const shown = Arr.map([distinct, doubled, branches], (rows) =>
      Arr.map(rows ?? [], ([binder, text]) => `${binder} : ${text}`)
    );
    assert.deepStrictEqual(shown, [
      ["hx : x > 0", "hy : y > 0"],
      ["hx : x > 0", "hy : x > 0"],
      ["a : x < 3", "a : x < 3"],
    ]);
    assert.strictEqual(distinct?.[0]?.[2], doubled?.[0]?.[2]);
    assert.notStrictEqual(distinct?.[1]?.[2], doubled?.[1]?.[2]);
    assert.notStrictEqual(branches?.[0]?.[2], branches?.[1]?.[2]);
    assert.deepStrictEqual(
      Arr.map(found.get("Bundle.small") ?? [], ([, text]) => text),
      ["Bundle"]
    );
  });
it.live(
  "lists every premise binder that a theorem still assumes exactly once, in order, through definitions, conjunctions, and refutations",
  () => premises(false),
  TIMEOUT
);
it.live(
  "enumerates the generated binder trees directly with the surviving premise predicate",
  () => premises(true),
  TIMEOUT
);
