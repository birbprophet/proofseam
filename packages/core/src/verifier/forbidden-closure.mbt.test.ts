import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { runDriverBatch } from "./driver-batch.fake.ts";

const TIMEOUT = 120_000;
const KINDS = [
  "proof",
  "statement",
  "private",
  "definition",
  "abbreviation",
  "sum",
  "mutual",
  "axiom",
] as const;
interface Node {
  readonly kind: (typeof KINDS)[number];
  readonly deps: ReadonlyArray<number>;
}
const PRELUDE = `theorem keep {a b : Prop} (_ : a) (h : b) : b := h
def Tag {p : Prop} (_ : p) : Type := Unit
structure Pack where
  size : Nat
  small : size < 5
theorem viaMatch (p : Pack) : 1 = 1 := match p with | ⟨_, h⟩ => keep h rfl
theorem viaField (p : Pack) : 1 = 1 := keep p.small rfl
theorem viaNothing : 1 = 1 := rfl
`;
const FIXED: ReadonlyArray<Node> = [
  { kind: "axiom", deps: [] },
  { kind: "private", deps: [0] },
  { kind: "proof", deps: [1] },
  { kind: "statement", deps: [0] },
  { kind: "sum", deps: [0] },
  { kind: "proof", deps: [4] },
  { kind: "mutual", deps: [4] },
  { kind: "statement", deps: [6] },
  { kind: "definition", deps: [2] },
  { kind: "proof", deps: [8] },
  { kind: "abbreviation", deps: [0] },
  { kind: "statement", deps: [10] },
  { kind: "proof", deps: [] },
  { kind: "proof", deps: [12] },
];
const RUNS = 60;

const proofOf = (nodes: ReadonlyArray<Node>, dep: number): string => {
  const id = String(dep);
  switch (nodes[dep]?.kind) {
    case "sum":
      return `(rfl : n${id}.bare = n${id}.bare)`;
    case "mutual":
      return `(rfl : m${id}.bare = m${id}.bare)`;
    case "definition":
    case "abbreviation":
      return `(rfl : n${id} = n${id})`;
    case "proof":
    case "statement":
    case "private":
    case "axiom":
    case undefined:
      return `n${id}`;
  }
};

const render = (nodes: ReadonlyArray<Node>, node: Node, index: number) => {
  const id = String(index);
  const guard = (base: string) =>
    Arr.reduce(
      Arr.map(node.deps, (dep) => proofOf(nodes, dep)),
      base,
      (acc, p) => `keep ${p} (${acc})`
    );
  const body = guard("True.intro");
  const packed = `n${id} : { _n : Nat // ${id} = ${id} } := ⟨0, ${guard(`(rfl : ${id} = ${id})`)}⟩`;
  switch (node.kind) {
    case "proof":
      return `theorem n${id} : True := ${body}`;
    case "statement":
      return `theorem n${id} : Tag (${body}) = Tag (${body}) := rfl`;
    case "private":
      return `private theorem n${id} : True := ${body}`;
    case "definition":
      return `def ${packed}`;
    case "abbreviation":
      return `abbrev ${packed}`;
    case "sum":
      return `inductive n${id} where\n  | bare\n  | loaded (tag : Tag (${body}))`;
    case "mutual":
      return `mutual\ninductive m${id} where\n  | bare\n  | next (r : n${id})\ninductive n${id} where\n  | loaded (tag : Tag (${body}))\n  | back (l : m${id})\nend`;
    case "axiom":
      return `axiom n${id} : ${id} = ${id}`;
  }
};

const depsOf = (nodes: ReadonlyArray<Node>, at: number) =>
  nodes[at]?.kind === "axiom" ? [] : (nodes[at]?.deps ?? []);
const reach = (nodes: ReadonlyArray<Node>, at: number): ReadonlySet<number> =>
  new Set(Arr.flatMap(depsOf(nodes, at), (d) => [d, ...reach(nodes, d)]));
const sorted = (xs: ReadonlyArray<string>) => Arr.sort(xs, Order.String);

it.live(
  "links every audited theorem to exactly the forbidden declarations its statement or proof reaches",
  () =>
    Effect.gen(function* () {
      const gen = (t: Tape) => ({
        kind: t.pick(KINDS) ?? "proof",
        picks: Arr.makeBy(t.int(1, 2), () => t.int(0, 1 << 20)),
      });
      const drawn = drawTapeRuns({ seed: 0x243_003, runs: RUNS, gen });
      const nodeOf = (
        { kind, picks }: ReturnType<typeof gen>,
        run: number
      ): Node => ({
        kind,
        deps: Arr.map(picks, (p) => p % (FIXED.length + run)),
      });
      const nodes = [
        ...FIXED,
        ...Arr.map(drawn, ({ value }, run) => nodeOf(value, run)),
      ];
      const names = Arr.map(nodes, (_, i) => `n${String(i)}`);
      const [outcome] = yield* runDriverBatch([
        {
          text: `${PRELUDE}${Arr.join(
            Arr.map(nodes, (n, i) => render(nodes, n, i)),
            "\n"
          )}\n`,
          audit: false,
          forbid: [...names, "n4.loaded", "Tag", "Pack.small", "missing"],
        },
      ]);
      const out = yield* Effect.fromResult(
        outcome ?? Result.fail("missing outcome")
      );
      const rows = (tag: string) =>
        new Map(
          Arr.map(
            Arr.filter(Str.split("\n")(out), Str.startsWith(`n:${tag}:`)),
            (line) => {
              const [, , name = "", found = ""] = Str.split(":")(line);
              return [name, found === "" ? [] : Str.split(",")(found)] as const;
            }
          )
        );
      const [asked, checked] = [rows("FORBID"), rows("SEAM")];
      assert.deepStrictEqual(Str.split("\n")(out).slice(0, 1), [
        `n:START:${V.KERNEL_VERSION}`,
      ]);
      assert.deepStrictEqual(asked.get("missing"), []);
      const judge = (node: Node, i: number) => {
        const name = `n${String(i)}`;
        assert.deepStrictEqual(
          asked.get(name),
          [node.kind === "private" ? `_private.Case0.0.${name}` : name],
          name
        );
        if (node.kind !== "proof" && node.kind !== "statement") {
          assert.isFalse(checked.has(name), name);
          return;
        }
        const reached = reach(nodes, i);
        assert.deepStrictEqual(
          sorted(checked.get(name) ?? ["unchecked"]),
          sorted([
            ...Arr.map([...reached], (dep) => `n${String(dep)}`),
            ...(reached.has(4) ? ["n4.loaded"] : []),
            ...(Arr.some([i, ...reached], (at) =>
              ["statement", "sum", "mutual"].includes(nodes[at]?.kind ?? "")
            )
              ? ["Tag"]
              : []),
          ]),
          `${name} ${JSON.stringify(node)}`
        );
      };
      yield* replayTapeRuns({
        drawn,
        gen,
        prop: (value, run) =>
          Effect.sync(() => judge(nodeOf(value, run), FIXED.length + run)),
      });
      for (const [i, node] of FIXED.entries()) judge(node, i);
      assert.deepStrictEqual(checked.get("keep"), []);
      assert.deepStrictEqual(asked.get("Pack.small"), ["Pack.small", "Pack"]);
      for (const name of ["viaMatch", "viaField"])
        assert.deepStrictEqual(checked.get(name), ["Pack.small"], name);
      assert.deepStrictEqual(checked.get("viaNothing"), []);
    }),
  TIMEOUT
);
