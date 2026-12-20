import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as Str from "effect/String";

type Graph = ReadonlyMap<string, ReadonlyArray<string>>;
const depsOf = (g: Graph) => (m: string) => g.get(m) ?? [];
const cycleMsg = (f: () => unknown) => {
  try {
    f();
  } catch (e) {
    return e instanceof Error ? e.message : String(e);
  }
  assert.fail("expected cycle error");
  return "";
};
const checkWaves = (
  modules: ReadonlyArray<string>,
  g: Graph,
  waves: ReadonlyArray<ReadonlyArray<string>>
) => {
  const flat = Array.from(Array.from(waves), (w) => [...w]).flat();
  assert.deepStrictEqual([...flat].sort(), [...modules].sort());
  assert.strictEqual(new Set(flat).size, flat.length);
  const at = new Map<string, number>();
  for (let i = 0; i < waves.length; i += 1)
    for (const m of waves[i] ?? []) at.set(m, i);
  const modSet = new Set(modules);
  for (const m of modules)
    for (const d of g.get(m) ?? [])
      if (modSet.has(d))
        assert.isTrue(
          (at.get(d) ?? Number.POSITIVE_INFINITY) < (at.get(m) ?? -1),
          `${d} must be in an earlier wave than ${m}`
        );
};

describe("Issue #127 computeDagWaves", () => {
  it("partitions more than 100 modules into exact topological waves", () => {
    const fan = Array.from({ length: 60 }, (_, i) => `F${String(i + 1)}`);
    const mid = Array.from({ length: 30 }, (_, i) => `D${String(i + 1)}`);
    const upper = Array.from({ length: 10 }, (_, i) => `U${String(i + 1)}`);
    const modules = ["Base", ...fan, ...mid, ...upper, "Top"];
    const g = new Map<string, ReadonlyArray<string>>();
    g.set("Base", []);
    for (const m of fan)
      g.set(m, m === "F1" ? ["Base", "Outside.Header"] : ["Base"]);
    for (const m of mid) g.set(m, ["F1", "F2", "F3"]);
    for (const m of upper) g.set(m, ["D1", "D2", "D3"]);
    g.set("Top", [...upper, "Outside.Header"]);
    let calls = 0;
    const counting = (m: string) => {
      calls += 1;
      return depsOf(g)(m);
    };
    const waves = W.computeDagWaves(modules, counting);
    assert.strictEqual(calls, modules.length);
    assert.strictEqual(modules.length, 102);
    assert.deepStrictEqual(
      Array.from(waves, (w) => w.length),
      [1, 60, 30, 10, 1]
    );
    assert.deepStrictEqual(waves[0], ["Base"]);
    assert.deepStrictEqual(waves[1], fan);
    assert.deepStrictEqual(waves[2], mid);
    assert.deepStrictEqual(waves[3], upper);
    assert.deepStrictEqual(waves[4], ["Top"]);
    checkWaves(modules, g, waves);
  });

  it("handles deep chains, diamonds, external deps, and edge cases", () => {
    const chain = Array.from({ length: 120 }, (_, i) => `C${String(i)}`);
    const cg = new Map<string, ReadonlyArray<string>>();
    cg.set("C0", []);
    for (let i = 1; i < chain.length; i += 1)
      cg.set(`C${String(i)}`, [`C${String(i - 1)}`]);
    const cw = W.computeDagWaves(chain, depsOf(cg));
    assert.strictEqual(cw.length, 120);
    for (let i = 0; i < chain.length; i += 1)
      assert.deepStrictEqual(cw[i], [`C${String(i)}`]);
    checkWaves(chain, cg, cw);
    const dg = new Map<string, ReadonlyArray<string>>([
      ["A", []],
      ["B", ["A", "Outside"]],
      ["C", ["A"]],
      ["D", ["B", "B", "C"]],
      ["E", ["D"]],
    ]);
    const dm = ["A", "B", "C", "D", "E"];
    const dw = W.computeDagWaves(dm, depsOf(dg));
    assert.deepStrictEqual(
      Array.from(dw, (w) => [...w]),
      [["A"], ["B", "C"], ["D"], ["E"]]
    );
    checkWaves(dm, dg, dw);
    assert.deepStrictEqual(W.computeDagWaves([], depsOf(dg)), []);
    assert.deepStrictEqual(W.computeDagWaves(["A"], depsOf(dg)), [["A"]]);
    assert.deepStrictEqual(
      W.computeDagWaves(() => ["Outside"])(["C", "B", "A"]),
      [["C", "B", "A"]]
    );
  });

  it("fails closed on cycles with the cycle path", () => {
    const cyc = (
      entries: ReadonlyArray<readonly [string, ReadonlyArray<string>]>,
      modules: ReadonlyArray<string>
    ) => cycleMsg(() => W.computeDagWaves(modules, depsOf(new Map(entries))));
    assert.strictEqual(
      cyc(
        [
          ["A", ["B"]],
          ["B", ["C"]],
          ["C", ["A"]],
        ],
        ["A", "B", "C"]
      ),
      "Lean import cycle: A -> B -> C -> A"
    );
    assert.strictEqual(cyc([["X", ["X"]]], ["X"]), "Lean import cycle: X -> X");
    assert.strictEqual(
      cyc(
        [
          ["S", ["A"]],
          ["A", ["B"]],
          ["B", ["A"]],
        ],
        ["S", "A", "B"]
      ),
      "Lean import cycle: A -> B -> A"
    );
    assert.strictEqual(
      cyc(
        [
          ["Ok", []],
          ["P", ["Q"]],
          ["Q", ["P"]],
        ],
        ["Ok", "P", "Q"]
      ),
      "Lean import cycle: P -> Q -> P"
    );
    const big = Array.from({ length: 60 }, (_, i) => `M${String(i)}`);
    const bigEdges = A.map(
      big,
      (m, i) => [m, [big[(i + 1) % big.length] ?? "M0"]] as const
    );
    const bigMsg = cyc(bigEdges, big);
    assert.isTrue(Str.startsWith("Lean import cycle: M0 -> M1 -> ")(bigMsg));
    assert.include(bigMsg, "... (+44 more) -> M0");
    assert.isAtMost(bigMsg.length, 512);
  });
});
