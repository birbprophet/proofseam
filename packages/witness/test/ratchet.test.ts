import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";

const universe = ["a", "b", "c", "d"] as const;
const subsets: ReadonlyArray<ReadonlyArray<string>> = Array.from(
  { length: 1 << universe.length },
  (_, mask) => A.filter(universe, (_, i) => (mask & (1 << i)) !== 0)
);
const pairs = A.flatMap(subsets, (b) => A.map(subsets, (u) => [b, u] as const));

const directDepsPass = (
  graph: ReadonlyArray<readonly [string, ReadonlyArray<string>]>,
  tags: ReadonlyArray<readonly [string, W.EffectTag]>,
  roots: ReadonlyArray<string>
) => {
  const direct = new Set([
    ...roots,
    ...A.flatMap(graph, ([m, deps]) => (roots.includes(m) ? deps : [])),
  ]);
  const tagOf = new Map(tags);
  return A.every([...direct], (m) => tagOf.get(m) === "pure");
};

describe("ratchetUpdate", () => {
  it("keeps exactly the baseline entries still unsealed", () => {
    for (const [b, u] of pairs) {
      const next = W.ratchetUpdate(b, u);
      for (const f of universe)
        assert.strictEqual(next.includes(f), b.includes(f) && u.includes(f));
      assert.isAtMost(next.length, b.length);
    }
  });

  it("is idempotent", () => {
    for (const [b, u] of pairs)
      assert.deepStrictEqual(
        W.ratchetUpdate(W.ratchetUpdate(b, u), u),
        W.ratchetUpdate(b, u)
      );
  });

  it("agrees with its pipeable form", () => {
    for (const [b, u] of pairs) {
      assert.deepStrictEqual(W.ratchetUpdate(u)(b), W.ratchetUpdate(b, u));
      assert.deepStrictEqual(
        W.evaluateRatchetGate(u)(b),
        W.evaluateRatchetGate(b, u)
      );
    }
    assert.deepStrictEqual(W.reachableModules(["A"])([["A", ["B"]]]), [
      "A",
      "B",
    ]);
  });

  it("matches the Lean liveness witness order", () => {
    assert.deepStrictEqual(W.ratchetUpdate(["x", "y"], ["y", "z"]), ["y"]);
  });
});

describe("evaluateRatchetGate", () => {
  it("passes iff every unsealed file is in the baseline", () => {
    for (const [b, u] of pairs) {
      const v = W.evaluateRatchetGate(b, u);
      assert.strictEqual(
        v.passed,
        A.every(u, (f) => b.includes(f))
      );
      assert.deepStrictEqual(
        v.newUnsealed,
        A.filter(u, (f) => !b.includes(f))
      );
      assert.deepStrictEqual(
        v.sealedSinceBaseline,
        A.filter(b, (f) => !u.includes(f))
      );
      assert.deepStrictEqual(v.nextBaseline, W.ratchetUpdate(b, u));
    }
  });

  it("refuses a regression after a file is sealed", () => {
    const step1 = W.evaluateRatchetGate(["x", "y"], ["x"]);
    assert.isTrue(step1.passed);
    assert.deepStrictEqual(step1.sealedSinceBaseline, ["y"]);
    assert.deepStrictEqual(step1.nextBaseline, ["x"]);
    const step2 = W.evaluateRatchetGate(step1.nextBaseline, ["x", "y"]);
    assert.isFalse(step2.passed);
    assert.deepStrictEqual(step2.newUnsealed, ["y"]);
    assert.deepStrictEqual(step2.nextBaseline, ["x"]);
  });

  it("deduplicates repeated new findings", () => {
    const v = W.evaluateRatchetGate([], ["z", "z"]);
    assert.deepStrictEqual(v.newUnsealed, ["z"]);
  });

  it("round-trips through the strict verdict schema", () => {
    const v = W.evaluateRatchetGate(["x", "y"], ["y", "z"]);
    assert.isTrue(R.isSuccess(W.decodeRatchetGateVerdict(v)));
    assert.isTrue(
      R.isFailure(W.decodeRatchetGateVerdict({ ...v, extra: true }))
    );
  });
});

describe("reachableModules", () => {
  it("terminates on cycles and reaches past them", () => {
    const g = new Map([
      ["A", ["B"]],
      ["B", ["A", "C"]],
    ]);
    assert.deepStrictEqual(W.reachableModules(g, ["A"]), ["A", "B", "C"]);
  });

  it("is reflexive for roots outside the graph", () => {
    assert.deepStrictEqual(W.reachableModules([], ["X", "X"]), ["X"]);
  });

  it("unions duplicate rows in array graphs", () => {
    const g = [
      ["A", ["B"]],
      ["A", ["C"]],
      ["C", ["A"]],
    ] as const;
    assert.deepStrictEqual(W.reachableModules(g, ["A"]), ["A", "B", "C"]);
  });

  it("covers self-loops and multiple roots", () => {
    const g = [
      ["A", ["A"]],
      ["D", ["E"]],
    ] as const;
    assert.deepStrictEqual(W.reachableModules(g, ["A", "D"]), ["A", "D", "E"]);
  });
});

describe("evaluateSeamDependencies", () => {
  it("fails closed on a reachable module with no tag", () => {
    const v = W.evaluateSeamDependencies({
      graph: [["A", ["B"]]],
      allowlist: [],
      tags: [["A", "pure"]],
      roots: ["A"],
    });
    assert.isFalse(v.passed);
    assert.deepStrictEqual(v.violations, [
      { module: "B", tag: "uninspected", path: ["A", "B"] },
    ]);
  });

  it("fails closed on an unknown tag value", () => {
    const tags = S.decodeSync(S.Array(S.Tuple([S.String, S.Any])))([
      ["A", "mystery"],
    ]);
    const v = W.evaluateSeamDependencies({
      graph: [],
      allowlist: [],
      tags,
      roots: ["A"],
    });
    assert.deepStrictEqual(v.violations, [
      { module: "A", tag: "uninspected", path: ["A"] },
    ]);
  });

  it("fails closed on conflicting duplicate tags regardless of order", () => {
    for (const tags of [
      [
        ["A", "pure"],
        ["A", "unsafeCode"],
      ],
      [
        ["A", "unsafeCode"],
        ["A", "pure"],
      ],
      [
        ["A", "floatArith"],
        ["A", "ambientIO"],
      ],
    ] as const) {
      const v = W.evaluateSeamDependencies({
        graph: [],
        allowlist: [],
        tags,
        roots: ["A"],
      });
      assert.isFalse(v.passed);
      assert.deepStrictEqual(v.violations, [
        { module: "A", tag: "uninspected", path: ["A"] },
      ]);
    }
    const idempotent = W.evaluateSeamDependencies({
      graph: [],
      allowlist: [],
      tags: [
        ["A", "pure"],
        ["A", "pure"],
      ],
      roots: ["A"],
    });
    assert.isTrue(idempotent.passed);
    assert.deepStrictEqual(idempotent.violations, []);
  });

  it("rejects the 2-hop re-export a 1-hop check misses", () => {
    const graph = [
      ["A", ["B"]],
      ["B", ["C"]],
      ["C", []],
    ] as const;
    const tags = [
      ["A", "pure"],
      ["B", "pure"],
      ["C", "floatArith"],
    ] as const;
    assert.isTrue(directDepsPass(graph, tags, ["A"]));
    const v = W.evaluateSeamDependencies({
      graph,
      allowlist: [],
      tags,
      roots: ["A"],
    });
    assert.isFalse(v.passed);
    assert.deepStrictEqual(v.reachable, ["A", "B", "C"]);
    assert.deepStrictEqual(v.violations, [
      { module: "C", tag: "floatArith", path: ["A", "B", "C"] },
    ]);
  });

  it("reports the shortest witness chain", () => {
    const v = W.evaluateSeamDependencies({
      graph: [
        ["R", ["P", "Q"]],
        ["P", ["P2"]],
        ["P2", ["X"]],
        ["Q", ["X"]],
      ],
      allowlist: [],
      tags: [
        ["R", "pure"],
        ["P", "pure"],
        ["P2", "pure"],
        ["Q", "pure"],
        ["X", "ambientIO"],
      ],
      roots: ["R"],
    });
    assert.deepStrictEqual(v.violations, [
      { module: "X", tag: "ambientIO", path: ["R", "Q", "X"] },
    ]);
  });

  it("still traverses through allowlisted modules", () => {
    const v = W.evaluateSeamDependencies({
      graph: [
        ["A", ["B"]],
        ["B", ["C"]],
      ],
      allowlist: ["B"],
      tags: [
        ["A", "pure"],
        ["B", "unsafeCode"],
      ],
      roots: ["A"],
    });
    assert.deepStrictEqual(v.violations, [
      { module: "C", tag: "uninspected", path: ["A", "B", "C"] },
    ]);
  });

  it("passes pure cyclic graphs and allowlisted impurity", () => {
    const cyclic = W.evaluateSeamDependencies({
      graph: [
        ["A", ["B"]],
        ["B", ["A"]],
      ],
      allowlist: [],
      tags: [
        ["A", "pure"],
        ["B", "pure"],
      ],
      roots: ["A"],
    });
    assert.isTrue(cyclic.passed);
    assert.deepStrictEqual(cyclic.reachable, ["A", "B"]);
    const allowed = W.evaluateSeamDependencies({
      graph: new Map([
        ["A", ["B"]],
        ["B", ["C"]],
        ["C", []],
      ]),
      allowlist: ["C"],
      tags: new Map<string, W.EffectTag>([
        ["A", "pure"],
        ["B", "pure"],
        ["C", "floatArith"],
      ]),
      roots: ["A"],
    });
    assert.isTrue(allowed.passed);
    const allowedCycle = W.evaluateSeamDependencies({
      graph: [
        ["A", ["B"]],
        ["B", ["A"]],
      ],
      allowlist: ["B"],
      tags: [
        ["A", "pure"],
        ["B", "floatArith"],
      ],
      roots: ["A"],
    });
    assert.isTrue(allowedCycle.passed);
    assert.deepStrictEqual(allowedCycle.reachable, ["A", "B"]);
    assert.deepStrictEqual(allowed.violations, []);
    assert.isTrue(R.isSuccess(W.decodeSeamDepsVerdict(allowed)));
    assert.isTrue(
      R.isFailure(W.decodeSeamDepsVerdict({ ...allowed, extra: 1 }))
    );
  });
});
