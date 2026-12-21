import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import { F } from "./helpers.ts";

const finding = F.finding;
const f = "def f (x : Nat) : Nat := x + 1\n";
const bound = (name: string) =>
  `theorem ${name} (x : Nat) : f x ≥ x := by unfold f; omega\n`;
const exact = (name: string) =>
  `theorem ${name} (x : Nat) : f x = x + 1 := rfl\n`;
const diff = (base: string, head: string, prTitle?: string) =>
  W.diffLeanSpecs({ baseSource: f + base, headSource: f + head, prTitle });
const check = (report: W.WitnessReport, block: boolean) => {
  assert.strictEqual(report.blocking, block);
  assert.strictEqual(W.effectiveBlocking(report), block);
  assert.include(W.renderPrReport(report), block ? "(BLOCK)" : "(PASS)");
};
const old = bound("bound");
const strong = exact("precise");

const indexedDefs = (count: number) =>
  A.join(
    Array.from(
      { length: count },
      (_, i) => `def f${i} (x : Nat) : Nat := x + ${i + 1}\n`
    ),
    ""
  );
const indexedExact = (prefix: string, count: number, offset = 0) =>
  A.join(
    Array.from(
      { length: count },
      (_, i) =>
        `theorem ${prefix}${i} (x : Nat) : f${i + offset} x = x + ${i + offset + 1} := rfl\n`
    ),
    ""
  );

it.live("resolves bulk exact renames above the 36-pair cap", () =>
  E.gen(function* () {
    const defs = indexedDefs(8);
    const r = yield* W.diffLeanSpecs({
      baseSource: defs + indexedExact("old_", 8),
      headSource: defs + indexedExact("new_", 8),
    });
    check(r, false);
    assert.strictEqual(r.verdict, "REFACTOR_ONLY");
    for (let i = 0; i < 8; i++) {
      const f0 = finding(r, `old_${i}`);
      assert.strictEqual(f0?.direction, "equivalent");
      assert.strictEqual(f0?.renamedTo, `new_${i}`);
    }
  })
);

it.live("fails closed on bulk unrelated diffs above the 36-pair cap", () =>
  E.gen(function* () {
    const baseSource = A.join(
      Array.from(
        { length: 15 },
        (_, i) =>
          `theorem old_${i} (x : Nat) (h : x ≥ ${i + 1}) : x + ${i + 1} ≥ ${2 * (i + 1)} := by omega\n`
      ),
      ""
    );
    const headSource = A.join(
      Array.from(
        { length: 15 },
        (_, i) =>
          `theorem new_${i} (x y : Nat) (h : x + y ≥ ${i + 20}) : x + y + 1 ≥ ${i + 21} := by omega\n`
      ),
      ""
    );
    const r = yield* W.diffLeanSpecs({ baseSource, headSource });
    check(r, true);
    assert.strictEqual(r.verdict, "SILENT_WEAKENING");
    assert.lengthOf(r.findings, 30);
    for (let i = 0; i < 15; i++) {
      const rem = finding(r, `old_${i}`);
      assert.strictEqual(rem?.kind, "SILENT_WEAKENING");
      assert.strictEqual(rem?.direction, "removed");
      const add = finding(r, `new_${i}`);
      assert.strictEqual(add?.kind, "SPEC_CHANGED");
      assert.strictEqual(add?.direction, "added");
    }
  })
);

it.live("flags exact canonical rename collisions above the 36-pair cap", () =>
  E.gen(function* () {
    const defs = indexedDefs(9);
    const baseSource =
      defs +
      indexedExact("old_", 7) +
      "theorem dup_old (x : Nat) : f7 x = x + 8 := rfl\n" +
      "theorem dup_left (x : Nat) : f8 x = x + 9 := rfl\n" +
      "theorem dup_right (x : Nat) : f8 x = x + 9 := rfl\n";
    const headSource =
      defs +
      indexedExact("new_", 7) +
      "theorem dup_a (x : Nat) : f7 x = x + 8 := rfl\n" +
      "theorem dup_b (x : Nat) : f7 x = x + 8 := rfl\n" +
      "theorem dup_target (x : Nat) : f8 x = x + 9 := rfl\n";
    const r = yield* W.diffLeanSpecs({ baseSource, headSource });
    check(r, true);
    for (let i = 0; i < 7; i++) {
      const f0 = finding(r, `old_${i}`);
      assert.strictEqual(f0?.direction, "equivalent");
      assert.strictEqual(f0?.renamedTo, `new_${i}`);
    }
    const oneToTwo = finding(r, "dup_old");
    assert.strictEqual(oneToTwo?.direction, "unknown");
    assert.isUndefined(oneToTwo?.renamedTo);
    assert.include(oneToTwo?.detail ?? "", "ambiguous rename: dup_a, dup_b");
    for (const name of ["dup_left", "dup_right"]) {
      const twoToOne = finding(r, name);
      assert.strictEqual(twoToOne?.direction, "unknown");
      assert.isUndefined(twoToOne?.renamedTo);
      assert.include(twoToOne?.detail ?? "", "ambiguous rename: dup_target");
    }
    for (const name of ["dup_a", "dup_b", "dup_target"])
      assert.isUndefined(finding(r, name));
  })
);

it.live("resolves mixed exact and semantic renames above the 36-pair cap", () =>
  E.gen(function* () {
    const defs = indexedDefs(7) + f;
    const r = yield* W.diffLeanSpecs({
      baseSource: defs + indexedExact("old_", 7) + old,
      headSource: defs + indexedExact("new_", 7) + strong,
    });
    check(r, false);
    for (let i = 0; i < 7; i++) {
      const f0 = finding(r, `old_${i}`);
      assert.strictEqual(f0?.direction, "equivalent");
      assert.strictEqual(f0?.renamedTo, `new_${i}`);
    }
    const sem = finding(r, "bound");
    assert.strictEqual(sem?.direction, "stronger");
    assert.strictEqual(sem?.renamedTo, "precise");
  })
);

it.live(
  "matches visibility moves before exact indexing above the 36-pair cap",
  () =>
    E.gen(function* () {
      const defs = indexedDefs(7) + f;
      const baseSource =
        defs +
        indexedExact("old_", 7) +
        "private theorem secret (x : Nat) : f x ≥ x := by unfold f; omega\n";
      const headSource =
        defs +
        indexedExact("new_", 7) +
        "theorem secret (x : Nat) : f x = x + 1 := rfl\n";
      const r = yield* W.diffLeanSpecs({ baseSource, headSource });
      check(r, false);
      for (let i = 0; i < 7; i++) {
        const f0 = finding(r, `old_${i}`);
        assert.strictEqual(f0?.direction, "equivalent");
        assert.strictEqual(f0?.renamedTo, `new_${i}`);
      }
      const vis = A.filter(
        r.findings,
        (item) => item.renamedTo === "secret"
      )[0];
      assert.isDefined(vis);
      assert.strictEqual(vis.direction, "stronger");
    })
);

it.live(
  "prevents function result changes from refuting renamed or stronger-looking theorems",
  () =>
    E.gen(function* () {
      const f2 = "def f (x : Nat) : Nat := x + 2\n";
      const [renamed, tightened] = yield* E.all(
        [
          W.diffLeanSpecs({
            baseSource: f + bound("bound"),
            headSource: f2 + bound("bound2"),
          }),
          W.diffLeanSpecs({
            baseSource: `${f}theorem pos (x : Nat) : f x ≥ 1 := by unfold f; omega\n`,
            headSource: `${f2}theorem pos (x : Nat) : f x ≥ 2 := by unfold f; omega\n`,
          }),
        ],
        { concurrency: 2 }
      );
      check(renamed, true);
      assert.isDefined(finding(renamed, "f")?.witness);
      assert.isUndefined(finding(renamed, "bound")?.witness);
      assert.isUndefined(finding(renamed, "bound2")?.witness);

      check(tightened, true);
      assert.isDefined(finding(tightened, "f")?.witness);
      assert.strictEqual(finding(tightened, "pos")?.direction, "unknown");
      assert.isUndefined(finding(tightened, "pos")?.witness);
    })
);

it.live("keeps arity refactor f x -> f x 0 explicit instead of weakening", () =>
  E.gen(function* () {
    const r = yield* W.diffLeanSpecs({
      baseSource: `${f}theorem pos (x : Nat) : f x ≥ 1 := by unfold f; omega\n`,
      headSource:
        "def f (x _ : Nat) : Nat := x + 1\ntheorem pos (x : Nat) : f x 0 ≥ 1 := by unfold f; omega\n",
    });
    check(r, true);
    const p = finding(r, "pos");
    assert.strictEqual(p?.direction, "unknown");
    assert.isUndefined(p?.witness);
  })
);

it.live(
  "blocks ambiguous weaker renames and ambiguous visibility moves in any order",
  () =>
    E.gen(function* () {
      const weakA =
        "theorem weak_a (x : Nat) : f x ≥ x := by unfold f; omega\n";
      const weakB =
        "theorem weak_b (x : Nat) : f x ≥ x := by unfold f; omega\n";
      const privBase =
        "private theorem vis (x : Nat) : f x ≥ x := by unfold f; omega\n";
      const pubRoot = "theorem vis (x : Nat) : f x ≥ x := by unfold f; omega\n";
      const pubMod =
        "namespace _PSMod\ntheorem vis (x : Nat) : f x ≥ x := by unfold f; omega\nend _PSMod\n";
      const [w1, w2, twoToOneWeak, v1, v2] = yield* E.all(
        [
          diff(strong, weakA + weakB),
          diff(strong, weakB + weakA),
          diff(exact("e1") + exact("e2"), weakA),
          diff(privBase, pubRoot + pubMod),
          diff(privBase, pubMod + pubRoot),
        ],
        { concurrency: 2 }
      );
      for (const r of [w1, w2]) {
        check(r, true);
        const p = finding(r, "precise");
        assert.strictEqual(p?.direction, "unknown");
        assert.isUndefined(p?.renamedTo);
        assert.include(p?.detail ?? "", "ambiguous rename: weak_a, weak_b");
      }
      check(twoToOneWeak, true);
      for (const name of ["e1", "e2"]) {
        assert.strictEqual(finding(twoToOneWeak, name)?.direction, "unknown");
        assert.isUndefined(finding(twoToOneWeak, name)?.renamedTo);
      }
      for (const r of [v1, v2]) {
        check(r, true);
        const p = A.filter(r.findings, (item) =>
          Str.endsWith(".vis")(item.name)
        )[0];
        assert.strictEqual(p?.direction, "unknown");
        assert.isUndefined(p?.renamedTo);
        assert.include(p?.detail ?? "", "ambiguous rename: _PSMod.vis, vis");
      }
    })
);
