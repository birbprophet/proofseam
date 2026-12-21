import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as E from "effect/Effect";
import * as S from "effect/Schema";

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

for (const title of [undefined, "Do not change bound", "docs"]) {
  it.live(
    `keeps direction independent of the title ${title ?? "(absent)"}`,
    () =>
      E.gen(function* () {
        const [r, weak] = yield* E.all(
          [diff(old, strong, title), diff(strong, old, title)],
          { concurrency: 2 }
        );
        check(r, false);
        const decoded = yield* S.decodeEffect(
          S.fromJsonString(W.WitnessReport)
        )(JSON.stringify(r));
        const p = finding(decoded, "bound");
        assert.strictEqual(r.verdict, "SPEC_CHANGED");
        assert.strictEqual(p?.direction, "stronger");
        assert.strictEqual(p?.renamedTo, "precise");
        assert.include(W.renderPrReport(r), "`bound` → `precise`");
        assert.deepStrictEqual(
          r.unmentionedSymbols,
          title === "docs" ? ["bound"] : []
        );
        check(weak, true);
        assert.strictEqual(finding(weak, "precise")?.direction, "weaker");
        assert.strictEqual(finding(weak, "precise")?.renamedTo, "bound");
      })
  );
}
it.live("reports new theorems and blocks removals", () =>
  E.gen(function* () {
    const [add, rem] = yield* E.all(
      [diff(old, old + strong), diff(old, "", "remove bound")],
      { concurrency: 2 }
    );
    check(add, false);
    assert.strictEqual(finding(add, "precise")?.direction, "added");
    check(rem, true);
  })
);

for (const [label, head, unique] of [
  ["stronger first", strong + bound("same"), true],
  ["equivalent first", bound("same") + strong, true],
  ["two stronger", strong + exact("also"), false],
  ["two stronger reversed", exact("also") + strong, false],
  ["two equivalent", bound("a") + bound("b"), false],
] as const) {
  it.live(`checks rename candidates with ${label}`, () =>
    E.gen(function* () {
      const r = yield* diff(old, head);
      check(r, !unique);
      const before = finding(r, "bound");
      assert.strictEqual(before?.renamedTo, unique ? "same" : undefined);
      assert.strictEqual(before?.direction, unique ? "equivalent" : "unknown");
      if (unique) assert.strictEqual(finding(r, "precise")?.direction, "added");
    })
  );
}
it.live("requires a distinct target for each rename", () =>
  E.gen(function* () {
    const reuse = yield* diff(old + bound("second"), strong);
    check(reuse, true);
    for (const name of ["bound", "second"])
      assert.strictEqual(finding(reuse, name)?.direction, "unknown");
  })
);
it.live("keeps an implementation counterexample with the definition", () =>
  E.gen(function* () {
    const r = yield* W.diffLeanSpecs({
      baseSource: f + old,
      headSource: "def f (x : Nat) : Nat := x + 2\n" + old,
    });
    assert.isDefined(finding(r, "f")?.witness);
    assert.isUndefined(finding(r, "bound")?.witness);
    assert.strictEqual(finding(r, "bound")?.direction, "unknown");
    check(r, true);
  })
);
it.live("validates unchanged Lean and rejects cyclic imports", () =>
  E.gen(function* () {
    for (const source of ["invalid Lean", "import _PSMod\n"]) {
      const r = yield* E.exit(
        W.diffLeanSpecs({ baseSource: source, headSource: source })
      );
      assert.strictEqual(r._tag, "Failure");
    }
  })
);

const positive = "def positive (x : Nat) : Prop := x > 0\n";
const ten = "def limit : Nat := 10\n";
const inline = "def isValid (x : Nat) : Prop := f x ≥ x + 1\n";
const lower = (name: string, hyp = "") =>
  `theorem ${name} (x : Nat) ${hyp} : f x ≥ x + 1 := by unfold f; omega\n`;
for (const [helper, hyp, name] of [
  [positive, "positive x", "bound"],
  [positive, "positive x", "boundAll"],
  [ten, "x ≥ limit", "bound"],
] as const) {
  it.live(`recognizes dropping ${hyp} from ${name}`, () =>
    E.gen(function* () {
      const r = yield* diff(
        helper + lower("bound", `(_ : ${hyp})`),
        helper + lower(name)
      );
      check(r, false);
      assert.strictEqual(finding(r, "bound")?.direction, "stronger");
      if (name !== "bound")
        assert.strictEqual(finding(r, "bound")?.renamedTo, name);
    })
  );
}
it.live("recognizes an inlined predicate", () =>
  E.gen(function* () {
    const r = yield* diff(
      inline +
        "theorem bound (x : Nat) : isValid x := by unfold isValid f; omega\n",
      lower("bound")
    );
    check(r, false);
    assert.strictEqual(finding(r, "bound")?.direction, "equivalent");
  })
);
it.live("counts a local addition shadowing an imported theorem once", () =>
  E.gen(function* () {
    const r = yield* W.diffLeanSpecs({
      baseSource: "import Std.Data.HashMap.Basic\ndef keep : Nat := 1\n",
      headSource:
        "def keep : Nat := 1\nnamespace Std.HashMap\ntheorem isEmpty_emptyWithCapacity : 1 = 1 := rfl\nend Std.HashMap\n",
    });
    check(r, false);
    assert.lengthOf(r.findings, 1);
    assert.strictEqual(
      finding(r, "Std.HashMap.isEmpty_emptyWithCapacity")?.direction,
      "added"
    );
  })
);
it.live("uses the agreed input domain to compare actual output bounds", () =>
  E.gen(function* () {
    const spec = (rhs: string) =>
      `theorem bound (x : Nat) (h : x ≥ 10) : f x ≥ ${rhs} := by unfold f; omega\n`;
    const [stronger, weaker] = yield* E.all(
      [diff(spec("10"), spec("x")), diff(spec("x"), spec("10"))],
      { concurrency: 2 }
    );
    check(stronger, false);
    assert.strictEqual(finding(stronger, "bound")?.direction, "stronger");
    check(weaker, true);
    assert.strictEqual(finding(weaker, "bound")?.direction, "weaker");
  })
);
