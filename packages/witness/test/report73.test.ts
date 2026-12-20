import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as Str from "effect/String";

import { F } from "./helpers.ts";

type Finding = W.DeclFinding;
const base = (over: Partial<Finding> = {}): Finding => ({
  name: "Foo.check",
  declKind: "theorem",
  kind: "SPEC_CHANGED",
  direction: "stronger",
  coveringTheorems: [],
  unfoldedDeps: [],
  detail: "head stronger than base",
  unmentioned: false,
  witness: { input: "x = 0", baseOutcome: "rejects", headOutcome: "accepts" },
  ...over,
});
const noWit = (f: Finding): Finding => {
  const { witness: _w, ...rest } = f;
  return rest;
};
const report = F.reportFixture;
const R = (
  findings: ReadonlyArray<Finding>,
  over: Partial<W.WitnessReport> = {}
) => W.renderPrReport(report(findings, over));
const rr = (fs: ReadonlyArray<Finding>, over: Partial<W.WitnessReport> = {}) =>
  R(fs, { verdict: "REFACTOR_ONLY", blocking: false, ...over });
const bad = (md: string) => {
  assert.include(md, "(BLOCK)");
  assert.isFalse(Str.includes("(PASS)")(md));
};
const low = Str.toLowerCase;
const has = (md: string, s: string) => Str.includes(s)(md);
const lines = (md: string) => Str.split("\n")(md);
const rows = (md: string, name: string) =>
  A.filter(lines(md), (ln) => Str.startsWith("|")(ln) && has(ln, `\`${name}\``))
    .length;
const wit = (input: string, b: string, h: string): Partial<Finding> => ({
  witness: { input, baseOutcome: b, headOutcome: h },
});
const mk = (
  name: string,
  kind: Finding["kind"],
  direction: Finding["direction"],
  over: Partial<Finding> = {}
): Finding => base({ name, kind, direction, ...over });
const SEV = ["SILENT_WEAKENING", "UNCOVERED_CHANGE"] as const;
const ANYV = ["SPEC_CHANGED", "SILENT_WEAKENING", "REFACTOR_ONLY"] as const;
const DIRS = ["weaker", "stronger", "incomparable", "unknown"] as const;
const perms = <X>(xs: ReadonlyArray<X>): Array<Array<X>> =>
  xs.length <= 1
    ? [[...xs]]
    : A.flatMap(xs, (x, i) =>
        A.map(perms(A.filter(xs, (_, j) => j !== i)), (rest) => [x, ...rest])
      );

describe("renderPrReport duplicate findings (#73)", () => {
  it("preserves valid duplicates and distinct witnesses", () => {
    const alt = base(wit("x = 1", "rejects", "accepts"));
    for (const fs of [
      [base(), base()],
      [base(), alt],
    ]) {
      const md = R(fs);
      assert.strictEqual(rows(md, "Foo.check"), 2);
      assert.isFalse(has(low(md), "inconsistent"));
      assert.include(md, "(PASS)");
    }
  });
  it("flags conflicting triples in every permutation", () => {
    const weak = mk(
      "Foo.check",
      "SILENT_WEAKENING",
      "weaker",
      wit("x = 0", "accepts", "rejects")
    );
    for (const trip of perms([weak, weak, base()])) {
      const md = rr(trip);
      assert.strictEqual(rows(md, "Foo.check"), 3);
      assert.isFalse(has(md, "(PASS)"));
      assert.include(md, "(BLOCK)");
      assert.include(low(md), "inconsistent");
    }
  });
  it("flags conflicting witness outcomes for one name", () => {
    const md = R([base(), base(wit("x = 0", "accepts", "rejects"))]);
    assert.isFalse(has(md, "(PASS)"));
    assert.include(low(md), "inconsistent");
  });
  it("renders literal backslashes exactly once", () => {
    const md = R([
      noWit(base({ name: "weird\\name", renamedTo: "next\\name" })),
    ]);
    assert.include(md, "`weird\\name` → `next\\name`");
    assert.isFalse(has(md, "weird\\\\name"));
  });
  it("shows both rename endpoints without a witness", () => {
    const f = noWit(
      base({
        name: "Foo.positive",
        renamedTo: "Foo.better",
        direction: "unknown",
        detail: "renamed to Foo.better; proof search inconclusive",
      })
    );
    const md = R([f], { blocking: true });
    assert.include(md, "`Foo.positive` → `Foo.better`");
    assert.include(md, "proof search inconclusive");
  });
  it("shows rename endpoints parsed from detail alongside a witness", () => {
    const d = "renamed to Foo.better but weakened via cut";
    const md = R([base({ detail: d })]);
    assert.include(md, "`Foo.check` → `Foo.better`");
    assert.include(md, "x = 0");
    assert.include(md, d);
  });
  it("never gives unresolved findings a clean PASS", () => {
    const md = R([base({ direction: "unknown" })]);
    assert.isFalse(has(md, "(PASS)"));
    assert.include(md, "unresolved=1");
  });
  it("matches API categories in Markdown with disclosure separate", () => {
    const findings = [
      mk("gone", "SILENT_WEAKENING", "removed"),
      mk("weak", "SILENT_WEAKENING", "weaker"),
      mk("new", "UNCOVERED_CHANGE", "incomparable", { declKind: "def" }),
      noWit(base({ name: "mystery", direction: "unknown" })),
      base({ name: "quiet", unmentioned: true }),
    ];
    const md = R(findings, {
      verdict: "UNMENTIONED_DELTA",
      blocking: true,
      unmentionedSymbols: ["quiet"],
    });
    const sum =
      "removed=1, weakened=1, introduced=1, unresolved=2. Disclosure (unmentioned): 1.";
    assert.include(md, sum);
    assert.include(md, "Unmentioned: `quiet`");
    for (const f of findings) assert.strictEqual(rows(md, f.name), 1);
    const n = A.filter(lines(md), (ln) => Str.startsWith("| `")(ln)).length;
    assert.strictEqual(n, findings.length);
    assert.include(md, "| Declaration | Kind | Direction | Witness / Detail |");
  });
  it("blocks empty non-REFACTOR_ONLY verdicts with blocking false", () => {
    for (const verdict of ["SPEC_CHANGED", ...SEV] as const) {
      const md = R([], { verdict, blocking: false });
      bad(md);
      assert.isFalse(has(md, "No behavioral drift detected."));
    }
  });
  it("blocks severe verdicts with blocking false", () => {
    for (const verdict of SEV) {
      const md = R([base()], { verdict, blocking: false });
      assert.include(md, "(BLOCK)");
      assert.include(low(md), "warning:");
      assert.include(low(md), "contradict");
    }
  });
  it("blocks severe findings under any verdict with blocking false", () => {
    const cases = [
      mk("Foo.check", "SILENT_WEAKENING", "weaker"),
      mk("Foo.check", "UNCOVERED_CHANGE", "stronger"),
    ];
    for (const f of cases)
      for (const verdict of ANYV) {
        const md = R([f], { verdict, blocking: false });
        bad(md);
        assert.include(low(md), "contradict");
      }
  });
  it("blocks actionable SPEC_CHANGED under REFACTOR_ONLY", () => {
    bad(rr([base({ kind: "UNMENTIONED_DELTA" })]));
    const md = rr([base()]);
    bad(md);
    assert.include(low(md), "contradict");
  });
  it("blocks non-equivalent REFACTOR_ONLY findings", () => {
    for (const direction of DIRS) {
      const md = rr([mk("Foo.check", "REFACTOR_ONLY", direction)]);
      bad(md);
      assert.isFalse(has(md, "No behavioral drift detected."));
    }
  });
  it("blocks witnessless incomparable findings", () => {
    const md = R([noWit(base({ direction: "incomparable" }))]);
    bad(md);
    assert.include(md, "unresolved=1");
  });
  it("blocks unmentioned disclosure from symbols with empty findings", () => {
    const md = rr([], { unmentionedSymbols: ["Foo.quiet"] });
    bad(md);
    assert.isFalse(has(md, "No behavioral drift detected."));
    assert.include(md, "Disclosure (unmentioned): 1.");
    assert.include(md, "Unmentioned: `Foo.quiet`");
  });
  it("blocks unmentioned findings and unifies disclosure union", () => {
    const fs = [
      mk("Foo.a", "SPEC_CHANGED", "stronger", { unmentioned: true }),
      mk("Foo.b", "SPEC_CHANGED", "stronger", { unmentioned: true }),
    ];
    const md = R(fs, {
      blocking: false,
      unmentionedSymbols: ["Foo.b", "Foo.c"],
    });
    assert.include(md, "(BLOCK)");
    assert.include(md, "Disclosure (unmentioned): 3.");
    assert.include(md, "Unmentioned: `Foo.b`, `Foo.c`, `Foo.a`");
  });
  it("keeps valid producer outputs warning-free PASS", () => {
    const ref = mk("Foo.check", "REFACTOR_ONLY", "equivalent");
    for (const md of [rr([]), rr([ref]), R([base()])]) {
      assert.include(md, "(PASS)");
      assert.isFalse(has(md, "Warning:"));
    }
  });
  it("separates disclosure from conflicting declaration kinds", () => {
    assert.include(R([base(), base({ unmentioned: true })]), "(PASS)");
    assert.include(R([base()], { verdict: "UNMENTIONED_DELTA" }), "(PASS)");
    const md = R([base(), base({ declKind: "axiom" })]);
    bad(md);
    assert.include(low(md), "inconsistent");
  });
  it("does not flag distinct-input witnesses with different outcomes", () => {
    const md = R([
      mk("cut", "SPEC_CHANGED", "stronger", wit("x = 10", "9", "8")),
      mk("cut", "SPEC_CHANGED", "stronger", wit("x = 100", "90", "80")),
    ]);
    assert.strictEqual(rows(md, "cut"), 2);
    assert.include(md, "(PASS)");
    assert.isFalse(has(low(md), "inconsistent"));
  });
  it("anchors rename fallback and trims renamedTo", () => {
    const mdOf = (over: Partial<Finding>) => R([noWit(base(over))]);
    const arrow = "`Foo.check` → `Foo.better`";
    const fb = "`Foo.check` → `Foo.fallback`";
    assert.isFalse(has(mdOf({ detail: "not renamed to anything" }), "→"));
    assert.include(mdOf({ detail: "renamed to Foo.better." }), arrow);
    assert.isFalse(has(mdOf({ detail: "renamed to `Foo.quoted`" }), "→"));
    assert.isFalse(has(mdOf({ renamedTo: "   ", detail: "plain" }), "→"));
    assert.include(
      mdOf({ renamedTo: " ", detail: "renamed to Foo.fallback" }),
      fb
    );
  });
  it("sanitizes toolchain in header", () => {
    const md = R([base()], { toolchain: "evil`\nPASS" });
    assert.isFalse(has(md, "evil`"));
    assert.include(md, "Toolchain: `evil PASS`");
  });
  it("counts unknown across REFACTOR_ONLY findings as unresolved", () => {
    const ref = mk("Foo.ref", "REFACTOR_ONLY", "unknown");
    const md = R([base(), ref]);
    assert.include(md, "(BLOCK)");
    assert.include(md, "unresolved=1");
  });
  it("shares effectiveBlocking with render and CLI --gate exit code", () => {
    const gate = (r: W.WitnessReport) => (W.effectiveBlocking(r) ? 2 : 0);
    const refRep = (
      fs: ReadonlyArray<Finding>,
      over: Partial<W.WitnessReport> = {}
    ) => report(fs, { verdict: "REFACTOR_ONLY", ...over });
    const cases: Array<readonly [W.WitnessReport, boolean]> = [
      [report([noWit(base({ direction: "incomparable" }))]), true],
      [report([base({ direction: "unknown" })]), true],
      [report([base(), base({ direction: "weaker" })]), true],
      [refRep([], { unmentionedSymbols: ["Foo.quiet"] }), true],
      [report([], { verdict: "SPEC_CHANGED" }), true],
      [refRep([mk("Foo.check", "REFACTOR_ONLY", "weaker")]), true],
      [refRep([]), false],
      [report([base()]), false],
      [refRep([mk("Foo.check", "REFACTOR_ONLY", "equivalent")]), false],
    ];
    for (const [r, exp] of cases) {
      const md = W.renderPrReport(r);
      assert.strictEqual(W.effectiveBlocking(r), exp);
      assert.strictEqual(has(md, "(BLOCK)"), exp);
      assert.strictEqual(has(md, "(PASS)"), !exp);
      assert.strictEqual(gate(r), exp ? 2 : 0);
    }
  });
});
