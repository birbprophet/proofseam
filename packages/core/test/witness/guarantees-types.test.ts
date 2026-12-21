import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as E from "effect/Effect";

import { F } from "./helpers.ts";

const finding = F.finding;
const f = "def f (x : Nat) : Nat := x + 1\n";
const fee = "def fee (x : Nat) := x / 10\n";
const diff = (base: string, head: string, prTitle?: string) =>
  W.diffLeanSpecs({ baseSource: f + base, headSource: f + head, prTitle });
const check = (report: W.WitnessReport, block: boolean) => {
  assert.strictEqual(report.blocking, block);
  assert.strictEqual(W.effectiveBlocking(report), block);
  assert.include(W.renderPrReport(report), block ? "(BLOCK)" : "(PASS)");
};

const amount = (type: string, spec: string) =>
  `abbrev Amount := Nat
def f (x : Amount) : Amount := x + 1
theorem cap (x : ${type}) : f x ${spec}
`;
const weakAmount = amount("Amount", "≥ x := Nat.le_succ x");
const exactAmount = amount("Amount", "= x + 1 := rfl");
const functionBound = (value: string) =>
  `abbrev FeeFn := Nat → Nat
theorem cap (g : FeeFn) (x : Nat) (h : g x ≥ 10) : g x ≥ ${value} := by omega
`;
const pred = (spec: string, generic = false) =>
  `${fee}abbrev Pred ${generic ? "(α : Type) := α" : ":= Nat"} → Prop
def valid : Pred${generic ? " Nat" : ""} := fun x => ${spec}
theorem cap (x : Nat) : valid x := by unfold valid; first | trivial | unfold fee; omega
`;
const score = (value: string, statement: string) =>
  `class Scorer (α : Type) where score : α → Nat
instance : Scorer Nat where score x := ${value}
theorem ${statement}
`;
const scoreBound = score(
  "x + 1",
  "cap (x : Nat) : Scorer.score x ≥ 1 := by change x + 1 ≥ 1; omega"
);
const config = (divisor: string, bound: string) =>
  `structure Cfg where fee : Nat → Nat
def cfg : Cfg := ⟨fun x => x / ${divisor}⟩
theorem cap (x : Nat) : cfg.fee x ≤ ${bound} := by change x / ${divisor} ≤ ${bound}; omega
`;
const maxFee =
  "def maxFee : Nat := 100\ntheorem cap : maxFee ≥ 50 := by decide\n";
for (const [label, baseSource, headSource, direction] of [
  ["amount", weakAmount, exactAmount, "stronger"],
  ["amount reverse", exactAmount, weakAmount, "weaker"],
  [
    "amount inline",
    weakAmount,
    amount("Nat", "≥ x := Nat.le_succ x"),
    "equivalent",
  ],
  ["function", functionBound("5"), functionBound("10"), "stronger"],
  [
    "changed instance",
    scoreBound,
    score("x", "cap (x : Nat) : Scorer.score x ≥ 0 := by omega"),
    "weaker",
  ],
  [
    "instance rename",
    scoreBound,
    score("x + 2", "dummy (x : Nat) : 1 = 1 := rfl"),
    "removed",
  ],
  ["changed configuration", config("10", "x"), config("5", "x + 1"), "weaker"],
  [
    "constant rename",
    maxFee,
    "def maxFee : Nat := 50\ntheorem dummy : 1 = 1 := rfl\n",
    "removed",
  ],
  [
    "changed constant",
    maxFee,
    "def maxFee : Nat := 50\ntheorem cap : maxFee ≥ 10 := by decide\n",
    "weaker",
  ],
] as const) {
  it.live(`compares a typed guarantee for ${label}`, () =>
    E.gen(function* () {
      const r = yield* W.diffLeanSpecs({ baseSource, headSource });
      assert.strictEqual(finding(r, "cap")?.direction, direction);

      check(r, direction === "weaker" || direction === "removed");
    })
  );
}
for (const [label, baseSource, headSource, direction] of [
  ["predicate", pred("fee x ≤ x"), pred("fee x = x / 10"), "stronger"],
  [
    "generic predicate",
    pred("fee x ≤ x", true),
    pred("fee x = x / 10", true),
    "stronger",
  ],
  [
    "predicate equivalence",
    pred("fee x ≤ x"),
    pred("fee x < x + 1"),
    "equivalent",
  ],
  ["predicate weakening", pred("fee x ≤ x"), pred("True"), "weaker"],
] as const) {
  it.live(`compares a typed guarantee for ${label}`, () =>
    E.gen(function* () {
      const r = yield* W.diffLeanSpecs({ baseSource, headSource });
      for (const name of ["cap", "valid"])
        assert.strictEqual(finding(r, name)?.direction, direction);
      check(r, direction === "weaker");
    })
  );
}

const identitySpec = (type: string) =>
  `abbrev Amount := ${type}
def Wrapped := Option Amount
def identityAmount (x : Amount) : Amount := x
def wrap (x : Wrapped) : Wrapped := x
theorem kept (x : Amount) : identityAmount x = x := rfl
theorem wrapped (x : Wrapped) : wrap x = x := rfl
`;

it.live("reports changed helper signatures through type aliases", () =>
  E.gen(function* () {
    const r = yield* diff(identitySpec("Nat"), identitySpec("Bool"));
    check(r, true);
    for (const name of ["identityAmount", "wrap"]) {
      assert.strictEqual(finding(r, name)?.direction, "incomparable");
      assert.include(W.renderPrReport(r), `\`${name}\` (def)`);
    }
  })
);

it.live("preserves helper signatures through equivalent type aliases", () =>
  E.gen(function* () {
    const r = yield* diff(identitySpec("Nat"), identitySpec("id Nat"));
    check(r, false);
    for (const name of ["identityAmount", "wrap"])
      assert.strictEqual(finding(r, name)?.direction, "equivalent");
  })
);

const guarded = (valid: string, result: string) =>
  `def valid (x : Nat) : Prop := ${valid}
def guarded (x : Nat) (_ : valid x) : Nat := x
def P (x : Nat) (_ : valid x) : Prop := ${result}
theorem cap (x : Nat) (h : valid x) : guarded x h = x := rfl
theorem t (x : Nat) (h : valid x) : P x h → True := fun _ => trivial
`;

for (const [result, direction] of [
  ["x > 0", "equivalent"],
  ["True", "weaker"],
] as const) {
  it.live(
    `keeps a guarded predicate ${direction} across an equivalent hypothesis`,
    () =>
      E.gen(function* () {
        const r = yield* diff(
          guarded("x ≤ 10", "x > 0"),
          guarded("x < 11", result)
        );
        for (const name of ["valid", "guarded", "cap"])
          assert.strictEqual(finding(r, name)?.direction, "equivalent");
        assert.strictEqual(finding(r, "P")?.direction, direction);
        check(r, direction === "weaker");
      })
  );
}

it.live(
  "reuses equivalent type families and dependent indices in signatures",
  () =>
    E.gen(function* () {
      const spec = (choice: string, size: string) =>
        `abbrev Amount (b : Bool) : Type := ${choice}
def b1 (b : Bool) (x : Amount b) : Amount b := x
theorem kept (b : Bool) (x : Amount b) : b1 b x = x := rfl
def sz (n : Nat) := ${size}
def idVec (n : Nat) (x : BitVec (sz n)) := x
theorem keptVec (n : Nat) (x : BitVec (sz n)) : idVec n x = x := rfl
`;
      const r = yield* diff(
        spec("if b then Nat else Bool", "n + 0"),
        spec("if !b then Bool else Nat", "0 + n")
      );
      for (const name of ["b1", "idVec", "kept", "keptVec"])
        assert.strictEqual(finding(r, name)?.direction, "equivalent");
      check(r, false);
    })
);

it.live("follows an extracted helper when comparing a guarded weakening", () =>
  E.gen(function* () {
    const spec = (defs: string, result: string) =>
      `${defs}
def apply (x : Nat) (_ : check x) : Nat := x
def weak (x : Nat) (_ : check x) : Prop := ${result}
theorem t (x : Nat) (h : check x) : weak x h → True := fun _ => trivial
`;
    const r = yield* W.diffLeanSpecs({
      baseSource: spec(
        `def rate (x : Nat) : Nat := x + 0
def check (x : Nat) : Prop := rate x ≤ x`,
        "x > 0"
      ),
      headSource: spec(
        `def rate (x : Nat) : Nat := 0 + x
def mid (x : Nat) : Prop := rate x < x + 1
def check (x : Nat) : Prop := mid x`,
        "True"
      ),
    });
    for (const name of ["rate", "check", "apply"])
      assert.strictEqual(finding(r, name)?.direction, "equivalent");
    assert.strictEqual(finding(r, "weak")?.direction, "weaker");
    check(r, true);
  })
);
