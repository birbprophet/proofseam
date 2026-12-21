import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";

import { F } from "./helpers.ts";

const finding = F.finding;
const check = (report: W.WitnessReport, block: boolean) => {
  assert.strictEqual(report.blocking, block);
  assert.strictEqual(W.effectiveBlocking(report), block);
  assert.include(W.renderPrReport(report), block ? "(BLOCK)" : "(PASS)");
};

const threshold = (expr: string, conclusion: string, name = "eligible") =>
  `def limit (x : Nat) := ${expr}
theorem ${name} (x : Nat) (h : limit x ≥ 10) : ${conclusion} := by unfold limit at h; omega
`;
const consequence = "x / 10 ≥ 1";
const eligible = threshold("x", consequence);
const fee = "def fee (x : Nat) := x / 10\n";
const feeBound =
  fee + "theorem cap (x : Nat) : fee x ≤ x := by unfold fee; omega\n";
const clamp = (n: string) =>
  `def limit (_ : Nat) := ${n}
def clamp (x : Nat) := max x (limit x)
theorem bound (x : Nat) : clamp x ≥ limit x := by unfold clamp; omega
`;
for (const [label, baseSource, headSource] of [
  ["impossible hypothesis", eligible, threshold("0", consequence)],
  ["narrowed hypothesis", eligible, threshold("x / 100", consequence)],
  [
    "vacuous strengthening",
    eligible,
    threshold("0", consequence + " ∧ x = 999", "renamed"),
  ],
  ["weakened function bound", clamp("7"), clamp("1")],
  [
    "unrelated equality",
    feeBound,
    fee + "theorem cap (x : Nat) : 1 = 1 := rfl\n",
  ],
  [
    "unrelated rename",
    feeBound,
    fee + "theorem dummy (x : Nat) : 1 = 1 := rfl\n",
  ],
  [
    "imported namesake",
    "namespace Std.BaseMutex\ntheorem new : 1 = 1 := rfl\nend Std.BaseMutex\n",
    "import Std.Sync.Mutex\ndef keep : Nat := 1\n",
  ],
] as const) {
  it.live(`blocks ${label}`, () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({ baseSource, headSource });
      check(report, true);
    })
  );
}

const safe = (hyp: string, result = "x + fee x ≥ 10", name = "safe") =>
  `${fee}theorem ${name} (x : Nat) (h : ${hyp}) : ${result} := by first | contradiction | omega\n`;
const limited = (predicate: string) =>
  `${fee}def limit (x : Nat) : Prop := ${predicate}
theorem safe (x : Nat) (h : limit x) : x + fee x ≥ 10 := by unfold limit at h; first | contradiction | omega
`;
const valid = (predicate: string, proof: string) =>
  `${fee}def validFee (x : Nat) : Prop := ${predicate}
theorem cap (x : Nat) : validFee x := by ${proof}
`;
const total = "def total (x : Nat) := x + fee x\n";
const baseSafe = safe("x ≥ 10");
for (const [label, baseSource, headSource] of [
  ["false assumption", baseSafe, safe("False", "fee x = 999")],
  [
    "false assumption on rename",
    baseSafe,
    safe("False", "fee x = 999", "renamed"),
  ],
  ["narrower inputs", baseSafe, safe("x ≥ 100")],
  ["reflexive result", baseSafe, safe("x ≥ 10", "fee x = fee x")],
  ["false predicate", limited("x ≥ 10"), limited("False")],
  ["narrower predicate", limited("x ≥ 10"), limited("x ≥ 100")],
  [
    "empty predicate",
    valid("fee x ≤ x", "unfold validFee fee; omega"),
    valid("True", "trivial"),
  ],
  ...A.map(
    ["cap", "dummy"],
    (name) =>
      [
        `indirect reference in ${name}`,
        feeBound + total,
        fee + total + `theorem ${name} (x : Nat) : total x = total x := rfl\n`,
      ] as const
  ),
] as const) {
  it.live(`checks contract loss with ${label}`, () =>
    E.gen(function* () {
      check(yield* W.diffLeanSpecs({ baseSource, headSource }), true);
    })
  );
}

const pick = "def pick {α : Type u} (a _ : α) : α := a\n";
const aliasedFee =
  "abbrev FeeFn := Nat → Nat\ndef fee : FeeFn := fun x => x / 10\n";
const specAlias = "abbrev Spec := Prop\n";
for (const [label, defs, before, after] of [
  [
    "polymorphic",
    pick,
    "cap (x y : Nat) : pick x y = x := rfl",
    "cap (x y : Nat) : True := trivial",
  ],
  [
    "renamed polymorphic",
    pick,
    "cap (x y : Nat) : pick x y = x := rfl",
    "dummy (x y : Nat) : 1 = 1 := rfl",
  ],
  [
    "aliased function",
    aliasedFee,
    "cap (x : Nat) : fee x ≤ x := by unfold fee; omega",
    "cap (x : Nat) : True := trivial",
  ],
  [
    "configuration",
    "structure Cfg where fee : Nat → Nat\ndef cfg : Cfg := ⟨fun x => x / 10⟩\n",
    "cap (x : Nat) : cfg.fee x ≤ x := by simp [cfg]; omega",
    "cap (x : Nat) : True := trivial",
  ],
  [
    "instance",
    "class Scorer (α : Type) where score : α → Nat\ninstance : Scorer Nat where score x := x + 1\n",
    "cap (x : Nat) : Scorer.score x ≥ 1 := by change x + 1 ≥ 1; omega",
    "cap (x : Nat) : True := trivial",
  ],
  [
    "constant",
    "def maxFee : Nat := 100\n",
    "cap : maxFee > 0 := by decide",
    "cap : True := trivial",
  ],
] as const) {
  it.live(`retains the ${label} subject`, () =>
    E.gen(function* () {
      const source = (statement: string) =>
        defs + "theorem " + statement + "\n";
      check(
        yield* W.diffLeanSpecs({
          baseSource: source(before),
          headSource: source(after),
        }),
        true
      );
    })
  );
}
it.live("compares predicates behind a Prop alias", () =>
  E.gen(function* () {
    const source = (pred: string, proof: string) =>
      specAlias +
      fee +
      `def valid (x : Nat) : Spec := ${pred}\ntheorem cap (x : Nat) : valid x := by ${proof}\n`;
    const baseSource = source("fee x ≤ x", "unfold valid fee; omega");
    const [weak, equiv] = yield* E.all(
      [
        W.diffLeanSpecs({
          baseSource,
          headSource: source("True", "trivial"),
        }),
        W.diffLeanSpecs({ baseSource, headSource: feeBound }),
      ],
      { concurrency: 2 }
    );
    check(weak, true);
    check(equiv, false);
    assert.strictEqual(finding(equiv, "cap")?.direction, "equivalent");
  })
);
it.live("compares value binders after hypotheses in both directions", () =>
  E.gen(function* () {
    const source = (extra: string) =>
      `def f (x y : Nat) : Nat := x + y + 1
theorem bound (x : Nat) (h : x ≥ 10) (y : Nat) : f x y ≥ x + y${extra} := by unfold f; omega
`;
    const [rStrong, rWeak] = yield* E.all(
      [
        W.diffLeanSpecs({ baseSource: source(""), headSource: source(" + 1") }),
        W.diffLeanSpecs({ baseSource: source(" + 1"), headSource: source("") }),
      ],
      { concurrency: 2 }
    );
    check(rStrong, false);
    assert.strictEqual(finding(rStrong, "bound")?.direction, "stronger");
    check(rWeak, true);
    assert.strictEqual(finding(rWeak, "bound")?.direction, "weaker");
  })
);
it.live("retains a constant subject across an equivalent edit", () =>
  E.gen(function* () {
    check(
      yield* W.diffLeanSpecs({
        baseSource:
          "def limit : Nat := 100\ntheorem cap : limit > 0 := by decide\n",
        headSource:
          "def limit : Nat := 50 + 50\ntheorem cap : True := trivial\n",
      }),
      true
    );
  })
);
