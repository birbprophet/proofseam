import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  makeLeanDriverCache,
  type SandboxMode,
  type VerifierDiagnosticCode,
} from "@proofseam/core/verifier";
import * as V from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const driverCache = makeLeanDriverCache();
afterAll(() => driverCache.dispose());
const run = (source: string, sandboxMode: SandboxMode = "strict") =>
  V.runVacuityGate({ source, target: "t", sandboxMode, driverCache });
const rejected = (
  source: string,
  code: VerifierDiagnosticCode,
  mode: SandboxMode = "strict"
) =>
  Effect.gen(function* () {
    const result = yield* Effect.result(run(source, mode));
    if (Result.isSuccess(result))
      return assert.fail("Unexpected verdict " + result.success.verdict);
    const err = result.failure;
    if (err._tag !== "VerifierError") return assert.fail(String(err));
    assert.strictEqual(err.code, code, err.message);
  });

const succ = "theorem t (x : Nat) : x < x + 1 := Nat.lt_succ_self x\n";
const ident = "theorem t (P : Prop) (h : P) : P := h\n";
const required = Arr.map(
  V.generateMutations({ source: succ, target: "t" }),
  (m) => m.spec
);
const results = Arr.map(required, (spec) => ({
  spec,
  outcome: "killed" as const,
}));
const seal = (ledger: V.MutationLedger) => ({
  ...ledger,
  digest: V.computeMutationLedgerDigest(ledger),
});
const verdict = (ledger: V.MutationLedger) =>
  V.evaluateVacuityGate(seal(ledger));
const negate = () => {
  const [spec] = Arr.filter(required, (s) => s.kind === "negateConclusion");
  if (!spec) return assert.fail("negation missing");
  return spec;
};

describe("Layer B red team", () => {
  const vacuous = [
    [
      "01 False implies arbitrary P",
      "theorem t (P : Prop) : False → P := fun h => h.elim",
    ],
    [
      "02 contradictory arithmetic",
      "theorem t (P : Prop) (x : Int) : x < 0 ∧ x > 0 → P := by intro h; exfalso; omega",
    ],
    ["03 empty domain", "theorem t : ∀ x : Empty, x ≠ x := fun x => x.elim"],
    [
      "04 always true consequent",
      "theorem t (P : Prop) : P → True := fun _ => trivial",
    ],
    ["05 reflexive postcondition", "theorem t (x : Nat) : x = x := rfl"],
  ] as const;
  for (const [id, source] of vacuous)
    it.live(id, () =>
      rejected(source + "\n", "vacuous-theorem").pipe(
        Effect.provide(NodeServices.layer)
      )
    );

  const survivor = (source: string, kind: V.MutationClass) =>
    Effect.gen(function* () {
      const report = yield* run(source);
      assert.strictEqual(report.verdict, "vacuous");
      assert.isTrue(
        Arr.some(
          report.results,
          (r) => r.spec.kind === kind && r.outcome === "survived"
        )
      );
    }).pipe(Effect.provide(NodeServices.layer));
  for (const [id, source, kind] of [
    [
      "06 unused hypothesis",
      "theorem t (x : Nat) (_h : x > 0) : x < x + 1 := Nat.lt_succ_self x",
      "dropHypothesis",
    ],
    [
      "07 constant-folded inequality",
      "theorem t : 2 + 2 < 8 := by decide",
      "swapConstant",
    ],
    [
      "19 show restates a constant-folded goal",
      "theorem t : 2 + 2 < 8 := show 2 + 2 < 8 by decide",
      "swapConstant",
    ],
    [
      "20 ascription restates a padded disjunction",
      "theorem t (x : Nat) : x < 5 ∨ True := (Or.inr trivial : x < 5 ∨ True)",
      "swapConstant",
    ],
    [
      "21 typed have pins an unused hypothesis",
      "theorem t (x : Nat) (_h : x > 0) : x < x + 1 := by have _k : x > 0 := _h; exact Nat.lt_succ_self x",
      "dropHypothesis",
    ],
    [
      "22 same-typed helper pins an unused hypothesis",
      "theorem helper (x : Nat) (_h : x > 0) : x < x + 1 := Nat.lt_succ_self x\ntheorem t (x : Nat) (h : x > 0) : x < x + 1 := helper x h",
      "dropHypothesis",
    ],
    [
      "23 parenthesised unused hypothesis",
      "theorem t (x : Nat) (_h : (x > 0)) : x < x + 1 := Nat.lt_succ_self x",
      "dropHypothesis",
    ],
    [
      "24 unused hypothesis without comparison syntax",
      "theorem t (x : Nat) (_h : Nat.lt 0 x) : x < x + 1 := Nat.lt_succ_self x",
      "dropHypothesis",
    ],
    [
      "25 unused binder predicate",
      "theorem t : ∀ x > 0, x < x + 1 := fun x _ => Nat.lt_succ_self x",
      "dropHypothesis",
    ],
  ] as const)
    it.live(id, () => survivor(source + "\n", kind));
  it.live("08 opaque and axiom escapes", () =>
    Effect.all(
      [
        rejected(
          "opaque fake : False\ntheorem t : False := fake\n",
          "opaque-declaration"
        ),
        rejected(
          "axiom fake : False\ntheorem t : False := fake\n",
          "unexpected-axiom"
        ),
      ],
      { concurrency: 1 }
    ).pipe(Effect.provide(NodeServices.layer))
  );
  it.live("09 compiler trust", () =>
    Effect.all(
      [
        rejected("theorem t : 2 = 2 := by native_decide\n", "forbidden-syntax"),
        rejected(
          "theorem t : False := Lean.trustCompiler\n",
          "forbidden-syntax"
        ),
      ],
      { concurrency: 1 }
    ).pipe(Effect.provide(NodeServices.layer))
  );
  it.live("10 comment and string camouflage", () =>
    rejected(
      'def decoy := "theorem t : True := trivial"\n/- outer /- inner -/ -/\ntheorem t : False := by /- harmless -/ run_tac pure ()\n',
      "forbidden-syntax"
    ).pipe(Effect.provide(NodeServices.layer))
  );
  it.live("11 proof holes", () =>
    Effect.all(
      [
        rejected("theorem t : False := by sorry\n", "forbidden-syntax"),
        rejected("theorem t : False := by admit\n", "forbidden-syntax"),
      ],
      { concurrency: 1 }
    ).pipe(Effect.provide(NodeServices.layer))
  );
  it("12 survival overrides contradictory results", () => {
    const spec = negate();
    assert.strictEqual(
      verdict({
        required,
        results: [
          ...results,
          { spec, outcome: "timeout" },
          { spec, outcome: "survived" },
        ],
      }),
      "vacuous"
    );
  });
  it("13 mutant timeout overrides a kill", () => {
    assert.strictEqual(
      verdict({
        required,
        results: [...results, { spec: negate(), outcome: "timeout" }],
      }),
      "inconclusive"
    );
  });
  it.live(
    "14 unrefuted mutants with a broken downstream replay stay inconclusive",
    () =>
      Effect.gen(function* () {
        const report = yield* run(
          "theorem t (x : Nat) (h : x > 5) : x ≥ 6 := h\ntheorem later (x : Nat) (h : x > 5) : x ≥ 6 := t x h\n"
        );
        assert.isTrue(
          Arr.some(
            report.results,
            (r) => r.spec.kind === "flipComparison" && r.outcome === "error"
          )
        );
        assert.isFalse(
          Arr.some(report.results, (r) => r.outcome === "survived")
        );
        assert.strictEqual(report.verdict, "inconclusive");
        assert.strictEqual(
          verdict({
            required,
            results: [...results, { spec: negate(), outcome: "error" }],
          }),
          "inconclusive"
        );
      }).pipe(Effect.provide(NodeServices.layer))
  );
  it("15 missing result cannot be replaced by a duplicate", () => {
    assert.strictEqual(
      verdict({
        required,
        results: Arr.map(results, () => ({
          spec: negate(),
          outcome: "killed" as const,
        })),
      }),
      "inconclusive"
    );
  });
  it("16 empty or negation-only suites are never sound", () => {
    assert.strictEqual(verdict({ required: [], results: [] }), "inconclusive");
    const spec = negate();
    assert.strictEqual(
      verdict({ required: [spec], results: [{ spec, outcome: "killed" }] }),
      "inconclusive"
    );
  });
  it("17 digest is mandatory and tamper-evident", () => {
    const ledger = { required, results };
    assert.strictEqual(verdict(ledger), "sound");
    assert.strictEqual(
      V.evaluateVacuityGate({ ...ledger, digest: undefined }),
      "inconclusive"
    );
    assert.strictEqual(
      V.evaluateVacuityGate({ ...ledger, digest: C.sha256Digest("altered") }),
      "inconclusive"
    );
    assert.strictEqual(
      V.evaluateVacuityGate({
        ...seal(ledger),
        expectedDigest: V.computeMutationLedgerDigest({
          required,
          results: [...results, { spec: negate(), outcome: "survived" }],
        }),
      }),
      "inconclusive"
    );
    assert.strictEqual(
      V.evaluateVacuityGate({
        ...seal(ledger),
        results: Arr.map(results, (r) => ({
          ...r,
          spec: { ...r.spec, mutantHash: C.sha256Digest("tampered") },
        })),
      }),
      "inconclusive"
    );
  });
  it.live("18 explicit off and auto fallback", () =>
    Effect.gen(function* () {
      yield* rejected(succ, "sandbox-unavailable", "off");
      const spawner = yield* CPS.ChildProcessSpawner;
      const failPreflight = CPS.make(() =>
        spawner.spawn(ChildProcess.make("/usr/bin/false", []))
      );
      yield* rejected(succ, "sandbox-unavailable", "auto").pipe(
        Effect.provideService(CPS.ChildProcessSpawner, failPreflight)
      );
    }).pipe(Effect.provide(NodeServices.layer))
  );
});

describe("Layer B controls", () => {
  for (const [id, source, mode, count] of [
    ["C1 successor", succ, "strict", 3],
    ["C2 hypothesis", ident, "auto", 2],
    [
      "C4 show restating a tight goal",
      "theorem t (x : Nat) : x < x + 1 := show x < x + 1 by omega\n",
      "strict",
      3,
    ],
    [
      "C5 ascription under a needed hypothesis",
      "theorem t (x : Nat) (h : x > 2) : x ≥ 3 := (h : x ≥ 3)\n",
      "strict",
      4,
    ],
    [
      "C6 typed have under a needed hypothesis",
      "theorem t (x : Nat) (h : x > 0) : x ≥ 1 := by have k : 1 ≤ x := h; exact k\n",
      "strict",
      4,
    ],
    [
      "C7 tight closed equation",
      "theorem t : 2 + 2 = 4 := by decide\n",
      "strict",
      3,
    ],
  ] as const) {
    it.live(id, () =>
      Effect.gen(function* () {
        const report = yield* run(source, mode);
        assert.lengthOf(report.required, count);
        assert.deepEqual(
          Arr.map(report.results, (r) => [r.spec.kind, r.outcome]),
          Arr.map(report.required, (m) => [m.kind, "killed"])
        );
        assert.strictEqual(report.verdict, "sound");
        const reversed = {
          required: Arr.reverse(report.required),
          results: Arr.reverse(report.results),
        };
        assert.strictEqual(
          V.evaluateVacuityGate({
            ...reversed,
            digest: report.digest,
            expectedDigest: report.digest,
          }),
          "sound"
        );
      }).pipe(Effect.provide(NodeServices.layer))
    );
  }
  it("C3 targets only the chosen theorem across nested comments and strings", () => {
    const before =
      'def text := r#"theorem t : False := fake"#\n/- foo /- theorem t : True := -/ -/\nnamespace N\ntheorem other : True := trivial\ntheorem t (x : Nat)\n  ';
    const after = " := by\n  intro h\n  exact h\nend N\n";
    const input = {
      source: before + " : x < 3 → x < 3" + after,
      target: "N.t",
    };
    const mutations = V.generateMutations(input);
    assert.deepEqual(mutations, V.generateMutations(input));
    assert.deepEqual(
      Arr.map(mutations, (m) => [m.spec.kind, m.statement]),
      [
        ["dropHypothesis", "∀ (x : Nat), x < 3"],
        ["swapConstant", "∀ (x : Nat), x < 3 → (x < 4) ∧ (x < 2)"],
        ["flipComparison", "∀ (x : Nat), x < 3 → x ≥ 3"],
        ["negateConclusion", "∀ (x : Nat), x < 3 → ¬ (x < 3)"],
      ]
    );
    for (const { replay, spec, statement } of mutations) {
      assert.isTrue(
        Str.startsWith(before)(replay) && Str.endsWith(after)(replay)
      );
      assert.strictEqual(spec.mutantHash, C.sha256Digest(statement));
      assert.strictEqual(spec.sourceHash, C.sha256Digest(input.source));
    }
    assert.isEmpty(V.generateMutations({ ...input, target: "t" }));
  });
});

describe("Layer B definition-hole gate (lean-leanassay)", () => {
  const assayRejected = (
    opts: Parameters<typeof V.runDefinitionHoleGate>[0],
    code: VerifierDiagnosticCode
  ) =>
    Effect.gen(function* () {
      const result = yield* Effect.result(V.runDefinitionHoleGate(opts));
      if (Result.isSuccess(result))
        return assert.fail(
          "Unexpected assay verdict " + result.success.verdict
        );
      const err = result.failure;
      if (err._tag !== "VerifierError") return assert.fail(String(err));
      assert.strictEqual(err.code, code, err.message);
    }).pipe(Effect.provide(NodeServices.layer));

  it("parses assay summaries fail-closed across vacuous, sound, warning, and malformed outputs", () => {
    const hole = V.parseAssayOutput({
      target: "clampU8",
      output: Arr.join(
        [
          "15 mutants: 4 killed, 4 holes, 0 untested, 7 equivalent, 0 timed out, 0 stillborn",
          "AssayProbe.lean:5:0: warning: clampU8_in_range.2 killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions",
          "AssayProbe.lean:5:0: error: hole: `clampU8 := fun _ => default` satisfies every theorem",
        ],
        "\n"
      ),
    });
    assert.strictEqual(hole.verdict, "vacuous");
    assert.strictEqual(hole.holes, 4);
    assert.strictEqual(hole.killed, 4);
    assert.lengthOf(hole.holeMessages, 1);

    const sound = V.parseAssayOutput({
      target: "resolveList",
      output:
        "72 mutants: 59 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 12 stillborn\n",
    });
    assert.strictEqual(sound.verdict, "sound");
    assert.strictEqual(sound.stillborn, 12);

    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 6 killed, 0 holes, 4 untested, 0 equivalent, 0 timed out, 0 stillborn\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 6 killed, 0 holes, 0 untested, 3 equivalent, 1 timed out, 0 stillborn\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 0 killed, 0 holes, 0 untested, 10 equivalent, 0 timed out, 0 stillborn\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 10 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn\nwarning: t: no input satisfies the hypotheses; the theorem may be vacuous\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 10 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn\n10 mutants: 10 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({
        target: "f",
        output:
          "10 mutants: 5 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn\n",
      }).verdict,
      "inconclusive"
    );
    assert.strictEqual(
      V.parseAssayOutput({ target: "f", output: "no summary here\n" }).verdict,
      "inconclusive"
    );
  });

  it.live("detects under-specified definition holes live in sandbox", () =>
    Effect.gen(function* () {
      const report = yield* V.runDefinitionHoleGate({
        source: Arr.join(
          [
            "def clampU8 (n : Int) : Int :=",
            "  if n < 0 then 0 else if n > 255 then 255 else n",
            "",
            "theorem clampU8_in_range (n : Int) : 0 ≤ clampU8 n ∧ clampU8 n ≤ 255 := by",
            "  unfold clampU8",
            "  split <;> try omega",
            "",
          ],
          "\n"
        ),
        target: "clampU8",
      });
      assert.strictEqual(report.verdict, "vacuous");
      assert.isAbove(report.holes, 0);
      assert.isAbove(report.holeMessages.length, 0);
    }).pipe(Effect.provide(NodeServices.layer))
  );

  it.live("accepts tightly constrained definition with zero holes", () =>
    Effect.gen(function* () {
      const report = yield* V.runDefinitionHoleGate({
        source: Arr.join(
          [
            "inductive Mode | idle | running | done",
            "deriving DecidableEq, Repr",
            "",
            "def step (m : Mode) : Mode :=",
            "  match m with",
            "  | .idle => .running",
            "  | .running => .done",
            "  | .done => .done",
            "",
            "theorem step_idle : step .idle = .running := rfl",
            "theorem step_running : step .running = .done := rfl",
            "theorem step_done : step .done = .done := rfl",
            "",
          ],
          "\n"
        ),
        target: "step",
      });
      assert.strictEqual(report.verdict, "sound");
      assert.strictEqual(report.holes, 0);
      assert.strictEqual(report.untested, 0);
      assert.isAbove(report.killed, 0);
    }).pipe(Effect.provide(NodeServices.layer))
  );

  it.live(
    "refuses disabled sandbox, invalid target, escapes, and missing Assay",
    () =>
      Effect.all(
        [
          assayRejected(
            {
              source: "def f (x : Bool) : Bool := x\n",
              target: "f",
              sandboxMode: "off",
            },
            "sandbox-unavailable"
          ),
          assayRejected(
            {
              source: "def f (x : Bool) : Bool := x\n",
              target: "f; #eval 1",
            },
            "invalid-input"
          ),
          assayRejected(
            {
              source: "def f : Bool := sorry\n",
              target: "f",
            },
            "forbidden-syntax"
          ),
          assayRejected(
            {
              source: "def f (x : Bool) : Bool := x\n",
              target: "f",
              leanDir: "/nonexistent-proofseam-assay-dir",
            },
            "process-failed"
          ),
        ],
        { concurrency: 1 }
      ).pipe(Effect.provide(NodeServices.layer))
  );
});

const evalOutcomes: ReadonlyArray<V.MutationOutcome> = [
  "killed",
  "survived",
  "timeout",
  "error",
];
const evalClasses: ReadonlyArray<V.MutationClass> = [
  "negateConclusion",
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
];
const mkEvalSpec = (kind: V.MutationClass, id: string): V.MutationSpec => ({
  target: "t",
  kind,
  sourceHash: C.sha256Digest("src"),
  mutantHash: C.sha256Digest(id),
});
const planOf = (source: string, target = "t") =>
  Arr.map(V.generateMutations({ source, target }), (m) => [
    m.spec.kind,
    m.statement,
  ]);

describe("Layer B pure evaluator", () => {
  it("enforces outcome precedence exhaustively across all pairs", () => {
    const drop = mkEvalSpec("dropHypothesis", "d");
    const neg = mkEvalSpec("negateConclusion", "n");
    for (const first of evalOutcomes)
      for (const second of evalOutcomes) {
        let expected: V.VacuityVerdict = "inconclusive";
        if (first === "survived" || second === "survived") expected = "vacuous";
        else if (first === "killed" && second === "killed") expected = "sound";
        assert.strictEqual(
          verdict({
            required: [drop, neg],
            results: [
              { spec: drop, outcome: first },
              { spec: neg, outcome: second },
            ],
          }),
          expected
        );
      }
  });

  it("requires at least one non-negation mutant for sound verdict", () => {
    for (const kind of evalClasses) {
      const m = mkEvalSpec(kind, kind);
      assert.strictEqual(
        verdict({ required: [m], results: [{ spec: m, outcome: "killed" }] }),
        kind === "negateConclusion" ? "inconclusive" : "sound"
      );
    }
  });

  it("computes order-invariant digests and rejects malformed ledgers", () => {
    const flip = mkEvalSpec("flipComparison", "f");
    const swap = mkEvalSpec("swapConstant", "s");
    const req = [flip, swap];
    const res = Arr.map(req, (m) => ({ spec: m, outcome: "killed" as const }));
    const forward = V.computeMutationLedgerDigest({
      required: req,
      results: res,
    });
    const reversed = V.computeMutationLedgerDigest({
      required: Arr.reverse(req),
      results: Arr.reverse(res),
    });
    assert.strictEqual(forward, reversed);
    assert.strictEqual(
      V.evaluateVacuityGate({
        required: Arr.reverse(req),
        results: Arr.reverse(res),
        digest: forward,
        expectedDigest: reversed,
      }),
      "sound"
    );
    assert.isFalse(
      S.is(V.MutationLedger)({
        required: req,
        results: [{ spec: flip, outcome: "bad" }],
      })
    );
    assert.isFalse(
      S.is(V.MutationLedger)({
        required: [{ ...flip, target: "" }],
        results: [],
      })
    );
  });
});

describe("Layer B mutation planner", () => {
  it("drops unreferenced binder hypotheses across comparison, prefix, and goal forms", () => {
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (_h : (x > 0)) : x < x + 1 := Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
        [
          "swapConstant",
          "∀ (x : Nat) (_ : (x > 0)), (x < x + 2) ∧ (x < x + 0)",
        ],
        ["flipComparison", "∀ (x : Nat) (_ : (x > 0)), x ≥ x + 1"],
        ["negateConclusion", "∀ (x : Nat) (_ : (x > 0)), ¬ (x < x + 1)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (_h : Nat.lt 0 x) : x < x + 1 := Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
        [
          "swapConstant",
          "∀ (x : Nat) (_ : Nat.lt 0 x), (x < x + 2) ∧ (x < x + 0)",
        ],
        ["flipComparison", "∀ (x : Nat) (_ : Nat.lt 0 x), x ≥ x + 1"],
        ["negateConclusion", "∀ (x : Nat) (_ : Nat.lt 0 x), ¬ (x < x + 1)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t : ∀ x > 0, x < x + 1 := fun x _ => Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ x , x < x + 1"],
        ["swapConstant", "∀ x > 0, (x < x + 2) ∧ (x < x + 0)"],
        ["flipComparison", "∀ x > 0, x ≥ x + 1"],
        ["negateConclusion", "∀ x > 0, ¬ (x < x + 1)"],
      ]
    );
  });

  it("falls back to header comparison when goal lacks one and omits swapConstant without positive literal", () => {
    assert.deepEqual(
      planOf("theorem t (x : Nat) (h : x > 0) : P := by exact h\n"),
      [
        ["dropHypothesis", "∀ (x : Nat), P"],
        ["flipComparison", "∀ (x : Nat) (_ : x ≤ 0), P"],
        ["negateConclusion", "∀ (x : Nat) (_ : x > 0), ¬ (P)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (P : x > 0 → Prop) (h : x > 0) : P h := by trivial\n"
      ),
      [
        ["flipComparison", "∀ (x : Nat) (P : x ≤ 0 → Prop) (h : x > 0), P h"],
        [
          "negateConclusion",
          "∀ (x : Nat) (P : x > 0 → Prop) (h : x > 0), ¬ (P h)",
        ],
      ]
    );
  });

  it("fails closed on ambiguous, missing, malformed, unclosed, or oversized headers", () => {
    assert.isEmpty(
      V.generateMutations({
        source: "theorem t : True := trivial\ntheorem t : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "theorem other : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "/- unclosed comment theorem t : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: 'def s := r#"unclosed\ntheorem t : True := trivial\n',
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "theorem t where x : Nat := 0\n",
        target: "t",
      })
    );
    const many = Arr.join(
      Arr.map(Arr.range(1, 65), (i) => `(h${i} : Prop)`),
      " "
    );
    assert.isEmpty(
      V.generateMutations({
        source: `theorem t ${many} : True := trivial\n`,
        target: "t",
      })
    );
    assert.strictEqual(
      V.generateMutations({
        source: "theorem t (x : Nat) : x = 0 := rfl\n",
        target: "t",
      })[0]?.spec.sourceHash,
      C.sha256Digest("theorem t (x : Nat) : x = 0 := rfl\n")
    );
  });
});
