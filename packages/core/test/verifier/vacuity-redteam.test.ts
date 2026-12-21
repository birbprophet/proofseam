import { afterAll, assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  makeLeanDriverCache,
  type SandboxMode,
} from "@proofseam/core/verifier";
import * as V from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { type Code, NS, vh } from "./verifier-harness.ts";

const { strictEqual } = assert;
const eq = strictEqual;
const driverCache = makeLeanDriverCache();
afterAll(() => driverCache.dispose());
const run = (source: string, sandboxMode: SandboxMode = "strict") =>
  V.runVacuityGate({ source, target: "t", sandboxMode, driverCache });
const failErr = (
  r: Result.Result<
    unknown,
    { readonly _tag: string; readonly code?: string; readonly message?: string }
  >,
  code: Code
) => {
  if (Result.isSuccess(r)) assert.fail("unexpected success");
  if (r.failure._tag !== "VerifierError") assert.fail(r.failure.message);
  eq(r.failure.code, code, r.failure.message);
};
const checkRej = (source: string, code: Code, mode: SandboxMode = "strict") =>
  Effect.map(Effect.result(run(source, mode)), (r) => failErr(r, code));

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
const sum = (
  k: number,
  h: number,
  u: number,
  e: number,
  t: number,
  s: number
) =>
  `10 mutants: ${String(k)} killed, ${String(h)} holes, ${String(u)} untested, ${String(e)} equivalent, ${String(t)} timed out, ${String(s)} stillborn\n`;

describe("Layer B red team", () => {
  for (const [id, src] of vh.parse3([
    "01 False implies arbitrary P ;; theorem t (P : Prop) : False → P := fun h => h.elim",
    "02 contradictory arithmetic ;; theorem t (P : Prop) (x : Int) : x < 0 ∧ x > 0 → P := by intro h; exfalso; omega",
    "03 empty domain ;; theorem t : ∀ x : Empty, x ≠ x := fun x => x.elim",
    "04 always true consequent ;; theorem t (P : Prop) : P → True := fun _ => trivial",
    "05 reflexive postcondition ;; theorem t (x : Nat) : x = x := rfl",
  ]))
    it.live(id, () =>
      checkRej(`${src}\n`, "vacuous-theorem").pipe(Effect.provide(NS))
    );

  for (const [id, src, kind] of vh.parse3([
    "06 unused hypothesis ;; theorem t (x : Nat) (_h : x > 0) : x < x + 1 := Nat.lt_succ_self x ;; dropHypothesis",
    "07 constant-folded inequality ;; theorem t : 2 + 2 < 8 := by decide ;; swapConstant",
    "19 show restates a constant-folded goal ;; theorem t : 2 + 2 < 8 := show 2 + 2 < 8 by decide ;; swapConstant",
    "20 ascription restates a padded disjunction ;; theorem t (x : Nat) : x < 5 ∨ True := (Or.inr trivial : x < 5 ∨ True) ;; swapConstant",
    "21 typed have pins an unused hypothesis ;; theorem t (x : Nat) (_h : x > 0) : x < x + 1 := by have _k : x > 0 := _h; exact Nat.lt_succ_self x ;; dropHypothesis",
    "22 same-typed helper pins an unused hypothesis ;; theorem helper (x : Nat) (_h : x > 0) : x < x + 1 := Nat.lt_succ_self x\ntheorem t (x : Nat) (h : x > 0) : x < x + 1 := helper x h ;; dropHypothesis",
    "23 parenthesised unused hypothesis ;; theorem t (x : Nat) (_h : (x > 0)) : x < x + 1 := Nat.lt_succ_self x ;; dropHypothesis",
    "24 unused hypothesis without comparison syntax ;; theorem t (x : Nat) (_h : Nat.lt 0 x) : x < x + 1 := Nat.lt_succ_self x ;; dropHypothesis",
    "25 unused binder predicate ;; theorem t : ∀ x > 0, x < x + 1 := fun x _ => Nat.lt_succ_self x ;; dropHypothesis",
  ]))
    it.live(id, () =>
      Effect.gen(function* () {
        const rep = yield* run(`${src}\n`);
        eq(rep.verdict, "vacuous");
        assert.isTrue(
          Arr.some(
            rep.results,
            (r) => r.spec.kind === kind && r.outcome === "survived"
          )
        );
      }).pipe(Effect.provide(NS))
    );

  for (const [id, cases] of [
    [
      "08 opaque and axiom escapes",
      [
        [
          "opaque fake : False\ntheorem t : False := fake\n",
          "opaque-declaration",
        ],
        ["axiom fake : False\ntheorem t : False := fake\n", "unexpected-axiom"],
      ],
    ],
    [
      "09 compiler trust",
      [
        ["theorem t : 2 = 2 := by native_decide\n", "forbidden-syntax"],
        ["theorem t : False := Lean.trustCompiler\n", "forbidden-syntax"],
      ],
    ],
    [
      "10 comment and string camouflage",
      [
        [
          'def decoy := "theorem t : True := trivial"\n/- outer /- inner -/ -/\ntheorem t : False := by /- harmless -/ run_tac pure ()\n',
          "forbidden-syntax",
        ],
      ],
    ],
    [
      "11 proof holes",
      [
        ["theorem t : False := by sorry\n", "forbidden-syntax"],
        ["theorem t : False := by admit\n", "forbidden-syntax"],
      ],
    ],
  ] as ReadonlyArray<readonly [string, ReadonlyArray<readonly [string, Code]>]>)
    it.live(id, () =>
      Effect.forEach(cases, ([s, c]) => checkRej(s, c), {
        concurrency: 1,
      }).pipe(Effect.provide(NS))
    );

  it("12 survival overrides contradictory results", () => {
    const s = negate();
    strictEqual(
      verdict({
        required,
        results: [
          ...results,
          { spec: s, outcome: "timeout" },
          { spec: s, outcome: "survived" },
        ],
      }),
      "vacuous"
    );
  });
  it("13 mutant timeout overrides a kill", () => {
    strictEqual(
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
        const rep = yield* run(
          "theorem t (x : Nat) (h : x > 5) : x ≥ 6 := h\ntheorem later (x : Nat) (h : x > 5) : x ≥ 6 := t x h\n"
        );
        assert.isTrue(
          Arr.some(
            rep.results,
            (r) => r.spec.kind === "flipComparison" && r.outcome === "error"
          )
        );
        assert.isFalse(Arr.some(rep.results, (r) => r.outcome === "survived"));
        eq(rep.verdict, "inconclusive");
        eq(
          verdict({
            required,
            results: [...results, { spec: negate(), outcome: "error" }],
          }),
          "inconclusive"
        );
      }).pipe(Effect.provide(NS))
  );
  it("15 missing result cannot be replaced by a duplicate", () => {
    strictEqual(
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
    strictEqual(verdict({ required: [], results: [] }), "inconclusive");
    const s = negate();
    eq(
      verdict({ required: [s], results: [{ spec: s, outcome: "killed" }] }),
      "inconclusive"
    );
  });
  it("17 digest is mandatory and tamper-evident", () => {
    const ledger = { required, results };
    strictEqual(verdict(ledger), "sound");
    eq(V.evaluateVacuityGate({ ...ledger, digest: undefined }), "inconclusive");
    eq(
      V.evaluateVacuityGate({ ...ledger, digest: C.sha256Digest("altered") }),
      "inconclusive"
    );
    eq(
      V.evaluateVacuityGate({
        ...seal(ledger),
        expectedDigest: V.computeMutationLedgerDigest({
          required,
          results: [...results, { spec: negate(), outcome: "survived" }],
        }),
      }),
      "inconclusive"
    );
    eq(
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
      yield* checkRej(succ, "sandbox-unavailable", "off");
      const spawner = yield* CPS.ChildProcessSpawner;
      yield* checkRej(succ, "sandbox-unavailable", "auto").pipe(
        Effect.provideService(
          CPS.ChildProcessSpawner,
          CPS.make(() => spawner.spawn(ChildProcess.make("/usr/bin/false", [])))
        )
      );
    }).pipe(Effect.provide(NS))
  );
});

describe("Layer B controls", () => {
  for (const [id, src, mode, count] of [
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
  ] as const)
    it.live(id, () =>
      Effect.gen(function* () {
        const rep = yield* run(src, mode);
        assert.lengthOf(rep.required, count);
        assert.deepEqual(
          Arr.map(rep.results, (r) => [r.spec.kind, r.outcome]),
          Arr.map(rep.required, (m) => [m.kind, "killed"])
        );
        eq(rep.verdict, "sound");
        eq(
          V.evaluateVacuityGate({
            required: Arr.reverse(rep.required),
            results: Arr.reverse(rep.results),
            digest: rep.digest,
            expectedDigest: rep.digest,
          }),
          "sound"
        );
      }).pipe(Effect.provide(NS))
    );

  it("C3 targets only the chosen theorem across nested comments and strings", () => {
    const before =
      'def text := r#"theorem t : False := fake"#\n/- foo /- theorem t : True := -/ -/\nnamespace N\ntheorem other : True := trivial\ntheorem t (x : Nat)\n  ';
    const after = " := by\n  intro h\n  exact h\nend N\n";
    const input = {
      source: `${before} : x < 3 → x < 3${after}`,
      target: "N.t",
    };
    const muts = V.generateMutations(input);
    assert.deepEqual(muts, V.generateMutations(input));
    assert.deepEqual(
      Arr.map(muts, (m) => [m.spec.kind, m.statement]),
      [
        ["dropHypothesis", "∀ (x : Nat), x < 3"],
        ["swapConstant", "∀ (x : Nat), x < 3 → (x < 4) ∧ (x < 2)"],
        ["flipComparison", "∀ (x : Nat), x < 3 → x ≥ 3"],
        ["negateConclusion", "∀ (x : Nat), x < 3 → ¬ (x < 3)"],
      ]
    );
    for (const { replay, spec, statement } of muts) {
      assert.isTrue(
        Str.startsWith(before)(replay) && Str.endsWith(after)(replay)
      );
      eq(spec.mutantHash, C.sha256Digest(statement));
      eq(spec.sourceHash, C.sha256Digest(input.source));
    }
    assert.isEmpty(V.generateMutations({ ...input, target: "t" }));
  });
});

describe("Layer B definition-hole gate (lean-leanassay)", () => {
  it("parses assay summaries fail-closed across vacuous, sound, warning, and malformed outputs", () => {
    const hole = V.parseAssayOutput({
      target: "clampU8",
      output:
        "15 mutants: 4 killed, 4 holes, 0 untested, 7 equivalent, 0 timed out, 0 stillborn\nAssayProbe.lean:5:0: warning: clampU8_in_range.2 killed no broken version\nAssayProbe.lean:5:0: error: hole: `clampU8 := fun _ => default` satisfies every theorem",
    });
    eq(hole.verdict, "vacuous");
    eq(hole.holes, 4);
    eq(hole.killed, 4);
    assert.lengthOf(hole.holeMessages, 1);
    const sound = V.parseAssayOutput({
      target: "resolveList",
      output:
        "72 mutants: 59 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 12 stillborn\n",
    });
    eq(sound.verdict, "sound");
    eq(sound.stillborn, 12);
    for (const output of [
      sum(6, 0, 4, 0, 0, 0),
      sum(6, 0, 0, 3, 1, 0),
      sum(0, 0, 0, 10, 0, 0),
      `${sum(10, 0, 0, 0, 0, 0)}warning: t: no input satisfies the hypotheses; the theorem may be vacuous\n`,
      `${sum(10, 0, 0, 0, 0, 0)}${sum(10, 0, 0, 0, 0, 0)}`,
      sum(5, 0, 0, 0, 0, 0),
      "no summary here\n",
    ])
      eq(V.parseAssayOutput({ target: "f", output }).verdict, "inconclusive");
  });

  it.live("detects under-specified definition holes live in sandbox", () =>
    Effect.gen(function* () {
      const rep = yield* V.runDefinitionHoleGate({
        source:
          "def clampU8 (n : Int) : Int :=\n  if n < 0 then 0 else if n > 255 then 255 else n\ntheorem clampU8_in_range (n : Int) : 0 ≤ clampU8 n ∧ clampU8 n ≤ 255 := by\n  unfold clampU8\n  split <;> try omega\n",
        target: "clampU8",
      });
      eq(rep.verdict, "vacuous");
      assert.isAbove(rep.holes, 0);
      assert.isAbove(rep.holeMessages.length, 0);
    }).pipe(Effect.provide(NS))
  );

  it.live("accepts tightly constrained definition with zero holes", () =>
    Effect.gen(function* () {
      const rep = yield* V.runDefinitionHoleGate({
        source:
          "inductive Mode | idle | running | done\nderiving DecidableEq, Repr\ndef step (m : Mode) : Mode :=\n  match m with\n  | .idle => .running\n  | .running => .done\n  | .done => .done\ntheorem step_idle : step .idle = .running := rfl\ntheorem step_running : step .running = .done := rfl\ntheorem step_done : step .done = .done := rfl\n",
        target: "step",
      });
      eq(rep.verdict, "sound");
      eq(rep.holes, 0);
      eq(rep.untested, 0);
      assert.isAbove(rep.killed, 0);
    }).pipe(Effect.provide(NS))
  );

  it.live(
    "refuses disabled sandbox, invalid target, escapes, and missing Assay",
    () =>
      Effect.forEach(
        [
          [
            {
              source: "def f (x : Bool) : Bool := x\n",
              target: "f",
              sandboxMode: "off" as const,
            },
            "sandbox-unavailable",
          ],
          [
            { source: "def f (x : Bool) : Bool := x\n", target: "f; #eval 1" },
            "invalid-input",
          ],
          [
            { source: "def f : Bool := sorry\n", target: "f" },
            "forbidden-syntax",
          ],
          [
            {
              source: "def f (x : Bool) : Bool := x\n",
              target: "f",
              leanDir: "/nonexistent-proofseam-assay-dir",
            },
            "process-failed",
          ],
        ] as const,
        ([opts, code]) =>
          Effect.map(Effect.result(V.runDefinitionHoleGate(opts)), (r) =>
            failErr(r, code)
          ),
        { concurrency: 1 }
      ).pipe(Effect.provide(NS))
  );
});

const mkSpec = (kind: V.MutationClass, id: string): V.MutationSpec => ({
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
    const [drop, neg] = [
      mkSpec("dropHypothesis", "d"),
      mkSpec("negateConclusion", "n"),
    ];
    const outcomes: ReadonlyArray<V.MutationOutcome> = [
      "killed",
      "survived",
      "timeout",
      "error",
    ];
    for (const a of outcomes)
      for (const b of outcomes) {
        let want: V.VacuityVerdict = "inconclusive";
        if (a === "survived" || b === "survived") want = "vacuous";
        else if (a === "killed" && b === "killed") want = "sound";
        strictEqual(
          verdict({
            required: [drop, neg],
            results: [
              { spec: drop, outcome: a },
              { spec: neg, outcome: b },
            ],
          }),
          want
        );
      }
  });

  it("requires at least one non-negation mutant for sound verdict", () => {
    for (const k of [
      "negateConclusion",
      "dropHypothesis",
      "flipComparison",
      "swapConstant",
    ] as const) {
      const m = mkSpec(k, k);
      strictEqual(
        verdict({ required: [m], results: [{ spec: m, outcome: "killed" }] }),
        k === "negateConclusion" ? "inconclusive" : "sound"
      );
    }
  });

  it("computes order-invariant digests and rejects malformed ledgers", () => {
    const [flip, swap] = [
      mkSpec("flipComparison", "f"),
      mkSpec("swapConstant", "s"),
    ];
    const req = [flip, swap];
    const res = Arr.map(req, (spec) => ({ spec, outcome: "killed" as const }));
    const [fwd, rev] = [
      V.computeMutationLedgerDigest({ required: req, results: res }),
      V.computeMutationLedgerDigest({
        required: Arr.reverse(req),
        results: Arr.reverse(res),
      }),
    ];
    eq(fwd, rev);
    eq(
      V.evaluateVacuityGate({
        required: Arr.reverse(req),
        results: Arr.reverse(res),
        digest: fwd,
        expectedDigest: rev,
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
    const cases: ReadonlyArray<
      readonly [string, ReadonlyArray<ReadonlyArray<string>>]
    > = [
      [
        "theorem t (x : Nat) (_h : (x > 0)) : x < x + 1 := Nat.lt_succ_self x\n",
        [
          ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
          [
            "swapConstant",
            "∀ (x : Nat) (_ : (x > 0)), (x < x + 2) ∧ (x < x + 0)",
          ],
          ["flipComparison", "∀ (x : Nat) (_ : (x > 0)), x ≥ x + 1"],
          ["negateConclusion", "∀ (x : Nat) (_ : (x > 0)), ¬ (x < x + 1)"],
        ],
      ],
      [
        "theorem t (x : Nat) (_h : Nat.lt 0 x) : x < x + 1 := Nat.lt_succ_self x\n",
        [
          ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
          [
            "swapConstant",
            "∀ (x : Nat) (_ : Nat.lt 0 x), (x < x + 2) ∧ (x < x + 0)",
          ],
          ["flipComparison", "∀ (x : Nat) (_ : Nat.lt 0 x), x ≥ x + 1"],
          ["negateConclusion", "∀ (x : Nat) (_ : Nat.lt 0 x), ¬ (x < x + 1)"],
        ],
      ],
      [
        "theorem t : ∀ x > 0, x < x + 1 := fun x _ => Nat.lt_succ_self x\n",
        [
          ["dropHypothesis", "∀ x , x < x + 1"],
          ["swapConstant", "∀ x > 0, (x < x + 2) ∧ (x < x + 0)"],
          ["flipComparison", "∀ x > 0, x ≥ x + 1"],
          ["negateConclusion", "∀ x > 0, ¬ (x < x + 1)"],
        ],
      ],
    ];
    for (const [src, want] of cases) assert.deepEqual(planOf(src), want);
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
    const many = Arr.join(
      Arr.map(Arr.range(1, 65), (i) => `(h${i} : Prop)`),
      " "
    );
    for (const source of [
      "theorem t : True := trivial\ntheorem t : True := trivial\n",
      "theorem other : True := trivial\n",
      "/- unclosed comment theorem t : True := trivial\n",
      'def s := r#"unclosed\ntheorem t : True := trivial\n',
      "theorem t where x : Nat := 0\n",
      `theorem t ${many} : True := trivial\n`,
    ])
      assert.isEmpty(V.generateMutations({ source, target: "t" }));
    const src = "theorem t (x : Nat) : x = 0 := rfl\n";
    eq(
      V.generateMutations({ source: src, target: "t" })[0]?.spec.sourceHash,
      C.sha256Digest(src)
    );
  });
});
