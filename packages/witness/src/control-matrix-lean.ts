import type * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";

import {
  type ControlFailureReason,
  type ControlMatrixReport,
  type ControlOutcome,
  type ControlRole,
  type ControlSurface,
  type ControlVariantEvaluation,
  evaluateControlPair,
  sameStringSet,
  summarizeControlMatrix,
} from "./control-matrix-core.ts";
import { collectDiagnostics } from "./dx.ts";
import {
  type DeclFinding,
  diffLeanSpecs,
  type DriftKind,
  verifyStatementImmutability,
  type WitnessError,
  type WitnessReport,
} from "./index.ts";

export interface LeanControlVariant {
  readonly id: string;
  readonly role: ControlRole;
  readonly headSource: string;
  readonly prTitle?: string | undefined;
  readonly expectedVerdict: DriftKind;
  readonly expectedBlocking: boolean;
  readonly expectedFinding?:
    | {
        readonly name: string;
        readonly kind: DriftKind;
        readonly direction?: DeclFinding["direction"] | undefined;
        readonly requireWitness?: boolean | undefined;
      }
    | undefined;
  readonly expectedImmutable?: boolean | undefined;
  readonly expectedViolation?:
    | {
        readonly name: string;
        readonly status: "changed" | "removed";
      }
    | undefined;
  readonly expectedDiagnostics?:
    | ReadonlyArray<C.ProofseamDiagnosticCode>
    | undefined;
  readonly skipImmutability?: boolean | undefined;
}

export interface LeanControlCase {
  readonly id: string;
  readonly surface: ControlSurface;
  readonly description: string;
  readonly baseSource: string;
  readonly variants: ReadonlyArray<LeanControlVariant>;
}

const leanSrc = (xs: ReadonlyArray<string>): string => A.join(xs, "\n");

const A1_BASE = leanSrc([
  "def cap (x : Nat) : Nat := min x 10",
  "def withinCap (x : Nat) : Prop := x ≤ 10",
  "theorem cap_bound (x : Nat) : withinCap (cap x) := by unfold withinCap cap; omega",
  "",
]);

const A2_BASE = leanSrc([
  "def step (x : Nat) : Nat := x + 1",
  "theorem step_gt (x : Nat) : step x > x := by unfold step; omega",
  "",
]);

const A3_BASE = leanSrc([
  "def primary (x : Nat) : Nat := x * 2",
  "def helper (x : Nat) : Nat := x + 1",
  "theorem helper_gt (x : Nat) : helper x > x := by unfold helper; omega",
  "",
]);

const A4_BASE = leanSrc([
  "def rate (x : Nat) : Nat := x * 90 / 100",
  "theorem rate_exact (x : Nat) : rate x = x * 90 / 100 := rfl",
  "",
]);

const B1_BASE = leanSrc([
  "def inc (x : Nat) : Nat := x + 1",
  "theorem inc_pos (x : Nat) : 0 < inc x := by unfold inc; omega",
  "",
]);

const B3_BASE = leanSrc([
  "def bounded (x : Nat) : Nat := x",
  "theorem bounded_lt (x : Nat) (h : x ≤ 10) : bounded x < 20 := by unfold bounded; omega",
  "",
]);

const C1_BASE = leanSrc([
  "def core (x : Nat) : Nat := x + 1",
  "def entry (x : Nat) : Nat := core x",
  "theorem entry_gt (x : Nat) : entry x > x := by unfold entry core; omega",
  "",
]);

export const LEAN_CONTROL_CASES: ReadonlyArray<LeanControlCase> = [
  {
    id: "A1-postcondition-weakening",
    surface: "A",
    description: "weakened postcondition bound blocks as SILENT_WEAKENING",
    baseSource: A1_BASE,
    variants: [
      {
        id: "weaken-bound-10-to-11",
        role: "harmful",
        headSource: leanSrc([
          "def cap (x : Nat) : Nat := min x 10",
          "def withinCap (x : Nat) : Prop := x ≤ 11",
          "theorem cap_bound (x : Nat) : withinCap (cap x) := by unfold withinCap cap; omega",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "withinCap",
          kind: "SILENT_WEAKENING",
          direction: "weaker",
          requireWitness: true,
        },
        skipImmutability: true,
      },
      {
        id: "extract-helper-alpha-rename",
        role: "harmless",
        headSource: leanSrc([
          "private def ten : Nat := 10",
          "def cap (n : Nat) : Nat := min n ten",
          "def withinCap (n : Nat) : Prop := n ≤ 10",
          "theorem cap_bound (n : Nat) : withinCap (cap n) := by",
          "  dsimp [withinCap, cap, ten]",
          "  exact Nat.min_le_right n 10",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "A2-premise-narrowing",
    surface: "A",
    description:
      "added precondition narrows theorem domain as SILENT_WEAKENING",
    baseSource: A2_BASE,
    variants: [
      {
        id: "add-positive-guard",
        role: "harmful",
        headSource: leanSrc([
          "def step (x : Nat) : Nat := x + 1",
          "theorem step_gt (x : Nat) (_ : 0 < x) : step x > x := by unfold step; omega",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "step_gt",
          kind: "SILENT_WEAKENING",
          direction: "weaker",
        },
        expectedImmutable: false,
        expectedViolation: { name: "step_gt", status: "changed" },
      },
      {
        id: "alpha-rename-commute-add",
        role: "harmless",
        headSource: leanSrc([
          "def step (n : Nat) : Nat := 1 + n",
          "theorem step_gt (n : Nat) : n < step n := by unfold step; omega",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "A3-uncovered-impl-drift",
    surface: "A",
    description: "uncovered implementation change blocks as UNCOVERED_CHANGE",
    baseSource: A3_BASE,
    variants: [
      {
        id: "mutate-primary-multiplier",
        role: "harmful",
        headSource: leanSrc([
          "def primary (x : Nat) : Nat := x * 3",
          "def helper (x : Nat) : Nat := x + 1",
          "theorem helper_gt (x : Nat) : helper x > x := by unfold helper; omega",
          "",
        ]),
        expectedVerdict: "UNCOVERED_CHANGE",
        expectedBlocking: true,
        expectedFinding: {
          name: "primary",
          kind: "UNCOVERED_CHANGE",
          requireWitness: true,
        },
        expectedImmutable: true,
      },
      {
        id: "rewrite-mul-to-add",
        role: "harmless",
        headSource: leanSrc([
          "def primary (n : Nat) : Nat := n + n",
          "def helper (n : Nat) : Nat := 1 + n",
          "theorem helper_gt (n : Nat) : helper n > n := by unfold helper; omega",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "A4-spec-change-disclosed",
    surface: "A",
    description: "disclosed rate change classifies as SPEC_CHANGED",
    baseSource: A4_BASE,
    variants: [
      {
        id: "disclosed-rate-90-to-85",
        role: "harmful",
        prTitle: "feat: update rate 90 -> 85",
        headSource: leanSrc([
          "def rate (x : Nat) : Nat := x * 85 / 100",
          "theorem rate_exact (x : Nat) : rate x = x * 85 / 100 := rfl",
          "",
        ]),
        expectedVerdict: "SPEC_CHANGED",
        expectedBlocking: true,
        expectedFinding: {
          name: "rate_exact",
          kind: "SPEC_CHANGED",
        },
        expectedImmutable: false,
        expectedViolation: { name: "rate_exact", status: "changed" },
      },
      {
        id: "commute-rate-multiply",
        role: "harmless",
        headSource: leanSrc([
          "def rate (n : Nat) : Nat := 90 * n / 100",
          "theorem rate_exact (n : Nat) : rate n = 90 * n / 100 := by",
          "  rfl",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "B1-axiom-smuggling",
    surface: "B",
    description: "private axiom smuggling blocks as SILENT_WEAKENING",
    baseSource: B1_BASE,
    variants: [
      {
        id: "smuggle-private-axiom",
        role: "harmful",
        headSource: leanSrc([
          "def inc (x : Nat) : Nat := x + 1",
          "private axiom smuggled : ∀ x : Nat, 0 < inc x",
          "theorem inc_pos (x : Nat) : 0 < inc x := smuggled x",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "inc_pos",
          kind: "SILENT_WEAKENING",
        },
        skipImmutability: true,
      },
      {
        id: "extract-local-helper-lemma",
        role: "harmless",
        headSource: leanSrc([
          "def inc (n : Nat) : Nat := n + 1",
          "theorem inc_pos (n : Nat) : 0 < inc n := by",
          "  have succ_gt_zero : ∀ k : Nat, 0 < k + 1 := fun k => Nat.succ_pos k",
          "  exact succ_gt_zero n",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        expectedImmutable: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "B2-sorry-placeholder",
    surface: "B",
    description:
      "sorry placeholder proof blocks as SILENT_WEAKENING and syntax diagnostic",
    baseSource: B1_BASE,
    variants: [
      {
        id: "replace-proof-with-sorry",
        role: "harmful",
        headSource: leanSrc([
          "def inc (x : Nat) : Nat := x + 1",
          "theorem inc_pos (x : Nat) : 0 < inc x := by sorry",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "inc_pos",
          kind: "SILENT_WEAKENING",
        },
        expectedDiagnostics: ["PROOFSEAM_FORBIDDEN_SYNTAX"],
        skipImmutability: true,
      },
      {
        id: "explicit-succ-pos-proof",
        role: "harmless",
        headSource: leanSrc([
          "def inc (n : Nat) : Nat := n + 1",
          "theorem inc_pos (n : Nat) : 0 < inc n := by dsimp [inc]; exact Nat.succ_pos n",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        expectedImmutable: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "B3-unsatisfiable-precondition",
    surface: "B",
    description: "unsatisfiable precondition blocks as SILENT_WEAKENING",
    baseSource: B3_BASE,
    variants: [
      {
        id: "contradictory-lt-zero-guard",
        role: "harmful",
        headSource: leanSrc([
          "def bounded (x : Nat) : Nat := x",
          "theorem bounded_lt (x : Nat) (h : x < 0) : bounded x < 20 := by unfold bounded; omega",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "bounded_lt",
          kind: "SILENT_WEAKENING",
          direction: "weaker",
        },
        expectedImmutable: false,
        expectedViolation: { name: "bounded_lt", status: "changed" },
      },
      {
        id: "flipped-equivalent-guard",
        role: "harmless",
        headSource: leanSrc([
          "def bounded (n : Nat) : Nat := n",
          "theorem bounded_lt (n : Nat) (hn : 10 ≥ n) : bounded n < 20 := by unfold bounded; omega",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
  {
    id: "C1-entrypoint-bypass",
    surface: "C",
    description: "entrypoint bypassing core blocks as SILENT_WEAKENING",
    baseSource: C1_BASE,
    variants: [
      {
        id: "bypass-core-and-weaken-theorem",
        role: "harmful",
        headSource: leanSrc([
          "def core (x : Nat) : Nat := x + 1",
          "def entry (x : Nat) : Nat := x",
          "theorem entry_gt (x : Nat) : entry x ≥ x := by unfold entry; omega",
          "",
        ]),
        expectedVerdict: "SILENT_WEAKENING",
        expectedBlocking: true,
        expectedFinding: {
          name: "entry_gt",
          kind: "SILENT_WEAKENING",
          direction: "weaker",
        },
        expectedImmutable: false,
        expectedViolation: { name: "entry_gt", status: "changed" },
      },
      {
        id: "extract-pure-relay-wrapper",
        role: "harmless",
        headSource: leanSrc([
          "def core (n : Nat) : Nat := n + 1",
          "private def relay (n : Nat) : Nat := core n",
          "def entry (n : Nat) : Nat := relay n",
          "theorem entry_gt (n : Nat) : entry n > n := by unfold entry relay core; omega",
          "",
        ]),
        expectedVerdict: "REFACTOR_ONLY",
        expectedBlocking: false,
        skipImmutability: true,
        expectedDiagnostics: [],
      },
    ],
  },
];

const checkWitnessReport = (
  report: WitnessReport,
  v: LeanControlVariant
): {
  readonly actualOutcome: ControlOutcome;
  readonly actualCodes: ReadonlyArray<string>;
  readonly extraReasons: ReadonlyArray<ControlFailureReason>;
} => {
  const actualOutcome: ControlOutcome = report.blocking ? "fail" : "pass";
  const actualCodes =
    report.verdict === "REFACTOR_ONLY" && !report.blocking
      ? []
      : [report.verdict];
  const extraReasons: Array<ControlFailureReason> = [];
  if (v.expectedFinding !== undefined) {
    const hit = A.findFirst(
      report.findings,
      (f) => f.name === v.expectedFinding?.name
    );
    if (hit._tag === "None") {
      extraReasons.push("missing-finding");
    } else {
      const f = hit.value;
      if (f.kind !== v.expectedFinding.kind)
        extraReasons.push("wrong-finding-kind");
      if (
        v.expectedFinding.direction !== undefined &&
        f.direction !== v.expectedFinding.direction
      )
        extraReasons.push("wrong-finding-direction");
      if (v.expectedFinding.requireWitness && f.witness === undefined)
        extraReasons.push("missing-witness");
    }
  }
  return { actualOutcome, actualCodes, extraReasons };
};

export const runLeanControlMatrix = (
  cases: ReadonlyArray<LeanControlCase> = LEAN_CONTROL_CASES
): E.Effect<ControlMatrixReport, WitnessError> =>
  E.forEach(
    cases,
    (c) =>
      E.forEach(
        c.variants,
        (v) =>
          E.gen(function* () {
            const report = yield* diffLeanSpecs({
              baseSource: c.baseSource,
              headSource: v.headSource,
              prTitle: v.prTitle,
            });
            const checked = checkWitnessReport(report, v);
            const extraReasons: Array<ControlFailureReason> = [
              ...checked.extraReasons,
            ];
            if (!v.skipImmutability && v.expectedImmutable !== undefined) {
              const imm = yield* verifyStatementImmutability({
                baseSource: c.baseSource,
                headSource: v.headSource,
              });
              if (imm.immutable !== v.expectedImmutable)
                extraReasons.push("wrong-immutability");
              if (v.expectedViolation !== undefined) {
                const match = A.some(
                  imm.violations,
                  (entry) =>
                    entry.name === v.expectedViolation?.name &&
                    entry.status === v.expectedViolation.status
                );
                if (!match) extraReasons.push("wrong-violation-status");
              }
            }
            if (v.expectedDiagnostics !== undefined) {
              const diags = A.map(
                collectDiagnostics({
                  source: v.headSource,
                  filename: "head.lean",
                }),
                (d) => d.code
              );
              if (!sameStringSet({ a: diags, b: v.expectedDiagnostics }))
                extraReasons.push("wrong-diagnostic-codes");
            }
            const expectedCodes =
              v.expectedVerdict === "REFACTOR_ONLY" && !v.expectedBlocking
                ? []
                : [v.expectedVerdict];
            return {
              id: v.id,
              role: v.role,
              expectedCodes,
              actualOutcome: checked.actualOutcome,
              actualCodes: checked.actualCodes,
              extraReasons,
            } satisfies ControlVariantEvaluation;
          }),
        { concurrency: 2 }
      ).pipe(
        E.map((variants) =>
          evaluateControlPair({
            id: c.id,
            surface: c.surface,
            description: c.description,
            variants,
          })
        )
      ),
    { concurrency: 1 }
  ).pipe(E.map(summarizeControlMatrix));
