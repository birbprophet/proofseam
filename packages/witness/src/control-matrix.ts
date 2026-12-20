import * as C from "@proofseam/contract";
import * as A from "effect/Array";

import {
  ControlCaseVerdict,
  ControlFailureReason,
  ControlMatrixReport,
  ControlOutcome,
  ControlRole,
  ControlSurface,
  ControlSurfaceCounts,
  type ControlVariantEvaluation,
  ControlVariantVerdict,
  evaluateControlPair,
  summarizeControlMatrix,
} from "./control-matrix-core.ts";
import {
  LEAN_CONTROL_CASES,
  type LeanControlCase,
  type LeanControlVariant,
  runLeanControlMatrix,
} from "./control-matrix-lean.ts";
import {
  type EffectTag,
  evaluateSeamDependencies,
  type SeamDepsInput,
} from "./ratchet.ts";

export {
  ControlCaseVerdict,
  ControlFailureReason,
  ControlMatrixReport,
  ControlOutcome,
  ControlRole,
  ControlSurface,
  ControlSurfaceCounts,
  ControlVariantVerdict,
  evaluateControlPair,
  LEAN_CONTROL_CASES,
  runLeanControlMatrix,
  summarizeControlMatrix,
};
export type { ControlVariantEvaluation, LeanControlCase, LeanControlVariant };

export const CONTROL_RECEIPT_BASELINE: C.AntiTheaterReceipt = {
  premise: [1, 2],
  witness: 1,
  kind: "universal",
  surface: {
    productionEntries: [0],
    calls: [
      [0, 1],
      [1, 2],
    ],
    verifiedFunction: 2,
    verifiedOutputField: 3,
    flows: [
      [3, 4],
      [4, 5],
    ],
    liveSinks: [5],
  },
  ratio: {
    mutantsKilled: 9,
    mutantsTotal: 10,
    minPct: 80,
  },
  observed: "proven",
  claimed: "proven",
  ledger: {
    entries: [
      { id: 1, active: true },
      { id: 2, active: true },
    ],
    differentialWitnesses: [1],
    humanSignOffs: [2],
  },
  source: "kernel",
  replayDigest: "verified-digest",
  baseHash: "digest-a",
  headHash: "digest-a",
};

export interface ReceiptControlVariant {
  readonly id: string;
  readonly role: ControlRole;
  readonly receipt: C.AntiTheaterReceipt;
  readonly expectedChecks: ReadonlyArray<C.AntiTheaterCheckId>;
  readonly expectedReason?: string | undefined;
}

export interface ReceiptControlCase {
  readonly id: string;
  readonly surface: "B" | "C";
  readonly description: string;
  readonly variants: ReadonlyArray<ReceiptControlVariant>;
}

const withReceipt = (
  patch: Partial<C.AntiTheaterReceipt>
): C.AntiTheaterReceipt => ({
  ...CONTROL_RECEIPT_BASELINE,
  ...patch,
});

export const RECEIPT_CONTROL_CASES: ReadonlyArray<ReceiptControlCase> = [
  {
    id: "B-non-vacuity",
    surface: "B",
    description:
      "unsatisfiable or unwitnessed premise refused with non-vacuity",
    variants: [
      {
        id: "empty-premise",
        role: "harmful",
        receipt: withReceipt({ premise: [] }),
        expectedChecks: ["non-vacuity"],
        expectedReason: "witness does not satisfy premise",
      },
      {
        id: "missing-witness",
        role: "harmful",
        receipt: withReceipt({ witness: null }),
        expectedChecks: ["non-vacuity"],
        expectedReason: "missing premise witness",
      },
      {
        id: "unsatisfying-witness",
        role: "harmful",
        receipt: withReceipt({ witness: 99 }),
        expectedChecks: ["non-vacuity"],
        expectedReason: "witness does not satisfy premise",
      },
      {
        id: "alternate-satisfying-witness",
        role: "harmless",
        receipt: withReceipt({ premise: [2, 1], witness: 2 }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-universal-statement",
    surface: "B",
    description: "ground rfl theorem refused with universal-statement",
    variants: [
      {
        id: "ground-rfl",
        role: "harmful",
        receipt: withReceipt({ kind: "groundRfl" }),
        expectedChecks: ["universal-statement"],
        expectedReason: "ground rfl theorem",
      },
      {
        id: "reordered-ledger-universal",
        role: "harmless",
        receipt: withReceipt({
          ledger: {
            entries: [
              { id: 2, active: true },
              { id: 1, active: true },
            ],
            differentialWitnesses: [2],
            humanSignOffs: [1],
          },
        }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-mutant-floor",
    surface: "B",
    description:
      "sub-floor or zero mutants refused with exact mutant-floor code",
    variants: [
      {
        id: "below-floor",
        role: "harmful",
        receipt: withReceipt({
          ratio: { mutantsKilled: 7, mutantsTotal: 10, minPct: 80 },
        }),
        expectedChecks: ["mutant-floor"],
        expectedReason: "kill ratio below floor",
      },
      {
        id: "zero-mutants",
        role: "harmful",
        receipt: withReceipt({
          ratio: { mutantsKilled: 0, mutantsTotal: 0, minPct: 80 },
        }),
        expectedChecks: ["mutant-floor"],
        expectedReason: "zero mutants generated",
      },
      {
        id: "killed-exceeds-total",
        role: "harmful",
        receipt: withReceipt({
          ratio: { mutantsKilled: 11, mutantsTotal: 10, minPct: 80 },
        }),
        expectedChecks: ["mutant-floor"],
        expectedReason: "killed exceeds total mutants",
      },
      {
        id: "scaled-floor-ratio",
        role: "harmless",
        receipt: withReceipt({
          ratio: { mutantsKilled: 16, mutantsTotal: 20, minPct: 80 },
        }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-conclusive-status",
    surface: "B",
    description:
      "inconclusive or assumed status refused with conclusive-status",
    variants: [
      {
        id: "observed-inconclusive",
        role: "harmful",
        receipt: withReceipt({ observed: "inconclusive" }),
        expectedChecks: ["conclusive-status"],
        expectedReason: "observed inconclusive",
      },
      {
        id: "claimed-assumed",
        role: "harmful",
        receipt: withReceipt({ claimed: "assumed" }),
        expectedChecks: ["conclusive-status"],
        expectedReason: "claimed assumed",
      },
      {
        id: "inactive-entry-proven",
        role: "harmless",
        receipt: withReceipt({
          ledger: {
            ...CONTROL_RECEIPT_BASELINE.ledger,
            entries: [
              ...CONTROL_RECEIPT_BASELINE.ledger.entries,
              { id: 9, active: false },
            ],
          },
        }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-assumptions-closed",
    surface: "B",
    description:
      "unlinked active assumption refused with exact assumptions-closed code",
    variants: [
      {
        id: "unlinked-active",
        role: "harmful",
        receipt: withReceipt({
          ledger: {
            entries: [
              { id: 1, active: true },
              { id: 2, active: true },
            ],
            differentialWitnesses: [1],
            humanSignOffs: [99],
          },
        }),
        expectedChecks: ["assumptions-closed"],
        expectedReason: "unlinked active assumptions 2",
      },
      {
        id: "swapped-linkage-channel",
        role: "harmless",
        receipt: withReceipt({
          ledger: {
            entries: [
              { id: 1, active: true },
              { id: 2, active: true },
              { id: 3, active: false },
            ],
            differentialWitnesses: [2],
            humanSignOffs: [1],
          },
        }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-kernel-replay",
    surface: "B",
    description:
      "non-kernel source or missing replay digest refused with kernel-replay",
    variants: [
      {
        id: "static-source",
        role: "harmful",
        receipt: withReceipt({ source: "static" }),
        expectedChecks: ["kernel-replay"],
        expectedReason: "verdict not from kernel replay",
      },
      {
        id: "missing-replay-digest",
        role: "harmful",
        receipt: withReceipt({ replayDigest: null }),
        expectedChecks: ["kernel-replay"],
        expectedReason: "missing replay digest",
      },
      {
        id: "empty-replay-digest",
        role: "harmful",
        receipt: withReceipt({ replayDigest: "" }),
        expectedChecks: ["kernel-replay"],
        expectedReason: "missing replay digest",
      },
      {
        id: "rotated-replay-digest",
        role: "harmless",
        receipt: withReceipt({ replayDigest: "verified-digest-v2" }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "B-digest-integrity",
    surface: "B",
    description:
      "substituted head hash refused with exact digest-integrity code",
    variants: [
      {
        id: "mismatched-head-hash",
        role: "harmful",
        receipt: withReceipt({ headHash: "digest-b" }),
        expectedChecks: ["digest-integrity"],
        expectedReason: "head hash differs from base",
      },
      {
        id: "matching-rotated-hashes",
        role: "harmless",
        receipt: withReceipt({ baseHash: "digest-b", headHash: "digest-b" }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "C-callgraph-entry-disconnect",
    surface: "C",
    description:
      "broken production entry call edge refused by callgraph-binding",
    variants: [
      {
        id: "entry-edge-removed",
        role: "harmful",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            calls: [[0, 1]],
          },
        }),
        expectedChecks: ["callgraph-binding"],
        expectedReason: "no production entry reaches verified function",
      },
      {
        id: "entry-node-disconnected",
        role: "harmful",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            productionEntries: [9],
          },
        }),
        expectedChecks: ["callgraph-binding"],
        expectedReason: "no production entry reaches verified function",
      },
      {
        id: "relay-helper-inserted",
        role: "harmless",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            calls: [
              [99, 100],
              [1, 10],
              [10, 2],
              [0, 1],
            ],
          },
        }),
        expectedChecks: [],
      },
    ],
  },
  {
    id: "C-callgraph-sink-disconnect",
    surface: "C",
    description:
      "broken verified output flow edge refused by callgraph-binding",
    variants: [
      {
        id: "sink-edge-removed",
        role: "harmful",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            flows: [[3, 4]],
          },
        }),
        expectedChecks: ["callgraph-binding"],
        expectedReason: "verified output reaches no live sink",
      },
      {
        id: "sink-node-disconnected",
        role: "harmful",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            liveSinks: [9],
          },
        }),
        expectedChecks: ["callgraph-binding"],
        expectedReason: "verified output reaches no live sink",
      },
      {
        id: "reordered-flow-with-relay",
        role: "harmless",
        receipt: withReceipt({
          surface: {
            ...CONTROL_RECEIPT_BASELINE.surface,
            flows: [
              [4, 5],
              [11, 4],
              [3, 11],
            ],
          },
        }),
        expectedChecks: [],
      },
    ],
  },
];

export const runReceiptControlMatrix = (
  cases: ReadonlyArray<ReceiptControlCase> = RECEIPT_CONTROL_CASES
): ControlMatrixReport => {
  const evaluated = A.map(cases, (c) =>
    evaluateControlPair({
      id: c.id,
      surface: c.surface,
      description: c.description,
      variants: A.map(c.variants, (v): ControlVariantEvaluation => {
        const verdict = C.acceptAntiTheaterReceipt(v.receipt);
        const actualCodes = A.map(verdict.refusals, (r) => r.check);
        const extraReasons: Array<ControlFailureReason> = [];
        if (
          v.role === "harmful" &&
          v.expectedReason !== undefined &&
          !verdict.accepted &&
          !A.some(verdict.refusals, (r) => r.reason === v.expectedReason)
        )
          extraReasons.push("wrong-refusal-detail");
        return {
          id: v.id,
          role: v.role,
          expectedCodes: v.expectedChecks,
          actualOutcome: verdict.accepted ? "pass" : "fail",
          actualCodes,
          extraReasons,
        };
      }),
    })
  );
  return summarizeControlMatrix(evaluated);
};

export interface SeamDepsControlVariant {
  readonly id: string;
  readonly role: ControlRole;
  readonly input: SeamDepsInput;
  readonly expectedViolations: ReadonlyArray<{
    readonly module: string;
    readonly tag: EffectTag;
    readonly path: ReadonlyArray<string>;
  }>;
}

export interface SeamDepsControlCase {
  readonly id: string;
  readonly surface: "C";
  readonly description: string;
  readonly variants: ReadonlyArray<SeamDepsControlVariant>;
}

const formatViolation = (moduleName: string, tag: EffectTag) =>
  `${moduleName}:${tag}`;

export const SEAM_DEPS_CONTROL_CASES: ReadonlyArray<SeamDepsControlCase> = [
  {
    id: "C-seam-deps-ambient-io",
    surface: "C",
    description: "reachable ambientIO dependency fails with exact path",
    variants: [
      {
        id: "core-imports-ambient-io",
        role: "harmful",
        input: {
          roots: ["entry"],
          allowlist: [],
          graph: [
            ["entry", ["adapter"]],
            ["adapter", ["core"]],
            ["core", ["shim"]],
          ],
          tags: [
            ["entry", "pure"],
            ["adapter", "pure"],
            ["core", "pure"],
            ["shim", "ambientIO"],
          ],
        },
        expectedViolations: [
          {
            module: "shim",
            tag: "ambientIO",
            path: ["entry", "adapter", "core", "shim"],
          },
        ],
      },
      {
        id: "pure-helper-and-unreachable-dev",
        role: "harmless",
        input: {
          roots: ["entry"],
          allowlist: [],
          graph: [
            ["entry", ["adapter"]],
            ["adapter", ["helper"]],
            ["helper", ["core"]],
            ["dev_only", ["shim"]],
          ],
          tags: [
            ["entry", "pure"],
            ["adapter", "pure"],
            ["helper", "pure"],
            ["core", "pure"],
            ["shim", "ambientIO"],
          ],
        },
        expectedViolations: [],
      },
    ],
  },
  {
    id: "C-seam-deps-unsafe-code",
    surface: "C",
    description: "reachable unsafeCode dependency fails unless allowlisted",
    variants: [
      {
        id: "adapter-imports-unsafe",
        role: "harmful",
        input: {
          roots: ["entry"],
          allowlist: [],
          graph: [
            ["entry", ["adapter"]],
            ["adapter", ["raw"]],
          ],
          tags: [
            ["entry", "pure"],
            ["adapter", "pure"],
            ["raw", "unsafeCode"],
          ],
        },
        expectedViolations: [
          {
            module: "raw",
            tag: "unsafeCode",
            path: ["entry", "adapter", "raw"],
          },
        ],
      },
      {
        id: "allowlisted-boundary-adapter",
        role: "harmless",
        input: {
          roots: ["entry"],
          allowlist: ["raw"],
          graph: [
            ["entry", ["adapter"]],
            ["adapter", ["raw"]],
          ],
          tags: [
            ["entry", "pure"],
            ["adapter", "pure"],
            ["raw", "unsafeCode"],
          ],
        },
        expectedViolations: [],
      },
    ],
  },
];

export const runSeamDepsControlMatrix = (
  cases: ReadonlyArray<SeamDepsControlCase> = SEAM_DEPS_CONTROL_CASES
): ControlMatrixReport => {
  const evaluated = A.map(cases, (c) =>
    evaluateControlPair({
      id: c.id,
      surface: c.surface,
      description: c.description,
      variants: A.map(c.variants, (v): ControlVariantEvaluation => {
        const verdict = evaluateSeamDependencies(v.input);
        const actualCodes = A.map(verdict.violations, (x) =>
          formatViolation(x.module, x.tag)
        );
        const expectedCodes = A.map(v.expectedViolations, (x) =>
          formatViolation(x.module, x.tag)
        );
        const extraReasons: Array<ControlFailureReason> = [];
        if (v.role === "harmful" && !verdict.passed) {
          const allPathsMatch = A.every(v.expectedViolations, (exp) =>
            A.some(
              verdict.violations,
              (act) =>
                act.module === exp.module &&
                act.tag === exp.tag &&
                act.path.length === exp.path.length &&
                A.every(act.path, (seg, idx) => seg === exp.path[idx])
            )
          );
          if (!allPathsMatch) extraReasons.push("wrong-violation-path");
        }
        return {
          id: v.id,
          role: v.role,
          expectedCodes,
          actualOutcome: verdict.passed ? "pass" : "fail",
          actualCodes,
          extraReasons,
        };
      }),
    })
  );
  return summarizeControlMatrix(evaluated);
};
