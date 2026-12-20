import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Schema from "effect/Schema";

import { AssuranceRung } from "./rung.ts";
import { WellFormedString } from "./text.ts";

export const DEFAULT_DE_BRUIJN_BUDGET_LOC = 2_200;
export const MAX_CEGIS_ROUNDS = 3;

export const ProbeId = WellFormedString.pipe(Schema.brand("ProbeId"));
export type ProbeId = typeof ProbeId.Type;

export const CandidateId = WellFormedString.pipe(Schema.brand("CandidateId"));
export type CandidateId = typeof CandidateId.Type;

export const VerifierBackendKind = Schema.Literals([
  "lean4",
  "independent-kernel",
]);
export type VerifierBackendKind = typeof VerifierBackendKind.Type;

export const ReceiptMode = Schema.Literals(["strict", "diagnostic"]);
export type ReceiptMode = typeof ReceiptMode.Type;

export const VacuityStatus = Schema.Literals([
  "unconditioned",
  "witnessed",
  "unwitnessed",
  "vacuous",
]);
export type VacuityStatus = typeof VacuityStatus.Type;

export const NonVacuityMode = Schema.Literals([
  "refute-vacuous",
  "require-witness",
]);
export type NonVacuityMode = typeof NonVacuityMode.Type;

export const TheoremVacuityOutcome = Schema.Struct({
  name: WellFormedString,
  hypothesisCount: Schema.Int.check(Schema.isGreaterThanOrEqualTo(0)),
  status: VacuityStatus,
  witnessTheorem: Schema.optionalKey(WellFormedString),
});
export type TheoremVacuityOutcome = typeof TheoremVacuityOutcome.Type;

export const nonVacuityFailure: {
  (
    mode: NonVacuityMode
  ): (outcome: TheoremVacuityOutcome) => string | undefined;
  (outcome: TheoremVacuityOutcome, mode: NonVacuityMode): string | undefined;
} = dual(
  2,
  (
    outcome: TheoremVacuityOutcome,
    mode: NonVacuityMode
  ): string | undefined => {
    if (outcome.hypothesisCount === 0)
      return outcome.status === "unconditioned"
        ? undefined
        : "unconditioned theorem has unexpected vacuity status";
    if (outcome.status === "unconditioned")
      return "conditioned theorem marked unconditioned";
    if (outcome.status === "vacuous")
      return "vacuous theorem hypotheses are unsatisfiable";
    if (outcome.status === "witnessed" && outcome.witnessTheorem === undefined)
      return "witnessed theorem missing witness theorem name";
    if (mode === "require-witness" && outcome.status === "unwitnessed")
      return "missing non-vacuity witness for conditioned theorem";
    return undefined;
  }
);

export const SurfaceStatus = Schema.Literals([
  "proven",
  "assumed",
  "unverified",
  "inconclusive",
]);
export type SurfaceStatus = typeof SurfaceStatus.Type;

export const SurfaceClaim = Schema.Struct({
  name: WellFormedString,
  status: SurfaceStatus,
  evidence: WellFormedString,
});
export type SurfaceClaim = typeof SurfaceClaim.Type;

export const CounterexampleProbe = Schema.Struct({
  probeId: ProbeId,
  inputJson: WellFormedString,
  question: WellFormedString,
  candidateIds: Schema.NonEmptyArray(CandidateId),
});
export type CounterexampleProbe = typeof CounterexampleProbe.Type;

const ReceiptFields = Schema.Struct({
  moduleName: WellFormedString,
  specHash: WellFormedString,
  backend: VerifierBackendKind,
  toolchain: WellFormedString,
  tcbLoc: Schema.Int.check(Schema.isGreaterThanOrEqualTo(0)),
  deBruijnBudgetLoc: Schema.Int.check(Schema.isGreaterThan(0)),
  theoremCount: Schema.Int.check(Schema.isGreaterThanOrEqualTo(0)),
  claims: Schema.Array(SurfaceClaim),
  rung: Schema.optionalKey(AssuranceRung),
  mode: Schema.optionalKey(ReceiptMode),
  vacuity: Schema.optionalKey(Schema.Array(TheoremVacuityOutcome)),
});

const vacuityUnique = (
  vacuity: ReadonlyArray<TheoremVacuityOutcome> | undefined
): boolean =>
  vacuity === undefined ||
  new Set(Arr.map(vacuity, (v) => v.name)).size === vacuity.length;

export const receiptDischargesAll = (r: typeof ReceiptFields.Type): boolean =>
  r.mode !== "diagnostic" &&
  r.theoremCount >= 1 &&
  r.claims.length === r.theoremCount &&
  new Set(Arr.map(r.claims, (c) => c.name)).size === r.claims.length &&
  Arr.every(r.claims, (c) => c.status === "proven") &&
  vacuityUnique(r.vacuity) &&
  (r.vacuity === undefined ||
    Arr.every(
      r.vacuity,
      (v) => nonVacuityFailure(v, "refute-vacuous") === undefined
    )) &&
  r.tcbLoc <= r.deBruijnBudgetLoc;

export const VerificationReceipt = ReceiptFields.check(
  Schema.makeFilter((r) => {
    if (!vacuityUnique(r.vacuity)) return "duplicate theorem vacuity entry";
    return (
      r.rung === undefined ||
      receiptDischargesAll(r) ||
      "rung-tagged receipt requires every theorem proven once within budget"
    );
  })
);
export type VerificationReceipt = typeof VerificationReceipt.Type;

export const withinAuditBudget = (receipt: VerificationReceipt): boolean =>
  receipt.tcbLoc <= receipt.deBruijnBudgetLoc;

export const countByStatus: {
  (status: SurfaceStatus): (receipt: VerificationReceipt) => number;
  (receipt: VerificationReceipt, status: SurfaceStatus): number;
} = dual(2, (receipt: VerificationReceipt, status: SurfaceStatus): number => {
  let count = 0;
  for (const claim of receipt.claims) {
    if (claim.status === status) count += 1;
  }
  return count;
});
