import * as Schema from "effect/Schema";

import { meetsPercent } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString } from "./text.ts";

const NonNegativeInt = Schema.Int.check(Schema.isGreaterThanOrEqualTo(0));

const MIN_DETERMINISM_PASSES = 3;
const MIN_REAL_COMPARISON_PERCENT = 50;
const MIN_MUTANT_KILL_PERCENT = 95;

export const AuditSurfaceMetrics = Schema.Struct({
  customDefCount: NonNegativeInt,
  atomicAssumptionCount: NonNegativeInt,
  internalAxiomViolations: Schema.Array(WellFormedString),
  specAndAssumptionsLoc: NonNegativeInt,
  proofMachineryLoc: NonNegativeInt,
});
export type AuditSurfaceMetrics = typeof AuditSurfaceMetrics.Type;

export const CopyEnumStatus = Schema.Union([
  Schema.Struct({
    status: Schema.Literals(["compared", "support", "reached"]),
  }),
  Schema.Struct({
    status: Schema.Literal("left-out"),
    reason: WellFormedString,
  }),
]);
export type CopyEnumStatus = typeof CopyEnumStatus.Type;

export const CompiledDefKind = Schema.Literals([
  "def",
  "abbrev",
  "instance",
  "opaque",
]);
export type CompiledDefKind = typeof CompiledDefKind.Type;

export const CompiledDefAuditEntry = Schema.Struct({
  name: WellFormedString,
  moduleName: WellFormedString,
  kind: CompiledDefKind,
  bodyDigest: Sha256Digest,
  referencedByTheorems: Schema.Array(WellFormedString),
  copyStatus: CopyEnumStatus,
  duplicateCopies: Schema.Array(WellFormedString),
});
export type CompiledDefAuditEntry = typeof CompiledDefAuditEntry.Type;

export const DiscrepancyReason = Schema.Literals([
  "no-theorem",
  "false-of-original",
  "another-copy",
  "leaves-x-out",
  "too-weak",
]);
export type DiscrepancyReason = typeof DiscrepancyReason.Type;

export const RefusalAsymmetry = Schema.Literals([
  "none",
  "original-only",
  "model-only",
]);
export type RefusalAsymmetry = typeof RefusalAsymmetry.Type;

export const HarnessQualificationReport = Schema.Struct({
  harnessId: WellFormedString,
  buildPassed: Schema.Boolean,
  codecRoundTripPassed: Schema.Boolean,
  determinismPasses: NonNegativeInt,
  upstreamFixturesPassed: Schema.Boolean,
  realTargetCalled: Schema.Boolean,
  totalComparisons: NonNegativeInt,
  realComparisons: NonNegativeInt,
  plantedMutantsTotal: NonNegativeInt,
  plantedMutantsKilled: NonNegativeInt,
}).check(
  Schema.makeFilter((report) => {
    if (!report.buildPassed) return "check 1 failed: build";
    if (!report.codecRoundTripPassed) return "check 2 failed: codec round-trip";
    if (report.determinismPasses < MIN_DETERMINISM_PASSES)
      return "check 3 failed: 3-pass determinism";
    if (!report.upstreamFixturesPassed)
      return "check 4 failed: upstream fixtures";
    if (!report.realTargetCalled) return "check 5 failed: real-target call";
    if (
      report.totalComparisons <= 0 ||
      report.realComparisons > report.totalComparisons ||
      !meetsPercent(
        report.realComparisons,
        report.totalComparisons,
        MIN_REAL_COMPARISON_PERCENT
      )
    )
      return "check 6 failed: real comparison share";
    if (
      report.plantedMutantsTotal <= 0 ||
      report.plantedMutantsKilled > report.plantedMutantsTotal ||
      !meetsPercent(
        report.plantedMutantsKilled,
        report.plantedMutantsTotal,
        MIN_MUTANT_KILL_PERCENT
      )
    )
      return "check 7 failed: planted-mutant kill rate < 95%";
    return true;
  })
);
export type HarnessQualificationReport = typeof HarnessQualificationReport.Type;
