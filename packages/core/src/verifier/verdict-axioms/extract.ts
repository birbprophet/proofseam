import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { NanodaReport } from "../nanoda-quorum.ts";
import { buildVerdictAxiomsLedger } from "./ledger.ts";
import {
  decodeToken,
  entryOrder,
  isRecord,
  sortUnique,
  strictOpts,
  type VerdictAxiomEntry,
  VerdictAxiomsError,
  type VerdictAxiomsErrorCode,
  type VerdictAxiomsLedger,
  type VerdictToken,
} from "./schema.ts";

const fail = (code: VerdictAxiomsErrorCode, message: string) =>
  Result.fail(VerdictAxiomsError.make({ code, message }));

const decodeReceipt = Schema.decodeUnknownResult(
  C.VerificationReceipt,
  strictOpts
);
const decodeMetrics = Schema.decodeUnknownResult(
  C.AuditSurfaceMetrics,
  strictOpts
);
const decodeNanodaReport = Schema.decodeUnknownResult(NanodaReport, strictOpts);

export interface AuditReportAssumptionSource {
  readonly receipt: C.VerificationReceipt;
  readonly metrics: C.AuditSurfaceMetrics;
}

export type VerdictAxiomsGranularity = "module" | "claim";

export interface BuildFromAuditReportsInput {
  readonly reports: ReadonlyArray<AuditReportAssumptionSource>;
  readonly granularity?: VerdictAxiomsGranularity;
  readonly extraTargets?: ReadonlyArray<string>;
  readonly extraEntries?: ReadonlyArray<VerdictAxiomEntry>;
  readonly nanodaReports?: ReadonlyArray<{
    readonly target: string;
    readonly report: typeof NanodaReport.Type;
  }>;
}

const AXIOM_FREE_EVIDENCE_RE =
  /^lean4 kernel: axiom-free proof(?:; non-vacuity=(?:unconditioned|witnessed|unwitnessed|vacuous))?(?:; premises=(?:0|[1-9]\d*\(sha256:[0-9a-f]{64}\)))?; mem=(?:systemd|watchdog); sandbox=(bwrap|sandbox-exec|none)(?:; reused-oleans=[1-9]\d*\(sha256:[0-9a-f]{64}\); reused-loc=unmeasured(?:; meta-deps=[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\)(?:,[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\))*)?)?$/u;
const AXIOM_PROOF_EVIDENCE_RE =
  /^lean4 kernel proof; axioms: ([^;]+)(?:; non-vacuity=(?:unconditioned|witnessed|unwitnessed|vacuous))?(?:; premises=(?:0|[1-9]\d*\(sha256:[0-9a-f]{64}\)))?; mem=(?:systemd|watchdog); sandbox=(bwrap|sandbox-exec|none)(?:; reused-oleans=[1-9]\d*\(sha256:[0-9a-f]{64}\); reused-loc=unmeasured(?:; meta-deps=[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\)(?:,[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\))*)?)?$/u;

export const extractAssumptionsFromAuditReport = ({
  report,
  granularity = "module",
}: {
  readonly report: AuditReportAssumptionSource;
  readonly granularity?: VerdictAxiomsGranularity;
}): Result.Result<
  {
    readonly targets: ReadonlyArray<VerdictToken>;
    readonly entries: ReadonlyArray<VerdictAxiomEntry>;
  },
  VerdictAxiomsError
> => {
  if (!isRecord(report))
    return fail("invalid-report", "Audit report must be an object");
  const receiptResult = decodeReceipt(report.receipt);
  if (Result.isFailure(receiptResult))
    return fail("invalid-report", "Invalid verification receipt");
  const metricsResult = decodeMetrics(report.metrics);
  if (Result.isFailure(metricsResult))
    return fail("invalid-report", "Invalid audit surface metrics");
  const receipt = receiptResult.success;
  const metrics = metricsResult.success;
  const moduleTargetResult = decodeToken(receipt.moduleName);
  if (Result.isFailure(moduleTargetResult))
    return fail(
      "invalid-entry",
      `Invalid module target: ${receipt.moduleName}`
    );
  const moduleTarget = moduleTargetResult.success;
  const targets: Array<VerdictToken> = [moduleTarget];
  const entries: Array<VerdictAxiomEntry> = [];
  if (receipt.backend !== "lean4")
    return fail(
      "malformed-evidence",
      `Unsupported verifier backend for evidence parsing: ${receipt.backend}`
    );
  if (receipt.claims.length < receipt.theoremCount)
    return fail(
      "invalid-report",
      `Receipt claim count ${String(receipt.claims.length)} is less than theoremCount ${String(receipt.theoremCount)}`
    );
  for (const claim of receipt.claims) {
    if (claim.status === "unverified" || claim.status === "inconclusive")
      return fail(
        "unverified-claim",
        `Claim ${claim.name} has status ${claim.status}`
      );
    const targetCandidate =
      granularity === "claim" ? `${moduleTarget}::${claim.name}` : moduleTarget;
    const claimTargetResult = decodeToken(targetCandidate);
    if (Result.isFailure(claimTargetResult))
      return fail("invalid-entry", `Invalid claim target: ${targetCandidate}`);
    const claimTarget = claimTargetResult.success;
    if (granularity === "claim") targets.push(claimTarget);
    if (claim.evidence === "expected axiom") {
      if (claim.status !== "assumed")
        return fail(
          "malformed-evidence",
          `Declared axiom claim ${claim.name} must have status assumed`
        );
      const axResult = decodeToken(claim.name);
      if (Result.isFailure(axResult))
        return fail("invalid-entry", `Invalid axiom name: ${claim.name}`);
      entries.push({
        target: claimTarget,
        kind: "axiom",
        name: axResult.success,
      });
      continue;
    }
    const freeMatch = AXIOM_FREE_EVIDENCE_RE.exec(claim.evidence);
    if (freeMatch !== null) {
      if (claim.status !== "proven")
        return fail(
          "malformed-evidence",
          `Axiom-free claim ${claim.name} must have status proven`
        );
      if (freeMatch[1] === "none")
        entries.push({
          target: claimTarget,
          kind: "trust-boundary",
          name: "sandbox:none",
        });
      continue;
    }
    const axMatch = AXIOM_PROOF_EVIDENCE_RE.exec(claim.evidence);
    if (axMatch === null || axMatch[1] === undefined)
      return fail(
        "malformed-evidence",
        `Unrecognized claim evidence for ${claim.name}`
      );
    const axNames = Str.split(",")(axMatch[1]);
    for (const axName of axNames) {
      const axResult = decodeToken(axName);
      if (Result.isFailure(axResult))
        return fail(
          "malformed-evidence",
          `Invalid axiom name in evidence for ${claim.name}`
        );
      entries.push({
        target: claimTarget,
        kind: "axiom",
        name: axResult.success,
      });
    }
    if (axMatch[2] === "none")
      entries.push({
        target: claimTarget,
        kind: "trust-boundary",
        name: "sandbox:none",
      });
  }
  for (const violation of metrics.internalAxiomViolations) {
    const axResult = decodeToken(violation);
    if (Result.isFailure(axResult))
      return fail(
        "invalid-entry",
        `Invalid internal axiom violation: ${violation}`
      );
    entries.push({
      target: moduleTarget,
      kind: "axiom",
      name: axResult.success,
    });
  }
  return Result.succeed({
    targets: sortUnique(targets, Order.String),
    entries: sortUnique(entries, entryOrder),
  });
};

export const buildVerdictAxiomsFromAuditReports = (
  input: BuildFromAuditReportsInput
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  const targets: Array<string> = [...(input.extraTargets ?? [])];
  const entries: Array<VerdictAxiomEntry> = [...(input.extraEntries ?? [])];
  for (const report of input.reports) {
    const extracted = extractAssumptionsFromAuditReport({
      report,
      ...(input.granularity === undefined
        ? {}
        : { granularity: input.granularity }),
    });
    if (Result.isFailure(extracted))
      return fail(extracted.failure.code, extracted.failure.message);
    targets.push(...extracted.success.targets);
    entries.push(...extracted.success.entries);
  }
  for (const item of input.nanodaReports ?? []) {
    const targetResult = decodeToken(item.target);
    if (Result.isFailure(targetResult))
      return fail("invalid-entry", `Invalid nanoda target: ${item.target}`);
    const parsedReport = decodeNanodaReport(item.report);
    if (Result.isFailure(parsedReport))
      return fail("invalid-report", "Invalid nanoda quorum report");
    targets.push(targetResult.success);
    for (const axiom of parsedReport.success.axioms) {
      const axResult = decodeToken(axiom);
      if (Result.isFailure(axResult))
        return fail("invalid-entry", `Invalid nanoda axiom: ${axiom}`);
      entries.push({
        target: targetResult.success,
        kind: "axiom",
        name: axResult.success,
      });
    }
  }
  return buildVerdictAxiomsLedger({ targets, entries });
};
