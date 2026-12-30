import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { NanodaReport } from "./nanoda-quorum.ts";

export const VERDICT_AXIOMS_SCHEMA_VERSION = "verdict-axioms/1" as const;

export const VERDICT_ASSUMPTION_KINDS = [
  "axiom",
  "extern",
  "ffi",
  "opaque",
  "trust-boundary",
] as const;
export const VerdictAssumptionKind = Schema.Literals(VERDICT_ASSUMPTION_KINDS);
export type VerdictAssumptionKind = typeof VerdictAssumptionKind.Type;

const FORBIDDEN_AXIOM_NAMES = new Set([
  "sorryAx",
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
]);
const NATIVE_AXIOM_RE = /(?:^|\.)_native(?:\.|$)/u;

export const isForbiddenKernelAxiom = (name: string): boolean =>
  FORBIDDEN_AXIOM_NAMES.has(name) || NATIVE_AXIOM_RE.test(name)
    ? true
    : Str.endsWith("sorryAx")(name);

const VERDICT_TOKEN_RE = /^[^\s\p{C}#\\]+$/u;
export const VerdictToken = C.WellFormedString.check(
  Schema.isPattern(VERDICT_TOKEN_RE)
);
export type VerdictToken = typeof VerdictToken.Type;

export const VerdictAxiomEntry = Schema.Struct({
  target: VerdictToken,
  kind: VerdictAssumptionKind,
  name: VerdictToken,
});
export type VerdictAxiomEntry = typeof VerdictAxiomEntry.Type;

export const VerdictAxiomApproval = Schema.Struct({
  target: VerdictToken,
  kind: VerdictAssumptionKind,
  name: VerdictToken,
  approvedBy: C.WellFormedString,
  reason: C.WellFormedString,
}).check(
  Schema.makeFilter((approval) => {
    if (Str.includes("*")(approval.target) || Str.includes("*")(approval.name))
      return "wildcard approval is forbidden";
    if (approval.kind === "axiom" && isForbiddenKernelAxiom(approval.name))
      return "forbidden kernel axiom cannot be approved";
    return undefined;
  })
);
export type VerdictAxiomApproval = typeof VerdictAxiomApproval.Type;

export const VerdictAxiomsErrorCode = Schema.Literals([
  "empty-ledger",
  "malformed-ledger",
  "non-canonical-ledger",
  "undeclared-target",
  "digest-mismatch",
  "invalid-entry",
  "malformed-evidence",
  "unverified-claim",
  "invalid-report",
]);
export type VerdictAxiomsErrorCode = typeof VerdictAxiomsErrorCode.Type;

export class VerdictAxiomsError extends Schema.TaggedError<
  VerdictAxiomsError,
  { readonly brand: unique symbol }
>()("VerdictAxiomsError", {
  code: VerdictAxiomsErrorCode,
  message: Schema.String,
}) {}

const makeError = (code: VerdictAxiomsErrorCode, message: string) =>
  VerdictAxiomsError.make({ code, message });

const fail = (code: VerdictAxiomsErrorCode, message: string) =>
  Result.fail(makeError(code, message));

const entryOrder: Order.Order<VerdictAxiomEntry> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String]),
  (entry: VerdictAxiomEntry) => [entry.target, entry.kind, entry.name] as const
);

const strictlySortedBy = <A>(
  xs: ReadonlyArray<A>,
  order: Order.Order<A>
): boolean =>
  Arr.every(xs, (x, i) => i === 0 || order(xs[i - 1] ?? x, x) === -1);

const sortUnique = <A>(
  xs: ReadonlyArray<A>,
  order: Order.Order<A>
): Array<A> => {
  const sorted = Arr.sort(xs, order);
  const out: Array<A> = [];
  for (const item of sorted) {
    const prev = out[out.length - 1];
    if (prev === undefined || order(prev, item) !== 0) out.push(item);
  }
  return out;
};

const entryKey = (entry: VerdictAxiomEntry): string =>
  C.canonicalJson([entry.target, entry.kind, entry.name]);

const formatEntry = (entry: VerdictAxiomEntry): string =>
  `${entry.target} [${entry.kind}] ${entry.name}`;

export const computeVerdictAxiomsDigest = ({
  targets,
  entries,
}: {
  readonly targets: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson([
      "proofseam:verdict-axioms/1",
      VERDICT_AXIOMS_SCHEMA_VERSION,
      targets,
      Arr.map(entries, (e) => [e.target, e.kind, e.name]),
    ])
  );

const inspectLedger = (ledger: {
  readonly schemaVersion: string;
  readonly targets: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
  readonly ledgerDigest: string;
}):
  | { readonly code: VerdictAxiomsErrorCode; readonly message: string }
  | undefined => {
  if (ledger.schemaVersion !== VERDICT_AXIOMS_SCHEMA_VERSION)
    return {
      code: "malformed-ledger",
      message: `Unsupported schemaVersion: ${ledger.schemaVersion}`,
    };
  if (ledger.targets.length === 0)
    return {
      code: "empty-ledger",
      message: "Ledger must declare at least one target",
    };
  if (!strictlySortedBy(ledger.targets, Order.String))
    return {
      code: "non-canonical-ledger",
      message: "Ledger targets must be strictly sorted and deduplicated",
    };
  const declared = new Set(ledger.targets);
  for (const entry of ledger.entries) {
    if (!declared.has(entry.target))
      return {
        code: "undeclared-target",
        message: `Entry references undeclared target: ${entry.target}`,
      };
  }
  if (!strictlySortedBy(ledger.entries, entryOrder))
    return {
      code: "non-canonical-ledger",
      message: "Ledger entries must be strictly sorted and deduplicated",
    };
  const expected = computeVerdictAxiomsDigest({
    targets: ledger.targets,
    entries: ledger.entries,
  });
  if (ledger.ledgerDigest !== expected)
    return {
      code: "digest-mismatch",
      message: `Ledger digest mismatch: expected ${expected}, got ${ledger.ledgerDigest}`,
    };
  return undefined;
};

export const VerdictAxiomsLedger = Schema.Struct({
  schemaVersion: Schema.Literal(VERDICT_AXIOMS_SCHEMA_VERSION),
  targets: Schema.NonEmptyArray(VerdictToken),
  entries: Schema.Array(VerdictAxiomEntry),
  ledgerDigest: C.Sha256Digest,
}).check(Schema.makeFilter((ledger) => inspectLedger(ledger)?.message));
export type VerdictAxiomsLedger = typeof VerdictAxiomsLedger.Type;

export interface VerdictAxiomsBuildInput {
  readonly targets?: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
}

const strictOpts = { onExcessProperty: "error" } as const;
const decodeJson = Schema.decodeUnknownOption(
  Schema.fromJsonString(Schema.Json)
);
const decodeToken = Schema.decodeUnknownResult(VerdictToken);
const decodeEntry = Schema.decodeUnknownResult(VerdictAxiomEntry, strictOpts);
const decodeLedger = Schema.decodeUnknownResult(
  VerdictAxiomsLedger,
  strictOpts
);
const decodeReceipt = Schema.decodeUnknownResult(
  C.VerificationReceipt,
  strictOpts
);
const decodeMetrics = Schema.decodeUnknownResult(
  C.AuditSurfaceMetrics,
  strictOpts
);
const decodeNanodaReport = Schema.decodeUnknownResult(NanodaReport, strictOpts);
const decodeApprovals = Schema.decodeUnknownResult(
  Schema.Array(VerdictAxiomApproval),
  strictOpts
);

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const classifyLedgerObject = (
  value: unknown
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  if (!isRecord(value))
    return fail("malformed-ledger", "Ledger must be a JSON object");
  const expectedKeys = new Set([
    "schemaVersion",
    "targets",
    "entries",
    "ledgerDigest",
  ]);
  for (const key of Rec.keys(value)) {
    if (!expectedKeys.has(key))
      return fail("malformed-ledger", `Unexpected ledger property: ${key}`);
  }
  const { schemaVersion, targets, entries, ledgerDigest } = value;
  if (schemaVersion !== VERDICT_AXIOMS_SCHEMA_VERSION)
    return fail("malformed-ledger", "Invalid or missing ledger schemaVersion");
  if (!Arr.isArray(targets))
    return fail("malformed-ledger", "Ledger targets must be an array");
  if (targets.length === 0)
    return fail("empty-ledger", "Ledger must declare at least one target");
  const validTargets: Array<VerdictToken> = [];
  for (const target of targets) {
    const parsed = decodeToken(target);
    if (Result.isFailure(parsed))
      return fail("invalid-entry", `Invalid target token: ${String(target)}`);
    validTargets.push(parsed.success);
  }
  if (!Arr.isArray(entries))
    return fail("malformed-ledger", "Ledger entries must be an array");
  const validEntries: Array<VerdictAxiomEntry> = [];
  for (const entry of entries) {
    const parsed = decodeEntry(entry);
    if (Result.isFailure(parsed))
      return fail("invalid-entry", "Invalid ledger entry");
    validEntries.push(parsed.success);
  }
  if (!Schema.is(C.Sha256Digest)(ledgerDigest))
    return fail("malformed-ledger", "Invalid or missing ledgerDigest");
  const problem = inspectLedger({
    schemaVersion,
    targets: validTargets,
    entries: validEntries,
    ledgerDigest,
  });
  if (problem !== undefined) return fail(problem.code, problem.message);
  const decoded = decodeLedger(value);
  if (Result.isFailure(decoded))
    return fail("malformed-ledger", decoded.failure.message);
  return Result.succeed(decoded.success);
};

export const buildVerdictAxiomsLedger = (
  input: VerdictAxiomsBuildInput
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  const rawTargets: Array<VerdictToken> = [];
  for (const target of input.targets ?? []) {
    const parsed = decodeToken(target);
    if (Result.isFailure(parsed))
      return fail("invalid-entry", `Invalid target token: ${target}`);
    rawTargets.push(parsed.success);
  }
  const rawEntries: Array<VerdictAxiomEntry> = [];
  for (const entry of input.entries) {
    const parsed = decodeEntry(entry);
    if (Result.isFailure(parsed))
      return fail("invalid-entry", "Invalid ledger entry");
    rawEntries.push(parsed.success);
    rawTargets.push(parsed.success.target);
  }
  const targets = sortUnique(rawTargets, Order.String);
  if (!Arr.isArrayNonEmpty(targets))
    return fail("empty-ledger", "Ledger must declare at least one target");
  const entries = sortUnique(rawEntries, entryOrder);
  const ledgerDigest = computeVerdictAxiomsDigest({ targets, entries });
  const decoded = decodeLedger({
    schemaVersion: VERDICT_AXIOMS_SCHEMA_VERSION,
    targets,
    entries,
    ledgerDigest,
  });
  if (Result.isFailure(decoded))
    return fail("malformed-ledger", decoded.failure.message);
  return Result.succeed(decoded.success);
};

const renderLedgerText = (ledger: VerdictAxiomsLedger): string => {
  const lines: Array<string> = [VERDICT_AXIOMS_SCHEMA_VERSION];
  for (const target of ledger.targets) lines.push(`target\t${target}`);
  for (const entry of ledger.entries)
    lines.push(`entry\t${entry.target}\t${entry.kind}\t${entry.name}`);
  lines.push(`digest\t${ledger.ledgerDigest}`);
  return `${Arr.join(lines, "\n")}\n`;
};

const assertValidLedger = (
  ledger: VerdictAxiomsLedger
): VerdictAxiomsLedger => {
  const checked = classifyLedgerObject(ledger);
  if (Result.isFailure(checked)) throw checked.failure;
  return checked.success;
};

export const formatVerdictAxioms = (ledger: VerdictAxiomsLedger): string =>
  renderLedgerText(assertValidLedger(ledger));

export const formatVerdictAxiomsJson = (ledger: VerdictAxiomsLedger): string =>
  C.canonicalJson(assertValidLedger(ledger));

const DIGEST_LINE_RE = /^digest\t(sha256:[0-9a-f]{64})$/u;

export const parseVerdictAxioms = (
  raw: string
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  if (typeof raw !== "string")
    return fail("malformed-ledger", "Ledger input must be a string");
  if (raw === "" || Str.trim(raw) === "")
    return fail("empty-ledger", "Ledger text is empty");
  if (
    Str.includes("\0")(raw) ||
    Str.includes("\r")(raw) ||
    !Str.endsWith("\n")(raw)
  )
    return fail(
      "malformed-ledger",
      "Ledger text must use LF line endings with a trailing newline and no control bytes"
    );
  const lines = Str.split("\n")(Str.slice(0, -1)(raw));
  if (lines.length < 2)
    return fail("malformed-ledger", "Ledger text is truncated");
  if (lines[0] !== VERDICT_AXIOMS_SCHEMA_VERSION)
    return fail("malformed-ledger", `Invalid ledger header: ${lines[0]}`);
  const footerMatch = DIGEST_LINE_RE.exec(lines[lines.length - 1] ?? "");
  if (footerMatch === null || footerMatch[1] === undefined)
    return fail("malformed-ledger", "Invalid or missing ledger digest line");
  const ledgerDigest = footerMatch[1];
  const targets: Array<VerdictToken> = [];
  const entries: Array<VerdictAxiomEntry> = [];
  const declared = new Set<string>();
  let seenEntry = false;
  for (let i = 1; i < lines.length - 1; i += 1) {
    const line = lines[i] ?? "";
    const parts = Str.split("\t")(line);
    const tag = parts[0];
    if (tag === "target") {
      if (seenEntry)
        return fail(
          "non-canonical-ledger",
          `Target line appears after entry line at line ${String(i + 1)}`
        );
      if (parts.length !== 2)
        return fail(
          "malformed-ledger",
          `Malformed target line at line ${String(i + 1)}`
        );
      const parsedTarget = decodeToken(parts[1]);
      if (Result.isFailure(parsedTarget))
        return fail(
          "invalid-entry",
          `Invalid target token at line ${String(i + 1)}`
        );
      const prev = targets[targets.length - 1];
      if (prev !== undefined && Order.String(prev, parsedTarget.success) !== -1)
        return fail(
          "non-canonical-ledger",
          `Targets are not strictly sorted and unique at line ${String(i + 1)}`
        );
      targets.push(parsedTarget.success);
      declared.add(parsedTarget.success);
    } else if (tag === "entry") {
      seenEntry = true;
      if (parts.length !== 4)
        return fail(
          "malformed-ledger",
          `Malformed entry line at line ${String(i + 1)}`
        );
      const parsedEntry = decodeEntry({
        target: parts[1],
        kind: parts[2],
        name: parts[3],
      });
      if (Result.isFailure(parsedEntry))
        return fail(
          "invalid-entry",
          `Invalid entry line at line ${String(i + 1)}`
        );
      if (!declared.has(parsedEntry.success.target))
        return fail(
          "undeclared-target",
          `Entry references undeclared target at line ${String(i + 1)}: ${parsedEntry.success.target}`
        );
      const prev = entries[entries.length - 1];
      if (prev !== undefined && entryOrder(prev, parsedEntry.success) !== -1)
        return fail(
          "non-canonical-ledger",
          `Entries are not strictly sorted and unique at line ${String(i + 1)}`
        );
      entries.push(parsedEntry.success);
    } else {
      return fail(
        "malformed-ledger",
        `Unexpected ledger record at line ${String(i + 1)}`
      );
    }
  }
  if (!Arr.isArrayNonEmpty(targets))
    return fail("empty-ledger", "Ledger must declare at least one target");
  const expected = computeVerdictAxiomsDigest({ targets, entries });
  if (ledgerDigest !== expected)
    return fail(
      "digest-mismatch",
      `Ledger digest mismatch: expected ${expected}, got ${ledgerDigest}`
    );
  const decoded = decodeLedger({
    schemaVersion: VERDICT_AXIOMS_SCHEMA_VERSION,
    targets,
    entries,
    ledgerDigest,
  });
  if (Result.isFailure(decoded))
    return fail("malformed-ledger", decoded.failure.message);
  if (renderLedgerText(decoded.success) !== raw)
    return fail("non-canonical-ledger", "Ledger text is not canonical");
  return Result.succeed(decoded.success);
};

export const parseVerdictAxiomsJson = (
  raw: string
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  if (typeof raw !== "string")
    return fail("malformed-ledger", "Ledger JSON input must be a string");
  if (raw === "" || Str.trim(raw) === "")
    return fail("empty-ledger", "Ledger JSON is empty");
  const parsed = decodeJson(raw);
  if (Option.isNone(parsed))
    return fail("malformed-ledger", "Ledger JSON could not be parsed");
  const checked = classifyLedgerObject(parsed.value);
  if (Result.isFailure(checked)) return checked;
  if (C.canonicalJson(checked.success) !== raw)
    return fail("non-canonical-ledger", "Ledger JSON is not canonical");
  return checked;
};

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

export const VerdictAxiomFindingCode = Schema.Literals([
  "new-assumption",
  "forbidden-axiom",
  "malformed-base",
  "malformed-head",
  "invalid-approval",
]);
export type VerdictAxiomFindingCode = typeof VerdictAxiomFindingCode.Type;

export const VerdictAxiomFinding = Schema.Struct({
  code: VerdictAxiomFindingCode,
  severity: Schema.Literal("error"),
  message: C.WellFormedString,
  entry: Schema.optionalKey(VerdictAxiomEntry),
});
export type VerdictAxiomFinding = typeof VerdictAxiomFinding.Type;

export const VerdictAxiomsDiffResult = Schema.Struct({
  ok: Schema.Boolean,
  baseDigest: Schema.optionalKey(C.Sha256Digest),
  headDigest: Schema.optionalKey(C.Sha256Digest),
  added: Schema.Array(VerdictAxiomEntry),
  removed: Schema.Array(VerdictAxiomEntry),
  approved: Schema.Array(VerdictAxiomEntry),
  unapproved: Schema.Array(VerdictAxiomEntry),
  forbidden: Schema.Array(VerdictAxiomEntry),
  addedTargets: Schema.Array(VerdictToken),
  removedTargets: Schema.Array(VerdictToken),
  findings: Schema.Array(VerdictAxiomFinding),
});
export type VerdictAxiomsDiffResult = typeof VerdictAxiomsDiffResult.Type;

export interface DiffVerdictAxiomsInput {
  readonly base: VerdictAxiomsLedger | string;
  readonly head: VerdictAxiomsLedger | string;
  readonly format?: "text" | "json" | "auto";
  readonly approvals?: ReadonlyArray<VerdictAxiomApproval>;
}

const resolveLedger = (
  input: VerdictAxiomsLedger | string,
  format: "text" | "json" | "auto"
): Result.Result<VerdictAxiomsLedger, VerdictAxiomsError> => {
  if (typeof input !== "string") return classifyLedgerObject(input);
  if (format === "text") return parseVerdictAxioms(input);
  if (format === "json") return parseVerdictAxiomsJson(input);
  if (input === "" || Str.trim(input) === "")
    return fail("empty-ledger", "Ledger input is empty");
  return Str.startsWith("{")(input)
    ? parseVerdictAxiomsJson(input)
    : parseVerdictAxioms(input);
};

const emptyDiff = (
  findings: ReadonlyArray<VerdictAxiomFinding>,
  digests?: {
    readonly baseDigest?: C.Sha256Digest;
    readonly headDigest?: C.Sha256Digest;
  }
): VerdictAxiomsDiffResult => ({
  ok: false,
  ...(digests?.baseDigest === undefined
    ? {}
    : { baseDigest: digests.baseDigest }),
  ...(digests?.headDigest === undefined
    ? {}
    : { headDigest: digests.headDigest }),
  added: [],
  removed: [],
  approved: [],
  unapproved: [],
  forbidden: [],
  addedTargets: [],
  removedTargets: [],
  findings: [...findings],
});

export const diffVerdictAxioms = (
  input: DiffVerdictAxiomsInput
): VerdictAxiomsDiffResult => {
  const format = input.format ?? "auto";
  const findings: Array<VerdictAxiomFinding> = [];
  const baseResult = resolveLedger(input.base, format);
  if (Result.isFailure(baseResult))
    findings.push({
      code: "malformed-base",
      severity: "error",
      message: `${baseResult.failure.code}: ${baseResult.failure.message}`,
    });
  const headResult = resolveLedger(input.head, format);
  if (Result.isFailure(headResult))
    findings.push({
      code: "malformed-head",
      severity: "error",
      message: `${headResult.failure.code}: ${headResult.failure.message}`,
    });
  const approvalsResult = decodeApprovals(input.approvals ?? []);
  const approvalKeys = new Set<string>();
  if (Result.isFailure(approvalsResult)) {
    findings.push({
      code: "invalid-approval",
      severity: "error",
      message: approvalsResult.failure.message,
    });
  } else {
    for (const approval of approvalsResult.success) {
      const key = entryKey(approval);
      if (approvalKeys.has(key))
        findings.push({
          code: "invalid-approval",
          severity: "error",
          message: `Duplicate approval for ${formatEntry(approval)}`,
          entry: {
            target: approval.target,
            kind: approval.kind,
            name: approval.name,
          },
        });
      approvalKeys.add(key);
    }
  }
  if (
    findings.length > 0 ||
    Result.isFailure(baseResult) ||
    Result.isFailure(headResult)
  )
    return emptyDiff(findings, {
      ...(Result.isSuccess(baseResult)
        ? { baseDigest: baseResult.success.ledgerDigest }
        : {}),
      ...(Result.isSuccess(headResult)
        ? { headDigest: headResult.success.ledgerDigest }
        : {}),
    });
  const base = baseResult.success;
  const head = headResult.success;
  const baseKeys = new Set(Arr.map(base.entries, entryKey));
  const headKeys = new Set(Arr.map(head.entries, entryKey));
  const baseTargets = new Set(base.targets);
  const headTargets = new Set(head.targets);
  const added = Arr.filter(head.entries, (e) => !baseKeys.has(entryKey(e)));
  const removed = Arr.filter(base.entries, (e) => !headKeys.has(entryKey(e)));
  const addedTargets = Arr.filter(head.targets, (t) => !baseTargets.has(t));
  const removedTargets = Arr.filter(base.targets, (t) => !headTargets.has(t));
  const forbidden = Arr.filter(
    head.entries,
    (e) => e.kind === "axiom" && isForbiddenKernelAxiom(e.name)
  );
  const forbiddenKeys = new Set(Arr.map(forbidden, entryKey));
  const approved: Array<VerdictAxiomEntry> = [];
  const unapproved: Array<VerdictAxiomEntry> = [];
  for (const entry of forbidden) {
    findings.push({
      code: "forbidden-axiom",
      severity: "error",
      message: `Forbidden kernel axiom present in head: ${formatEntry(entry)}`,
      entry,
    });
  }
  for (const entry of added) {
    const key = entryKey(entry);
    if (forbiddenKeys.has(key)) continue;
    if (approvalKeys.has(key)) {
      approved.push(entry);
    } else {
      unapproved.push(entry);
      findings.push({
        code: "new-assumption",
        severity: "error",
        message: `Unapproved new assumption introduced: ${formatEntry(entry)}`,
        entry,
      });
    }
  }
  return {
    ok: findings.length === 0,
    baseDigest: base.ledgerDigest,
    headDigest: head.ledgerDigest,
    added,
    removed,
    approved,
    unapproved,
    forbidden,
    addedTargets,
    removedTargets,
    findings,
  };
};

export const formatVerdictAxiomsDiff = (
  result: VerdictAxiomsDiffResult
): string => {
  if (result.ok) {
    const lines = [
      `PASS verdict-axioms (base=${result.baseDigest ?? "none"}, head=${result.headDigest ?? "none"}, added=${String(result.added.length)}, approved=${String(result.approved.length)}, removed=${String(result.removed.length)})`,
    ];
    for (const entry of result.approved)
      lines.push(`approved: ${formatEntry(entry)}`);
    for (const entry of result.removed)
      lines.push(`removed: ${formatEntry(entry)}`);
    return `${Arr.join(lines, "\n")}\n`;
  }
  const lines = [
    `FAIL verdict-axioms (findings=${String(result.findings.length)}, unapproved=${String(result.unapproved.length)}, forbidden=${String(result.forbidden.length)})`,
  ];
  for (const finding of result.findings)
    lines.push(`error ${finding.code}: ${finding.message}`);
  return `${Arr.join(lines, "\n")}\n`;
};
