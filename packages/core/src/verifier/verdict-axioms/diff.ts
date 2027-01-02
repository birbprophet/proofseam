import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import type * as C from "../../contract/index.ts";
import {
  classifyLedgerObject,
  parseVerdictAxioms,
  parseVerdictAxiomsJson,
} from "./ledger.ts";
import {
  entryKey,
  formatEntry,
  isForbiddenKernelAxiom,
  strictOpts,
  VerdictAxiomApproval,
  type VerdictAxiomEntry,
  type VerdictAxiomFinding,
  type VerdictAxiomsDiffResult,
  VerdictAxiomsError,
  type VerdictAxiomsErrorCode,
  type VerdictAxiomsLedger,
} from "./schema.ts";

const fail = (code: VerdictAxiomsErrorCode, message: string) =>
  Result.fail(VerdictAxiomsError.make({ code, message }));

const decodeApprovals = Schema.decodeUnknownResult(
  Schema.Array(VerdictAxiomApproval),
  strictOpts
);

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
