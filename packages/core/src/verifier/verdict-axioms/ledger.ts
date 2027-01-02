import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  computeVerdictAxiomsDigest,
  decodeEntry,
  decodeLedger,
  decodeToken,
  entryOrder,
  inspectLedger,
  isRecord,
  sortUnique,
  VERDICT_AXIOMS_SCHEMA_VERSION,
  type VerdictAxiomEntry,
  type VerdictAxiomsBuildInput,
  VerdictAxiomsError,
  type VerdictAxiomsErrorCode,
  type VerdictAxiomsLedger,
  type VerdictToken,
} from "./schema.ts";

const fail = (code: VerdictAxiomsErrorCode, message: string) =>
  Result.fail(VerdictAxiomsError.make({ code, message }));

const decodeJson = Schema.decodeUnknownOption(
  Schema.fromJsonString(Schema.Json)
);

export const classifyLedgerObject = (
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
