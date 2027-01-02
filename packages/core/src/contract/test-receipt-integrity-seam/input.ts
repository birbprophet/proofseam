import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { isPlainRecord } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import {
  digestOf,
  type Sha256Digest as H,
  kit,
  sha256Digest,
} from "../text.ts";
import { evalOps as Ev } from "./eval-helpers.ts";
import { msgOps as M } from "./receipt-messages.ts";
import * as Sch from "./schema.ts";

const {
  FORBIDDEN_KEYS,
  MAX_TEST_RECEIPT_FILES,
  MAX_TEST_RECEIPT_SOURCE_CHARS,
  MAX_TEST_RECEIPT_SOURCES,
  MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS,
  canonicalFileEntry,
} = Sch;
type Inp = Sch.TestReceiptIntegrityInput;
type Src = Sch.TestReceiptIntegritySource;
type Vrd = Sch.TestReceiptIntegrityVerdict;

const findForbiddenKey = (
  value: unknown,
  seen: WeakSet<object>
): string | undefined => {
  if (typeof value !== "object" || value === null || seen.has(value))
    return undefined;
  seen.add(value);
  if (Arr.isArray(value)) {
    for (let i = 0; i < value.length; i += 1) {
      const hit = findForbiddenKey(value[i], seen);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  for (const name of Object.getOwnPropertyNames(value)) {
    if (FORBIDDEN_KEYS.has(name)) return name;
    const hit = findForbiddenKey(
      Object.getOwnPropertyDescriptor(value, name)?.value,
      seen
    );
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const checkRawBounds = (raw: unknown): string | undefined => {
  if (!isPlainRecord(raw)) return "input must be a plain JSON object";
  const forbidden = findForbiddenKey(raw, new WeakSet());
  if (forbidden !== undefined) return `forbidden key in input: ${forbidden}`;
  const files = raw["files"];
  if (Arr.isArray(files) && files.length > MAX_TEST_RECEIPT_FILES) {
    return `files exceeds limit (${String(files.length)} > ${String(MAX_TEST_RECEIPT_FILES)})`;
  }
  return Ev.checkRawRestBounds(
    raw,
    (inline) => inline.length > MAX_TEST_RECEIPT_SOURCE_CHARS
  );
};

export const checkSourcesBounds = (sources: ReadonlyArray<Src>) => {
  if (sources.length > MAX_TEST_RECEIPT_SOURCES) {
    return `sources exceeds limit (${String(sources.length)} > ${String(MAX_TEST_RECEIPT_SOURCES)})`;
  }
  const seen = new Set<string>();
  const duplicates = new Set<string>();
  const oversized = new Map<string, number>();
  for (const s of sources) {
    if (seen.has(s.path)) {
      duplicates.add(s.path);
    } else seen.add(s.path);
    if (s.content !== null && s.content.length > MAX_TEST_RECEIPT_SOURCE_CHARS)
      M.trackOversized(oversized, s.path, s.content.length);
  }
  return Ev.formatSourceBoundsErr(duplicates, oversized);
};

export const decodeTestReceiptIntegrityInput = (raw: unknown) => {
  const boundsErr = checkRawBounds(raw);
  if (boundsErr !== undefined) {
    return Result.fail({
      message: `Invalid test-receipt-integrity input: ${boundsErr}`,
    });
  }
  return Result.mapError(Ev.decodeRawInput(raw), (e) => ({
    message: `Invalid test-receipt-integrity input: ${e.message}`,
  }));
};

export const decodeTestReceiptIntegrityInputJson = (
  raw: string
): Result.Result<Inp, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeTestReceiptIntegrityInput(parsed.success),
    (e) => e.message
  );
};

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("test-receipt-integrity-malformed-utf16/1", units);
};

export const canonicalHygieneRecord = (h: Sch.TestFileHygieneRecord) =>
  Sch.schOps.canonicalHygieneRecord(h, digestSourceContent);

export const computeTestReceiptIntegrityInputDigest = (input: Inp): H => {
  const box = {
    data: {
      files: kit.sortBy(Arr.map(input.files, canonicalFileEntry), (f) =>
        canonicalJson([f.filePath, canonicalJson(f)])
      ),
    },
  };
  return Ev.digestInputWithFiles(input, box.data.files, digestSourceContent);
};

export const computeTestReceiptIntegritySourcesDigest = (
  sources: ReadonlyArray<Src>
): H => Ev.computeSourcesDigestHelper(sources, digestSourceContent);

export const buildVerdict = (body: Sch.VerdictBody): Vrd => {
  const sorted = kit.sortBy(body.violations, Sch.findingSortKey);
  const capped =
    sorted.length > MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS
      ? sorted.slice(0, MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS)
      : sorted;
  const accepted = capped.length === 0;
  return Sch.schOps.sealReceiptVerdict(body, accepted, capped);
};

export const refuseTestReceiptIntegrity = (message: string): Vrd =>
  buildVerdict(Ev.makeRefuseBody(message));
