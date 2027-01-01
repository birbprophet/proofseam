import { Buffer } from "node:buffer";

import * as A from "effect/Array";
import * as Fn from "effect/Function";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { decodeStrictUtf8 } from "../strict-utf8.ts";
import {
  byFailingItem,
  FailingTestFramework,
  FailingTestItem,
  FailingTestSummary,
  MAX_FAILING_TEST_LINE_CHARS,
  scanFailingTestLines,
} from "./audit-diagnostics-parse.ts";

export {
  FailingTestFramework,
  FailingTestItem,
  FailingTestSummary,
  MAX_FAILING_TEST_LINE_CHARS,
};

export const MIN_AUDIT_TIMEOUT_MS = 1;
export const DEFAULT_AUDIT_TIMEOUT_MS = 60_000;
export const MAX_AUDIT_TIMEOUT_MS = 3_600_000;
export const DEFAULT_DIAGNOSTIC_HEAD_BYTES = 512;
export const DEFAULT_DIAGNOSTIC_TAIL_BYTES = 4096;
export const MAX_FAILING_TESTS = 32;

const POS_INT = /^[1-9]\d*$/u;

const validateWithLabel = (
  value: number,
  label = "--audit-timeout-ms"
): Res.Result<number, string> => {
  if (
    typeof value !== "number" ||
    !Number.isFinite(value) ||
    !Number.isSafeInteger(value) ||
    value < MIN_AUDIT_TIMEOUT_MS ||
    value > MAX_AUDIT_TIMEOUT_MS
  )
    return Res.fail(
      `Invalid ${label}: expected safe integer in ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${String(value)}`
    );
  return Res.succeed(value);
};

export const validateAuditTimeoutMs = (
  value: number
): Res.Result<number, string> => validateWithLabel(value, "--audit-timeout-ms");

export const parseAuditTimeoutMs = (
  raw: string | undefined
): Res.Result<number | undefined, string> => {
  if (raw === undefined) return Res.succeed(undefined);
  if (!POS_INT.test(raw))
    return Res.fail(
      `Invalid --audit-timeout-ms: expected positive integer in ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${raw}`
    );
  const n = Number(raw);
  return validateWithLabel(n, "--audit-timeout-ms");
};

export const extractUniqueAuditTimeoutFlag = (
  args: ReadonlyArray<string>
): Res.Result<number | undefined, string> => {
  const flag = "--audit-timeout-ms";
  let found: string | undefined;
  let count = 0;
  for (let i = 0; i < args.length; i += 1) {
    const a = args[i] ?? "";
    if (a === "--") break;
    if (a === flag) {
      count += 1;
      const next = args[i + 1];
      if (next === undefined || next === "" || Str.startsWith("--")(next))
        return Res.fail(`Missing value: ${flag}`);
      found = next;
      i += 1;
    } else if (Str.startsWith(`${flag}=`)(a)) {
      count += 1;
      const val = Str.slice(flag.length + 1)(a);
      if (val === "") return Res.fail(`Missing value: ${flag}`);
      found = val;
    }
    if (count > 1) return Res.fail(`Duplicate flag: ${flag}`);
  }
  return parseAuditTimeoutMs(found);
};

export const TruncatedDiagnostic = S.Struct({
  text: S.String,
  truncated: S.Boolean,
  totalBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  keptBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  truncatedBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  headBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  tailBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
});
export type TruncatedDiagnostic = typeof TruncatedDiagnostic.Type;

export interface TruncateDiagnosticOptions {
  readonly headBytes?: number | undefined;
  readonly tailBytes?: number | undefined;
}

const isUtf8Continuation = (b: number): boolean => (b & 0xc0) === 0x80;

const sliceUtf8Prefix = (buf: Buffer, maxBytes: number): Buffer => {
  if (maxBytes <= 0) return Buffer.alloc(0);
  if (maxBytes >= buf.byteLength) return buf;
  let end = maxBytes;
  while (end > 0 && isUtf8Continuation(buf[end] ?? 0)) end -= 1;
  return buf.subarray(0, end);
};

const sliceUtf8Suffix = (buf: Buffer, maxBytes: number): Buffer => {
  if (maxBytes <= 0) return Buffer.alloc(0);
  if (maxBytes >= buf.byteLength) return buf;
  let start = buf.byteLength - maxBytes;
  while (start < buf.byteLength && isUtf8Continuation(buf[start] ?? 0))
    start += 1;
  return start >= buf.byteLength ? Buffer.alloc(0) : buf.subarray(start);
};

const clampBudget = (v: number | undefined, fallback: number): number => {
  if (v === undefined || !Number.isFinite(v)) return fallback;
  return Math.max(0, Math.floor(v));
};

const formatTruncatedMarker = (bytes: number): string =>
  `[... truncated ${String(bytes)} bytes ...]`;

export const truncateDiagnosticTail: {
  (options: TruncateDiagnosticOptions): (text: string) => TruncatedDiagnostic;
  (text: string, options: TruncateDiagnosticOptions): TruncatedDiagnostic;
} = Fn.dual(
  2,
  (text: string, options: TruncateDiagnosticOptions): TruncatedDiagnostic => {
    const headCap = clampBudget(
      options.headBytes,
      DEFAULT_DIAGNOSTIC_HEAD_BYTES
    );
    const tailCap = clampBudget(
      options.tailBytes,
      DEFAULT_DIAGNOSTIC_TAIL_BYTES
    );
    const buf = Buffer.from(text, "utf8");
    const totalBytes = buf.byteLength;
    const maxBytes = headCap + tailCap;
    if (maxBytes <= 0)
      return {
        text: "",
        truncated: totalBytes > 0,
        totalBytes,
        keptBytes: 0,
        truncatedBytes: totalBytes,
        headBytes: 0,
        tailBytes: 0,
      };
    if (totalBytes <= maxBytes)
      return {
        text,
        truncated: false,
        totalBytes,
        keptBytes: totalBytes,
        truncatedBytes: 0,
        headBytes: totalBytes,
        tailBytes: 0,
      };
    const reserveMarker = formatTruncatedMarker(totalBytes);
    const markerBytes = Buffer.byteLength(reserveMarker, "utf8");
    if (markerBytes > maxBytes) {
      const headBuf = sliceUtf8Prefix(buf, headCap);
      const tailBuf = sliceUtf8Suffix(
        buf.subarray(headBuf.byteLength),
        tailCap
      );
      const keptBytes = headBuf.byteLength + tailBuf.byteLength;
      const truncatedBytes = Math.max(0, totalBytes - keptBytes);
      const headText = decodeStrictUtf8(headBuf);
      const tailText = decodeStrictUtf8(tailBuf);
      return {
        text: `${headText}${tailText}`,
        truncated: truncatedBytes > 0,
        totalBytes,
        keptBytes,
        truncatedBytes,
        headBytes: headBuf.byteLength,
        tailBytes: tailBuf.byteLength,
      };
    }
    let effHeadCap = 0;
    let effTailCap = 0;
    if (headCap === 0) {
      const avail = maxBytes - markerBytes - 1;
      effTailCap = avail > 0 ? Math.min(tailCap, avail) : 0;
    } else if (tailCap === 0) {
      const avail = maxBytes - markerBytes - 1;
      effHeadCap = avail > 0 ? Math.min(headCap, avail) : 0;
    } else {
      const availBoth = maxBytes - markerBytes - 2;
      if (availBoth >= 2) {
        effTailCap = Math.min(tailCap, availBoth - 1);
        effHeadCap = Math.min(headCap, availBoth - effTailCap);
      } else {
        const availOne = maxBytes - markerBytes - 1;
        effTailCap = availOne > 0 ? Math.min(tailCap, availOne) : 0;
      }
    }
    const headBuf = sliceUtf8Prefix(buf, effHeadCap);
    const tailBuf = sliceUtf8Suffix(
      buf.subarray(headBuf.byteLength),
      effTailCap
    );
    const keptBytes = headBuf.byteLength + tailBuf.byteLength;
    const truncatedBytes = Math.max(0, totalBytes - keptBytes);
    if (truncatedBytes === 0)
      return {
        text,
        truncated: false,
        totalBytes,
        keptBytes: totalBytes,
        truncatedBytes: 0,
        headBytes: totalBytes,
        tailBytes: 0,
      };
    const marker = formatTruncatedMarker(truncatedBytes);
    const headText = decodeStrictUtf8(headBuf);
    const tailText = decodeStrictUtf8(tailBuf);
    let combined = marker;
    if (headText.length > 0 && tailText.length > 0)
      combined = `${headText}\n${marker}\n${tailText}`;
    else if (headText.length > 0) combined = `${headText}\n${marker}`;
    else if (tailText.length > 0) combined = `${marker}\n${tailText}`;
    return {
      text: combined,
      truncated: true,
      totalBytes,
      keptBytes,
      truncatedBytes,
      headBytes: headBuf.byteLength,
      tailBytes: tailBuf.byteLength,
    };
  }
);

export const extractFailingTests: {
  (maxItems: number): (output: string) => FailingTestSummary;
  (output: string, maxItems: number): FailingTestSummary;
} = Fn.dual(2, (output: string, maxItems: number): FailingTestSummary => {
  const cap = Math.max(0, Math.floor(maxItems));
  const { found, explicitFailedCount } = scanFailingTestLines(output);
  const sorted = A.sort(found, byFailingItem);
  const kept = A.take(sorted, cap);
  return {
    failedCount: explicitFailedCount ?? sorted.length,
    totalDetected: sorted.length,
    truncated: sorted.length > cap,
    items: kept,
  };
});

export interface DiagnosticEnvelope {
  readonly diagnostic: TruncatedDiagnostic;
  readonly errorTail: string;
  readonly failingTests: FailingTestSummary;
}

export const buildDiagnosticEnvelope = (input: {
  readonly stdout?: string | undefined;
  readonly stderr?: string | undefined;
  readonly headBytes?: number | undefined;
  readonly tailBytes?: number | undefined;
  readonly maxFailingTests?: number | undefined;
}): DiagnosticEnvelope => {
  const stdout = input.stdout ?? "";
  const stderr = input.stderr ?? "";
  const headCap = clampBudget(input.headBytes, DEFAULT_DIAGNOSTIC_HEAD_BYTES);
  const tailCap = clampBudget(input.tailBytes, DEFAULT_DIAGNOSTIC_TAIL_BYTES);
  const totalBudget = headCap + tailCap;
  let combined = stdout;
  if (stderr !== "" && stdout !== "") combined = `${stderr}\n${stdout}`;
  else if (stderr !== "") combined = stderr;
  const errBytes = Buffer.byteLength(stderr, "utf8");
  const outBytes = Buffer.byteLength(stdout, "utf8");
  const totalRawBytes = errBytes + outBytes;
  const diagnostic: TruncatedDiagnostic = (() => {
    if (totalBudget <= 0)
      return {
        text: "",
        truncated: totalRawBytes > 0,
        totalBytes: totalRawBytes,
        keptBytes: 0,
        truncatedBytes: totalRawBytes,
        headBytes: 0,
        tailBytes: 0,
      };
    if (stderr === "" || stdout === "")
      return truncateDiagnosticTail(combined, {
        headBytes: headCap,
        tailBytes: tailCap,
      });
    const errLabel = "stderr:\n";
    const outLabel = "\nstdout:\n";
    const errLabelBytes = Buffer.byteLength(errLabel, "utf8");
    const outLabelBytes = Buffer.byteLength(outLabel, "utf8");
    const labelsBytes = errLabelBytes + outLabelBytes;
    if (labelsBytes + totalRawBytes <= totalBudget)
      return {
        text: `${errLabel}${stderr}${outLabel}${stdout}`,
        truncated: false,
        totalBytes: totalRawBytes,
        keptBytes: totalRawBytes,
        truncatedBytes: 0,
        headBytes: errBytes,
        tailBytes: outBytes,
      };
    if (labelsBytes < totalBudget) {
      const contentBudget = totalBudget - labelsBytes;
      const outShare =
        errBytes <= contentBudget
          ? contentBudget - errBytes
          : Math.min(outBytes, Math.floor(contentBudget / 3));
      const errShare = Math.min(errBytes, contentBudget - outShare);
      const effOutShare = Math.min(outBytes, contentBudget - errShare);
      if (effOutShare > 0 && errShare > 0) {
        const sHead = Math.min(headCap, Math.floor(errShare / 2));
        const sTail = errShare - sHead;
        const stderrDiag = truncateDiagnosticTail(stderr, {
          headBytes: sHead,
          tailBytes: sTail,
        });
        const stdoutDiag = truncateDiagnosticTail(stdout, {
          headBytes: 0,
          tailBytes: effOutShare,
        });
        const keptBytes = stderrDiag.keptBytes + stdoutDiag.keptBytes;
        return {
          text: `${errLabel}${stderrDiag.text}${outLabel}${stdoutDiag.text}`,
          truncated:
            stderrDiag.truncated ||
            stdoutDiag.truncated ||
            keptBytes < totalRawBytes,
          totalBytes: totalRawBytes,
          keptBytes,
          truncatedBytes: Math.max(0, totalRawBytes - keptBytes),
          headBytes: stderrDiag.headBytes + stdoutDiag.headBytes,
          tailBytes: stderrDiag.tailBytes + stdoutDiag.tailBytes,
        };
      }
    }
    if (errLabelBytes < totalBudget) {
      const errBudget = totalBudget - errLabelBytes;
      const sHead = Math.min(headCap, Math.floor(errBudget / 2));
      const sTail = errBudget - sHead;
      const stderrDiag = truncateDiagnosticTail(stderr, {
        headBytes: sHead,
        tailBytes: sTail,
      });
      const keptBytes = stderrDiag.keptBytes;
      return {
        text: `${errLabel}${stderrDiag.text}`,
        truncated: true,
        totalBytes: totalRawBytes,
        keptBytes,
        truncatedBytes: Math.max(0, totalRawBytes - keptBytes),
        headBytes: stderrDiag.headBytes,
        tailBytes: stderrDiag.tailBytes,
      };
    }
    const errOnly = truncateDiagnosticTail(stderr, {
      headBytes: 0,
      tailBytes: totalBudget,
    });
    const keptBytes = errOnly.keptBytes;
    return {
      text: errOnly.text,
      truncated: true,
      totalBytes: totalRawBytes,
      keptBytes,
      truncatedBytes: Math.max(0, totalRawBytes - keptBytes),
      headBytes: errOnly.headBytes,
      tailBytes: errOnly.tailBytes,
    };
  })();
  const tailSource = stderr !== "" ? stderr : stdout;
  const errorTail =
    totalBudget <= 0
      ? ""
      : truncateDiagnosticTail(tailSource, {
          headBytes: 0,
          tailBytes: tailCap,
        }).text;
  const failingTests = extractFailingTests(
    combined,
    input.maxFailingTests ?? MAX_FAILING_TESTS
  );
  return { diagnostic, errorTail, failingTests };
};
