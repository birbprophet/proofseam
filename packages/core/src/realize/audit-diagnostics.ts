import { Buffer } from "node:buffer";

import * as A from "effect/Array";
import * as Fn from "effect/Function";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { decodeStrictUtf8 } from "../strict-utf8.ts";

export const MIN_AUDIT_TIMEOUT_MS = 1;
export const DEFAULT_AUDIT_TIMEOUT_MS = 60_000;
export const MAX_AUDIT_TIMEOUT_MS = 3_600_000;
export const DEFAULT_DIAGNOSTIC_HEAD_BYTES = 512;
export const DEFAULT_DIAGNOSTIC_TAIL_BYTES = 4096;
export const MAX_FAILING_TESTS = 32;
export const MAX_FAILING_TEST_LINE_CHARS = 240;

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

export const FailingTestFramework = S.Literals([
  "vitest",
  "jest",
  "cargo",
  "lean",
  "tap",
  "generic",
]);
export type FailingTestFramework = typeof FailingTestFramework.Type;

export const FailingTestItem = S.Struct({
  framework: FailingTestFramework,
  name: S.String,
  headline: S.String,
});
export type FailingTestItem = typeof FailingTestItem.Type;

export const FailingTestSummary = S.Struct({
  failedCount: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  totalDetected: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  truncated: S.Boolean,
  items: S.Array(FailingTestItem),
});
export type FailingTestSummary = typeof FailingTestSummary.Type;

const capLine = (raw: string): string => {
  const clean = Str.trim(Str.replaceAll("\r", "")(raw));
  if (clean.length <= MAX_FAILING_TEST_LINE_CHARS) return clean;
  let end = MAX_FAILING_TEST_LINE_CHARS - 3;
  const code =
    end > 0 ? O.getOrElse(Str.charCodeAt(end - 1)(clean), () => 0) : 0;
  if (Num.between({ minimum: 0xd800, maximum: 0xdbff })(code)) end -= 1;
  return `${Str.slice(0, end)(clean)}...`;
};

const stripAnsi = (raw: string): string => {
  let out = "";
  let i = 0;
  while (i < raw.length) {
    const firstCode = O.getOrElse(Str.charCodeAt(i)(raw), () => -1);
    if (firstCode === 0x1b && raw[i + 1] === "[") {
      i += 2;
      while (i < raw.length) {
        const c = O.getOrElse(Str.charCodeAt(i)(raw), () => 0);
        i += 1;
        if (Num.between({ minimum: 0x40, maximum: 0x7e })(c)) break;
      }
      continue;
    }
    out += raw[i] ?? "";
    i += 1;
  }
  return out;
};

const byFailingItem: Order.Order<FailingTestItem> = Order.mapInput(
  Order.String,
  (item: FailingTestItem) => `${item.framework}\0${item.name}\0${item.headline}`
);

const parseNonNegInt = (s: string | undefined): number | undefined => {
  if (s === undefined || !/^\d+$/u.test(s)) return undefined;
  const n = Number(s);
  return Number.isSafeInteger(n) && n >= 0 ? n : undefined;
};

const VITEST_SUITE_RE = /^FAIL\s+(.+)$/u;
const VITEST_CASE_RE = /^(?:×|✕|❯)\s+(.+)$/u;
const JEST_CASE_RE = /^●\s+(.+)$/u;
const VITEST_COUNT_RE = /^Tests\s+(\d+)\s+failed\b/u;
const VITEST_FILES_COUNT_RE = /^Test Files\s+(\d+)\s+failed\b/u;
const CARGO_TEST_RE = /^test\s+(\S+)\s+\.\.\.\s+FAILED$/u;
const CARGO_COUNT_RE =
  /^test result:\s+FAILED\.\s+\d+\s+passed;\s+(\d+)\s+failed\b/u;
const CARGO_ERR_RE = /^(error(?:\[E\d+\])?:\s+.+)$/u;
const CARGO_PANIC_RE = /^thread\s+'([^']+)'\s+panicked at\s+(.+)$/u;
const LEAN_PREFIX_ERR_RE = /^error:\s+([^\s:]+\.lean:\d+:\d+):\s+(.+)$/u;
const LEAN_ERR_RE = /^([^\s:][^:]*:\d+:\d+):\s+error:\s+(.+)$/u;
const TAP_FAIL_RE = /^not ok(?:\s+\d+)?\s*(?:-\s*)?(.*)$/u;
const GENERIC_ERR_RE =
  /^(AssertionError|TypeError|ReferenceError|RangeError|SyntaxError|Error):\s+(.+)$/u;

export const extractFailingTests: {
  (maxItems: number): (output: string) => FailingTestSummary;
  (output: string, maxItems: number): FailingTestSummary;
} = Fn.dual(2, (output: string, maxItems: number): FailingTestSummary => {
  const cap = Math.max(0, Math.floor(maxItems));
  const rawLines = Str.split("\n")(stripAnsi(output));
  const primary: Array<FailingTestItem> = [];
  const suiteHeaders: Array<FailingTestItem> = [];
  const genericErrs: Array<FailingTestItem> = [];
  const seen = new Set<string>();
  let hasNamedCase = false;
  let explicitFailedCount: number | undefined;
  let inCargoFailures = false;

  const pushTo = (target: Array<FailingTestItem>, item: FailingTestItem) => {
    const normalized: FailingTestItem = {
      framework: item.framework,
      name: capLine(item.name),
      headline: capLine(item.headline),
    };
    const key = `${normalized.framework}\0${normalized.name}\0${normalized.headline}`;
    if (seen.has(key)) return;
    seen.add(key);
    target.push(normalized);
  };
  const push = (item: FailingTestItem) => pushTo(primary, item);

  for (const rawLine of rawLines) {
    const line = capLine(rawLine);
    if (line === "") {
      if (inCargoFailures) inCargoFailures = false;
      continue;
    }
    if (line === "failures:") {
      inCargoFailures = true;
      continue;
    }
    const cargoCount = CARGO_COUNT_RE.exec(line);
    if (cargoCount !== null) {
      inCargoFailures = false;
      const n = parseNonNegInt(cargoCount[1]);
      if (n !== undefined)
        explicitFailedCount = Math.max(explicitFailedCount ?? 0, n);
      continue;
    }
    const vitestCount = VITEST_COUNT_RE.exec(line);
    if (vitestCount !== null) {
      const n = parseNonNegInt(vitestCount[1]);
      if (n !== undefined)
        explicitFailedCount = Math.max(explicitFailedCount ?? 0, n);
      continue;
    }
    const vitestFiles = VITEST_FILES_COUNT_RE.exec(line);
    if (vitestFiles !== null) {
      const n = parseNonNegInt(vitestFiles[1]);
      if (n !== undefined && explicitFailedCount === undefined)
        explicitFailedCount = n;
      continue;
    }
    const cargoTest = CARGO_TEST_RE.exec(line);
    if (cargoTest !== null) {
      hasNamedCase = true;
      const name = cargoTest[1] ?? "";
      push({ framework: "cargo", name, headline: line });
      continue;
    }
    if (inCargoFailures) {
      const trimmed = Str.trim(rawLine);
      if (
        !Str.startsWith("----")(trimmed) &&
        Str.startsWith("    ")(rawLine) &&
        !Str.includes(" ")(trimmed)
      ) {
        hasNamedCase = true;
        push({
          framework: "cargo",
          name: trimmed,
          headline: `test ${trimmed} ... FAILED`,
        });
        continue;
      }
      if (Str.startsWith("----")(trimmed)) continue;
    }
    const cargoPanic = CARGO_PANIC_RE.exec(line);
    if (cargoPanic !== null) {
      push({
        framework: "cargo",
        name: cargoPanic[1] ?? "unknown",
        headline: line,
      });
      continue;
    }
    const leanPrefixErr = LEAN_PREFIX_ERR_RE.exec(line);
    if (leanPrefixErr !== null) {
      push({
        framework: "lean",
        name: leanPrefixErr[1] ?? "lean",
        headline: leanPrefixErr[2] ?? line,
      });
      continue;
    }
    const leanErr = LEAN_ERR_RE.exec(line);
    if (leanErr !== null) {
      push({
        framework: "lean",
        name: leanErr[1] ?? "lean",
        headline: leanErr[2] ?? line,
      });
      continue;
    }
    const cargoErr = CARGO_ERR_RE.exec(line);
    if (cargoErr !== null) {
      const closeBracket = O.getOrElse(Str.indexOf("]")(line), () => -1);
      push({
        framework: "cargo",
        name:
          Str.startsWith("error[")(line) && closeBracket >= 0
            ? Str.slice(0, closeBracket + 1)(line)
            : "error",
        headline: cargoErr[1] ?? line,
      });
      continue;
    }
    const tapFail = TAP_FAIL_RE.exec(line);
    if (tapFail !== null) {
      hasNamedCase = true;
      const name = tapFail[1] && tapFail[1] !== "" ? tapFail[1] : line;
      push({ framework: "tap", name, headline: line });
      continue;
    }
    const vitestSuite = VITEST_SUITE_RE.exec(line);
    if (vitestSuite !== null) {
      pushTo(suiteHeaders, {
        framework: "vitest",
        name: vitestSuite[1] ?? line,
        headline: line,
      });
      continue;
    }
    const vitestCase = VITEST_CASE_RE.exec(line);
    if (vitestCase !== null) {
      hasNamedCase = true;
      push({
        framework: "vitest",
        name: vitestCase[1] ?? line,
        headline: line,
      });
      continue;
    }
    const jestCase = JEST_CASE_RE.exec(line);
    if (jestCase !== null) {
      hasNamedCase = true;
      push({
        framework: "jest",
        name: jestCase[1] ?? line,
        headline: line,
      });
      continue;
    }
    const genericErr = GENERIC_ERR_RE.exec(line);
    if (genericErr !== null) {
      pushTo(genericErrs, {
        framework: "generic",
        name: genericErr[1] ?? "Error",
        headline: line,
      });
    }
  }

  const found = hasNamedCase
    ? primary
    : [...primary, ...suiteHeaders, ...genericErrs];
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
