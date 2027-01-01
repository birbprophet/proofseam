import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const MAX_FAILING_TEST_LINE_CHARS = 240;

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

export const byFailingItem: Order.Order<FailingTestItem> = Order.mapInput(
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

export const scanFailingTestLines = (
  output: string
): {
  readonly found: ReadonlyArray<FailingTestItem>;
  readonly explicitFailedCount: number | undefined;
} => {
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
  return { found, explicitFailedCount };
};
