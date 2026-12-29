import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

export const MAX_TCB_MANIFEST_BYTES = 1_048_576;
export const MAX_TCB_FILE_BYTES = 1_048_576;

const LANGUAGES = ["lean", "rust", "ts"] as const;
export type TcbLanguage = (typeof LANGUAGES)[number];

export const MARKERS = [
  "unsafe",
  "partial",
  "axiom",
  "opaque",
  "@[extern]",
  "@[implemented_by]",
  "enableInitializersExecution",
  "trustCompiler",
  "native_decide",
  "sorry",
  "admit",
] as const;
export type TcbMarker = (typeof MARKERS)[number];

type TcbMarkerCounts = Readonly<Partial<Record<TcbMarker, number>>>;

export type TcbManifestEntry = Readonly<{
  path: string;
  language: TcbLanguage;
  maxLines: number;
  markers: TcbMarkerCounts;
  embeddedLanguage?: "lean";
}>;

export type TcbManifest = Readonly<{
  version: 1;
  files: ReadonlyArray<TcbManifestEntry>;
}>;

const LANGUAGE_SET: ReadonlySet<string> = new Set(LANGUAGES);
const MARKER_SET: ReadonlySet<string> = new Set(MARKERS);
const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
const ROOT_KEYS: ReadonlySet<string> = new Set(["version", "files"]);
const ENTRY_KEYS: ReadonlySet<string> = new Set([
  "path",
  "language",
  "maxLines",
  "markers",
  "embeddedLanguage",
]);
const EXT_BY_LANGUAGE: Readonly<Record<TcbLanguage, string>> = {
  lean: ".lean",
  rust: ".rs",
  ts: ".ts",
};
const PLAIN_NON_NEG_INT = /^(?:0|[1-9][0-9]*)$/u;
const WINDOWS_DRIVE_PREFIX = /^[A-Za-z]:/u;

const findControlCharIndex = (raw: string): number | undefined => {
  for (let i = 0; i < raw.length; i += 1) {
    const code = Option.getOrUndefined(Str.charCodeAt(i)(raw));
    if (
      code !== undefined &&
      (code <= 0x1f || Num.between(code, { minimum: 0x7f, maximum: 0x9f }))
    ) {
      return i;
    }
  }
  return undefined;
};

const makeNullMarkerMap = (): Partial<Record<TcbMarker, number>> => {
  const map: Partial<Record<TcbMarker, number>> = {};
  Object.setPrototypeOf(map, null);
  return map;
};

type JsonNumberNode = {
  readonly kind: "number";
  readonly raw: string;
  readonly value: number;
};
type JsonObjectNode = {
  readonly kind: "object";
  readonly entries: ReadonlyArray<readonly [string, JsonValue]>;
};
type JsonArrayNode = {
  readonly kind: "array";
  readonly items: ReadonlyArray<JsonValue>;
};
type JsonValue =
  | null
  | boolean
  | string
  | JsonNumberNode
  | JsonArrayNode
  | JsonObjectNode;

const isJsonNumber = (value: JsonValue | undefined): value is JsonNumberNode =>
  typeof value === "object" && value !== null && value.kind === "number";

const isJsonObject = (value: JsonValue | undefined): value is JsonObjectNode =>
  typeof value === "object" && value !== null && value.kind === "object";

const isJsonArray = (value: JsonValue | undefined): value is JsonArrayNode =>
  typeof value === "object" && value !== null && value.kind === "array";

const isWhitespace = (code: number | undefined): boolean =>
  code === 0x20 || code === 0x09 || code === 0x0a || code === 0x0d;

const isDigit = (ch: string | undefined): boolean =>
  ch !== undefined && ch >= "0" && ch <= "9";

const isNonZeroDigit = (ch: string | undefined): boolean =>
  ch !== undefined && ch >= "1" && ch <= "9";

const parseStrictJson = (input: string): Result.Result<JsonValue, string> => {
  let pos = 0;
  const len = input.length;

  const charAt = (index: number): string | undefined => input[index];
  const codeAt = (index: number): number | undefined =>
    Option.getOrUndefined(Str.charCodeAt(index)(input));

  const skipWs = (): void => {
    while (pos < len && isWhitespace(codeAt(pos))) {
      pos += 1;
    }
  };

  const fail = (message: string): never => {
    throw new Error(`${message} at offset ${String(pos)}`);
  };

  const parseHex4 = (): number => {
    const slice = Str.slice(input, pos, pos + 4);
    if (!/^[0-9a-fA-F]{4}$/u.test(slice)) {
      fail("invalid unicode escape");
    }
    pos += 4;
    return Number.parseInt(slice, 16);
  };

  const parseString = (): string => {
    if (charAt(pos) !== '"') {
      fail("expected string");
    }
    pos += 1;
    let out = "";
    while (pos < len) {
      const code = codeAt(pos);
      if (code === 0x22) {
        pos += 1;
        return out;
      }
      if (code === undefined || code < 0x20) {
        fail("unescaped control character in string");
      }
      if (code === 0x5c) {
        pos += 1;
        const esc = charAt(pos);
        if (esc === undefined) {
          return fail("unterminated escape sequence");
        }
        pos += 1;
        switch (esc) {
          case '"':
          case "\\":
          case "/":
            out += esc;
            break;
          case "b":
            out += "\b";
            break;
          case "f":
            out += "\f";
            break;
          case "n":
            out += "\n";
            break;
          case "r":
            out += "\r";
            break;
          case "t":
            out += "\t";
            break;
          case "u": {
            const codeUnit = parseHex4();
            out += String.fromCharCode(codeUnit);
            break;
          }
          default:
            fail(`invalid escape \\${esc}`);
        }
        continue;
      }
      out += charAt(pos) ?? "";
      pos += 1;
    }
    return fail("unterminated string");
  };

  const parseNumber = (): JsonNumberNode => {
    const start = pos;
    if (charAt(pos) === "-") {
      pos += 1;
    }
    if (charAt(pos) === "0") {
      pos += 1;
    } else if (isNonZeroDigit(charAt(pos))) {
      while (isDigit(charAt(pos))) {
        pos += 1;
      }
    } else {
      fail("invalid number");
    }
    if (charAt(pos) === ".") {
      pos += 1;
      if (!isDigit(charAt(pos))) {
        fail("invalid fraction in number");
      }
      while (isDigit(charAt(pos))) {
        pos += 1;
      }
    }
    const exp = charAt(pos);
    if (exp === "e" || exp === "E") {
      pos += 1;
      const sign = charAt(pos);
      if (sign === "+" || sign === "-") {
        pos += 1;
      }
      if (!isDigit(charAt(pos))) {
        fail("invalid exponent in number");
      }
      while (isDigit(charAt(pos))) {
        pos += 1;
      }
    }
    const raw = Str.slice(input, start, pos);
    const num = Number(raw);
    if (!Number.isFinite(num)) {
      fail("non-finite number");
    }
    return { kind: "number", raw, value: num };
  };

  const parseLiteral = (text: string, value: null | boolean): JsonValue => {
    if (!Str.startsWith(input, text, pos)) {
      fail(`expected ${text}`);
    }
    pos += text.length;
    return value;
  };

  const parseArray = (): JsonArrayNode => {
    pos += 1;
    skipWs();
    const items: Array<JsonValue> = [];
    if (charAt(pos) === "]") {
      pos += 1;
      return { kind: "array", items };
    }
    let reading = true;
    while (reading) {
      skipWs();
      items.push(parseValue());
      skipWs();
      const sep = charAt(pos);
      if (sep === ",") {
        pos += 1;
      } else if (sep === "]") {
        pos += 1;
        reading = false;
      } else {
        fail("expected ',' or ']'");
      }
    }
    return { kind: "array", items };
  };

  const parseObject = (): JsonObjectNode => {
    pos += 1;
    skipWs();
    const seen = new Set<string>();
    const entries: Array<readonly [string, JsonValue]> = [];
    if (charAt(pos) === "}") {
      pos += 1;
      return { kind: "object", entries };
    }
    let reading = true;
    while (reading) {
      skipWs();
      const key = parseString();
      if (FORBIDDEN_KEYS.has(key)) {
        fail(`forbidden key '${key}'`);
      }
      if (seen.has(key)) {
        fail(`duplicate key '${key}'`);
      }
      seen.add(key);
      skipWs();
      if (charAt(pos) !== ":") {
        fail("expected ':'");
      }
      pos += 1;
      skipWs();
      const value = parseValue();
      entries.push([key, value]);
      skipWs();
      const sep = charAt(pos);
      if (sep === ",") {
        pos += 1;
      } else if (sep === "}") {
        pos += 1;
        reading = false;
      } else {
        fail("expected ',' or '}'");
      }
    }
    return { kind: "object", entries };
  };

  const parseValue = (): JsonValue => {
    skipWs();
    const ch = charAt(pos);
    if (ch === undefined) {
      return fail("unexpected end of JSON");
    }
    if (ch === "{") return parseObject();
    if (ch === "[") return parseArray();
    if (ch === '"') return parseString();
    if (ch === "t") return parseLiteral("true", true);
    if (ch === "f") return parseLiteral("false", false);
    if (ch === "n") return parseLiteral("null", null);
    if (ch === "-" || isDigit(ch)) return parseNumber();
    return fail(`unexpected token '${ch}'`);
  };

  return Result.try({
    try: () => {
      const value = parseValue();
      skipWs();
      if (pos !== len) {
        fail("trailing content");
      }
      return value;
    },
    catch: (error) => (error instanceof Error ? error.message : String(error)),
  });
};

export const validateRepoPath = (
  raw: string
): Result.Result<string, string> => {
  if (raw.length === 0) {
    return Result.fail("path must be non-empty");
  }
  const controlIdx = findControlCharIndex(raw);
  if (controlIdx !== undefined) {
    return Result.fail(
      `path contains control character at index ${String(controlIdx)}`
    );
  }
  if (WINDOWS_DRIVE_PREFIX.test(raw)) {
    return Result.fail(`path must not have a Windows drive prefix: ${raw}`);
  }
  if (Str.includes(raw, "\\")) {
    return Result.fail(`path must use POSIX '/' separators: ${raw}`);
  }
  if (Str.startsWith(raw, "/")) {
    return Result.fail(`path must be relative: ${raw}`);
  }
  if (Str.endsWith(raw, "/")) {
    return Result.fail(`path must not end with '/': ${raw}`);
  }
  const segments = Str.split("/")(raw);
  for (const segment of segments) {
    if (segment === "") {
      return Result.fail(`path contains empty segment: ${raw}`);
    }
    if (segment === "." || segment === "..") {
      return Result.fail(
        `path traversal segment '${segment}' rejected: ${raw}`
      );
    }
  }
  return Result.succeed(raw);
};

const toMap = (
  entries: ReadonlyArray<readonly [string, JsonValue]>
): ReadonlyMap<string, JsonValue> => new Map(entries);

const checkExactKeys = (
  entries: ReadonlyArray<readonly [string, JsonValue]>,
  allowed: ReadonlySet<string>,
  context: string
): ReadonlyArray<string> => {
  const problems: Array<string> = [];
  for (const [key] of entries) {
    if (!allowed.has(key)) {
      problems.push(`${context}: unexpected property '${key}'`);
    }
  }
  return problems;
};

const isNonNegativeDecimalInt = (
  value: JsonValue | undefined
): value is JsonNumberNode =>
  isJsonNumber(value) &&
  PLAIN_NON_NEG_INT.test(value.raw) &&
  Number.isSafeInteger(value.value) &&
  value.value >= 0 &&
  !Object.is(value.value, -0);

const isTcbLanguage = (value: string): value is TcbLanguage =>
  LANGUAGE_SET.has(value);

const isTcbMarker = (value: string): value is TcbMarker =>
  MARKER_SET.has(value);

const setMarkerCount = (
  target: Partial<Record<TcbMarker, number>>,
  marker: TcbMarker,
  count: number
): void => {
  Object.defineProperty(target, marker, {
    value: count,
    enumerable: true,
    configurable: true,
    writable: true,
  });
};

export const parseTcbManifest = (
  text: string
): Result.Result<TcbManifest, ReadonlyArray<string>> => {
  if (
    text.length > MAX_TCB_MANIFEST_BYTES ||
    Buffer.byteLength(text, "utf8") > MAX_TCB_MANIFEST_BYTES
  ) {
    return Result.fail([
      `manifest exceeds maximum size of ${String(MAX_TCB_MANIFEST_BYTES)} bytes`,
    ]);
  }
  const parsed = parseStrictJson(text);
  if (Result.isFailure(parsed)) {
    return Result.fail([`manifest JSON invalid: ${parsed.failure}`]);
  }
  const root = parsed.success;
  if (!isJsonObject(root)) {
    return Result.fail(["manifest root must be a JSON object"]);
  }

  const problems: Array<string> = [];
  problems.push(...checkExactKeys(root.entries, ROOT_KEYS, "manifest"));
  const rootMap = toMap(root.entries);

  const version = rootMap.get("version");
  if (!isNonNegativeDecimalInt(version) || version.value !== 1) {
    problems.push("manifest.version must be 1");
  }

  const rawFiles = rootMap.get("files");
  if (!isJsonArray(rawFiles)) {
    problems.push("manifest.files must be an array");
    return Result.fail(Arr.sort(problems, Order.String));
  }
  if (rawFiles.items.length === 0) {
    problems.push("manifest.files must not be empty");
  }

  const seenPaths = new Set<string>();
  const files: Array<TcbManifestEntry> = [];

  for (const rawEntry of rawFiles.items) {
    if (!isJsonObject(rawEntry)) {
      problems.push("manifest entry: entry must be a JSON object");
      continue;
    }
    const entryMap = toMap(rawEntry.entries);

    const rawPath = entryMap.get("path");
    let validPath: string | undefined;
    let pathLabel = "manifest entry";
    if (typeof rawPath !== "string") {
      problems.push("manifest entry: path must be a string");
    } else {
      const checkedPath = validateRepoPath(rawPath);
      if (Result.isFailure(checkedPath)) {
        problems.push(`manifest entry: ${checkedPath.failure}`);
      } else {
        validPath = checkedPath.success;
        pathLabel = `manifest entry ${validPath}`;
        if (seenPaths.has(validPath)) {
          problems.push(`${pathLabel}: duplicate manifest path`);
        } else {
          seenPaths.add(validPath);
        }
      }
    }

    const entryProblems = checkExactKeys(
      rawEntry.entries,
      ENTRY_KEYS,
      pathLabel
    );
    problems.push(...entryProblems);

    const rawLanguage = entryMap.get("language");
    let validLanguage: TcbLanguage | undefined;
    if (typeof rawLanguage !== "string" || !isTcbLanguage(rawLanguage)) {
      problems.push(`${pathLabel}: language must be one of lean, rust, ts`);
    } else {
      validLanguage = rawLanguage;
      if (
        validPath !== undefined &&
        !Str.endsWith(validPath, EXT_BY_LANGUAGE[validLanguage])
      ) {
        problems.push(
          `${pathLabel}: extension does not match language '${validLanguage}'`
        );
      }
    }

    const rawEmbedded = entryMap.get("embeddedLanguage");
    let validEmbedded: "lean" | undefined;
    if (rawEmbedded !== undefined) {
      if (rawEmbedded !== "lean") {
        problems.push(`${pathLabel}: embeddedLanguage must be 'lean'`);
      } else if (validLanguage !== undefined && validLanguage !== "ts") {
        problems.push(
          `${pathLabel}: embeddedLanguage is only valid for language 'ts'`
        );
      } else {
        validEmbedded = "lean";
      }
    }

    const rawMaxLines = entryMap.get("maxLines");
    let validMaxLines: number | undefined;
    if (!isNonNegativeDecimalInt(rawMaxLines)) {
      problems.push(`${pathLabel}: maxLines must be a non-negative integer`);
    } else {
      validMaxLines = rawMaxLines.value;
    }

    const rawMarkers = entryMap.get("markers");
    const markers = makeNullMarkerMap();
    if (!isJsonObject(rawMarkers)) {
      problems.push(`${pathLabel}: markers must be a JSON object`);
    } else {
      for (const [markerKey, markerVal] of rawMarkers.entries) {
        if (!isTcbMarker(markerKey)) {
          problems.push(`${pathLabel}: unknown marker '${markerKey}'`);
          continue;
        }
        if (!isNonNegativeDecimalInt(markerVal)) {
          problems.push(
            `${pathLabel}: marker '${markerKey}' count must be a non-negative integer`
          );
          continue;
        }
        setMarkerCount(markers, markerKey, markerVal.value);
      }
    }

    if (
      validPath !== undefined &&
      validLanguage !== undefined &&
      validMaxLines !== undefined &&
      entryProblems.length === 0
    ) {
      files.push(
        validEmbedded !== undefined
          ? {
              path: validPath,
              language: validLanguage,
              maxLines: validMaxLines,
              markers,
              embeddedLanguage: validEmbedded,
            }
          : {
              path: validPath,
              language: validLanguage,
              maxLines: validMaxLines,
              markers,
            }
      );
    }
  }

  if (problems.length > 0) {
    return Result.fail(Arr.sort(Arr.dedupe(problems), Order.String));
  }

  const byPath: Order.Order<TcbManifestEntry> = Order.mapInput(
    Order.String,
    (entry: TcbManifestEntry) => entry.path
  );
  return Result.succeed({
    version: 1,
    files: Arr.sort(files, byPath),
  });
};
