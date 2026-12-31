import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
  strict,
} from "./text.ts";

export const CACHE_SCOPE_KEY_SCHEMA_VERSION = "cache-scope-key-seam/1" as const;

export const MAX_CACHE_SCOPE_SYMBOL_LENGTH = 512;
export const MAX_CACHE_SCOPE_SOURCE_PATH_LENGTH = 512;
export const MAX_CACHE_SCOPE_SOURCE_CHARS = 262_144;
export const MAX_CACHE_SCOPE_TEMPLATE_LENGTH = 1024;
export const MAX_CACHE_SCOPE_DIMENSIONS = 64;
export const MAX_CACHE_SCOPE_SCOPES = 64;
export const MAX_CACHE_SCOPE_ENTRIES = 128;
export const MAX_CACHE_SCOPE_COMPONENTS = 64;
export const MAX_CACHE_SCOPE_TRANSITIONS = 64;
export const MAX_CACHE_SCOPE_SOURCE_SPECS = 128;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const CacheScopeIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_CACHE_SCOPE_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type CacheScopeIdent = typeof CacheScopeIdent.Type;

export const CacheScopeTemplate = NB.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_CACHE_SCOPE_TEMPLATE_LENGTH ||
      `template length must not exceed ${String(MAX_CACHE_SCOPE_TEMPLATE_LENGTH)} characters`
  )
);
export type CacheScopeTemplate = typeof CacheScopeTemplate.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const CacheScopeRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_CACHE_SCOPE_SOURCE_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type CacheScopeRepoPath = typeof CacheScopeRepoPath.Type;

export const CacheScopeTargetKind = Lit(["ts", "rust", "solana", "wasm"]);
export type CacheScopeTargetKind = typeof CacheScopeTargetKind.Type;

export const CacheScopeEntryKind = Lit(["cache-key", "dedup-fingerprint"]);
export type CacheScopeEntryKind = typeof CacheScopeEntryKind.Type;

export const CacheScopeEncoding = Lit([
  "delimiter",
  "length-prefixed",
  "canonical-json",
  "hash-framed",
  "raw-concat",
]);
export type CacheScopeEncoding = typeof CacheScopeEncoding.Type;

export const CacheScopeBindingKind = Lit(["dynamic", "constant"]);
export type CacheScopeBindingKind = typeof CacheScopeBindingKind.Type;

export const CacheScopeDimensionRole = Lit([
  "scope",
  "severity",
  "sign",
  "entity",
  "other",
]);
export type CacheScopeDimensionRole = typeof CacheScopeDimensionRole.Type;

export const CacheScopeSeverityClass = Lit([
  "surplus",
  "deficit",
  "info",
  "warn",
  "error",
  "critical",
  "positive",
  "negative",
  "neutral",
  "zero",
  "ok",
  "breach",
]);
export type CacheScopeSeverityClass = typeof CacheScopeSeverityClass.Type;

export const CacheScopeSign = Lit(["positive", "negative", "zero"]);
export type CacheScopeSign = typeof CacheScopeSign.Type;

export const CacheScopeDimension = St({
  name: CacheScopeIdent,
  role: CacheScopeDimensionRole,
});
export type CacheScopeDimension = typeof CacheScopeDimension.Type;

export const CacheScopeProfile = St({
  id: CacheScopeIdent,
  requiredDimensions: S.NonEmptyArray(CacheScopeIdent),
});
export type CacheScopeProfile = typeof CacheScopeProfile.Type;

export const CacheKeyComponent = St({
  name: CacheScopeIdent,
  dimension: Opt(CacheScopeIdent),
  binding: CacheScopeBindingKind,
  constantValue: Opt(S.String.check(S.makeFilter((s) => s.isWellFormed()))),
  sourceSymbol: Opt(CacheScopeIdent),
});
export type CacheKeyComponent = typeof CacheKeyComponent.Type;

export const AlertStateTransition = St({
  state: CacheScopeIdent,
  severity: CacheScopeSeverityClass,
  sign: Opt(CacheScopeSign),
});
export type AlertStateTransition = typeof AlertStateTransition.Type;

export const CacheScopeSourceSpec = St({
  path: CacheScopeRepoPath,
  target: CacheScopeTargetKind,
  builderSymbol: Opt(CacheScopeIdent),
  requiredSymbols: Opt(A(CacheScopeIdent)),
  forbiddenLiterals: Opt(A(NB)),
});
export type CacheScopeSourceSpec = typeof CacheScopeSourceSpec.Type;

export const CacheScopeEntry = St({
  id: CacheScopeIdent,
  kind: CacheScopeEntryKind,
  scopeId: CacheScopeIdent,
  encoding: CacheScopeEncoding,
  delimiter: Opt(NB),
  template: Opt(CacheScopeTemplate),
  components: A(CacheKeyComponent),
  stateTransitions: Opt(A(AlertStateTransition)),
  source: Opt(CacheScopeSourceSpec),
});
export type CacheScopeEntry = typeof CacheScopeEntry.Type;

export const CacheScopeKeyInput = St({
  schemaVersion: L(CACHE_SCOPE_KEY_SCHEMA_VERSION),
  seamId: NB,
  dimensions: A(CacheScopeDimension).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CACHE_SCOPE_DIMENSIONS ||
        `dimensions count must not exceed ${String(MAX_CACHE_SCOPE_DIMENSIONS)}`
    )
  ),
  scopes: A(CacheScopeProfile).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CACHE_SCOPE_SCOPES ||
        `scopes count must not exceed ${String(MAX_CACHE_SCOPE_SCOPES)}`
    )
  ),
  entries: A(CacheScopeEntry).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CACHE_SCOPE_ENTRIES ||
        `entries count must not exceed ${String(MAX_CACHE_SCOPE_ENTRIES)}`
    )
  ),
}).check(
  S.makeFilter((inp) => {
    const issues: Array<string> = [];
    for (const entry of inp.entries) {
      if (entry.components.length > MAX_CACHE_SCOPE_COMPONENTS)
        issues.push(
          `entry ${entry.id} exceeds ${String(MAX_CACHE_SCOPE_COMPONENTS)} components`
        );
      if (
        entry.stateTransitions !== undefined &&
        entry.stateTransitions.length > MAX_CACHE_SCOPE_TRANSITIONS
      )
        issues.push(
          `entry ${entry.id} exceeds ${String(MAX_CACHE_SCOPE_TRANSITIONS)} state transitions`
        );
    }
    return issues.length === 0
      ? undefined
      : Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
  })
);
export type CacheScopeKeyInput = typeof CacheScopeKeyInput.Type;

export interface CacheScopeKeySource {
  readonly path: string;
  readonly content: string | null;
}

export const CacheScopeKeyViolationCode = Lit([
  "invalid-input",
  "empty-dimensions",
  "empty-scopes",
  "empty-entries",
  "duplicate-dimension",
  "duplicate-scope",
  "duplicate-entry",
  "duplicate-transition",
  "unknown-scope",
  "unknown-dimension",
  "malformed-entry",
  "missing-discriminator",
  "hardcoded-discriminator",
  "shadowed-discriminator",
  "missing-delimiter",
  "delimiter-collision-hazard",
  "ambiguous-template",
  "constant-dedup-fingerprint",
  "severity-blind-fingerprint",
  "sign-blind-fingerprint",
  "unresolved-source",
  "unwired-builder-symbol",
  "source-missing-discriminator",
  "source-hardcoded-discriminator",
]);
export type CacheScopeKeyViolationCode = typeof CacheScopeKeyViolationCode.Type;

export const CacheScopeKeyFinding = St({
  code: CacheScopeKeyViolationCode,
  entryId: NB,
  scopeId: NB,
  dimension: Opt(NB),
  symbol: Opt(NB),
  message: NB,
});
export type CacheScopeKeyFinding = typeof CacheScopeKeyFinding.Type;

export const CacheScopeKeyTotals = St({
  dimensions: StrictNat,
  scopes: StrictNat,
  entries: StrictNat,
  cacheKeys: StrictNat,
  dedupFingerprints: StrictNat,
  checkedSources: StrictNat,
});
export type CacheScopeKeyTotals = typeof CacheScopeKeyTotals.Type;

export const CacheScopeKeyVerdict = St({
  schemaVersion: L(CACHE_SCOPE_KEY_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedDimensions: A(NB),
  checkedScopes: A(NB),
  checkedEntries: A(NB),
  totals: CacheScopeKeyTotals,
  violations: A(CacheScopeKeyFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CacheScopeKeyVerdict = typeof CacheScopeKeyVerdict.Type;

const MAX_FORBIDDEN_KEY_SCAN_NODES = 100_000;

const findForbiddenKeys = (
  root: unknown
): { readonly keys: ReadonlyArray<string>; readonly truncated: boolean } => {
  const seen = new Set<object>();
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    if (found.size === FORBIDDEN_KEYS.size) break;
    const cur = stack.pop();
    if (typeof cur !== "object" || cur === null) continue;
    if (seen.has(cur)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES)
      return { keys: [], truncated: true };
    seen.add(cur);
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    const keys = Object.getOwnPropertyNames(cur);
    for (const key of keys) {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
      const desc = Object.getOwnPropertyDescriptor(cur, key);
      if (desc !== undefined && "value" in desc) stack.push(desc.value);
    }
  }
  return {
    keys: sortStrings(Arr.fromIterable(found)),
    truncated: false,
  };
};

const SCHEMA_IDENT_PART = /^[A-Za-z_][A-Za-z0-9_]*$/u;
const formatSchemaIssue = SchemaIssue.makeFormatterDefault();

const formatSchemaPath = (path: ReadonlyArray<PropertyKey>): string =>
  Arr.join(
    Arr.map(path, (seg, idx) => {
      if (typeof seg === "number") return "[*]";
      const key = String(seg);
      if (typeof seg === "string" && SCHEMA_IDENT_PART.test(key))
        return idx === 0 ? key : `.${key}`;
      return `[${canonicalJson(key)}]`;
    }),
    ""
  );

const collectSchemaIssues = (
  issue: SchemaIssue.Issue,
  path: ReadonlyArray<PropertyKey>,
  out: Array<string>
): void => {
  switch (issue._tag) {
    case "Composite":
      for (const sub of issue.issues) collectSchemaIssues(sub, path, out);
      return;
    case "Pointer":
      collectSchemaIssues(issue.issue, [...path, ...issue.path], out);
      return;
    case "Filter":
    case "Encoding":
      collectSchemaIssues(issue.issue, path, out);
      return;
    case "AnyOf":
    case "Forbidden":
    case "InvalidType":
    case "InvalidValue":
    case "MissingKey":
    case "OneOf":
    case "UnexpectedKey": {
      const formattedPath = formatSchemaPath(path);
      const rawMessage = Str.trim(
        Str.replaceAll(/\n\s*/gu, " ")(formatSchemaIssue(issue))
      );
      const message =
        rawMessage === "" ? "Schema validation failed" : rawMessage;
      out.push(
        formattedPath === "" ? message : `${message} at ${formattedPath}`
      );
      return;
    }
  }
};

const canonicalSchemaFailureMessage = (issue: SchemaIssue.Issue): string => {
  const issues: Array<string> = [];
  collectSchemaIssues(issue, [], issues);
  if (issues.length === 0) return "Schema validation failed";
  return Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
};

const rawDecodeStrict = (raw: unknown) =>
  S.decodeUnknownResult(CacheScopeKeyInput)(raw, {
    ...strict,
    errors: "all",
  });

export const decodeCacheScopeKeyInput = (
  raw: unknown
): Result.Result<CacheScopeKeyInput, { readonly message: string }> => {
  const forbidden = findForbiddenKeys(raw);
  if (forbidden.truncated)
    return Result.fail({
      message: "Input exceeded forbidden-key scan limit",
    });
  if (forbidden.keys.length > 0)
    return Result.fail({
      message:
        forbidden.keys.length === 1
          ? `Forbidden prototype-pollution key: ${forbidden.keys[0]}`
          : `Forbidden prototype-pollution keys: ${Arr.join(forbidden.keys, ", ")}`,
    });
  return Result.mapError(rawDecodeStrict(raw), (err) => ({
    message: canonicalSchemaFailureMessage(err.issue),
  }));
};

export const decodeCacheScopeKeyInputJson = (
  raw: string
): Result.Result<CacheScopeKeyInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeCacheScopeKeyInput(parsed.success),
    (e) => `Invalid cache-scope-key input: ${e.message}`
  );
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalDimension = (d: CacheScopeDimension) => ({
  name: d.name,
  role: d.role,
});

const canonicalDimensionKey = (d: CacheScopeDimension): string =>
  canonicalJson([d.name, d.role]);

const canonicalScope = (s: CacheScopeProfile) => ({
  id: s.id,
  requiredDimensions: sortStrings(s.requiredDimensions),
});

const canonicalScopeKey = (s: CacheScopeProfile): string =>
  canonicalJson([s.id, canonicalJson(canonicalScope(s))]);

const canonicalComponent = (c: CacheKeyComponent) => ({
  name: c.name,
  ...(c.dimension === undefined ? {} : { dimension: c.dimension }),
  binding: c.binding,
  ...(c.constantValue === undefined ? {} : { constantValue: c.constantValue }),
  ...(c.sourceSymbol === undefined ? {} : { sourceSymbol: c.sourceSymbol }),
});

const canonicalComponentKey = (c: CacheKeyComponent): string =>
  canonicalJson([c.name, canonicalJson(canonicalComponent(c))]);

const canonicalTransition = (t: AlertStateTransition) => ({
  state: t.state,
  severity: t.severity,
  ...(t.sign === undefined ? {} : { sign: t.sign }),
});

const canonicalTransitionKey = (t: AlertStateTransition): string =>
  canonicalJson([t.state, canonicalJson(canonicalTransition(t))]);

const canonicalSourceSpec = (src: CacheScopeSourceSpec) => ({
  path: src.path,
  target: src.target,
  ...(src.builderSymbol === undefined
    ? {}
    : { builderSymbol: src.builderSymbol }),
  ...(src.requiredSymbols === undefined
    ? {}
    : { requiredSymbols: sortStrings(src.requiredSymbols) }),
  ...(src.forbiddenLiterals === undefined
    ? {}
    : { forbiddenLiterals: sortStrings(src.forbiddenLiterals) }),
});

const canonicalEntry = (e: CacheScopeEntry) => ({
  id: e.id,
  kind: e.kind,
  scopeId: e.scopeId,
  encoding: e.encoding,
  ...(e.delimiter === undefined ? {} : { delimiter: e.delimiter }),
  ...(e.template === undefined ? {} : { template: e.template }),
  components: kit.sortBy(Arr.map(e.components, canonicalComponent), (c) =>
    canonicalJson([c.name, canonicalJson(c)])
  ),
  ...(e.stateTransitions === undefined
    ? {}
    : {
        stateTransitions: kit.sortBy(
          Arr.map(e.stateTransitions, canonicalTransition),
          (t) => canonicalJson([t.state, canonicalJson(t)])
        ),
      }),
  ...(e.source === undefined ? {} : { source: canonicalSourceSpec(e.source) }),
});

const canonicalEntryKey = (e: CacheScopeEntry): string =>
  canonicalJson([e.id, canonicalJson(canonicalEntry(e))]);

export const computeCacheScopeKeyInputDigest = (input: CacheScopeKeyInput): H =>
  digestOf("cache-scope-key-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      dimensions: kit.sortBy(
        Arr.map(input.dimensions, canonicalDimension),
        (d) => canonicalJson([d.name, d.role])
      ),
      scopes: kit.sortBy(Arr.map(input.scopes, canonicalScope), (s) =>
        canonicalJson([s.id, canonicalJson(s)])
      ),
      entries: kit.sortBy(Arr.map(input.entries, canonicalEntry), (e) =>
        canonicalJson([e.id, canonicalJson(e)])
      ),
    }),
  ]);

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("cache-scope-key-malformed-utf16/1", units);
};

export const computeCacheScopeKeySourcesDigest = (
  sources: ReadonlyArray<CacheScopeKeySource>
): H =>
  digestOf(
    "cache-scope-key-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestSourceContent(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content === null ? null : digestSourceContent(s.content),
      ]
    )
  );

export const cacheScopeKeySourcePaths = (
  input: CacheScopeKeyInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe(
      Arr.flatMap(input.entries, (e) =>
        e.source === undefined ? [] : [e.source.path]
      )
    )
  );

const EMPTY_TOTALS: CacheScopeKeyTotals = {
  dimensions: 0,
  scopes: 0,
  entries: 0,
  cacheKeys: 0,
  dedupFingerprints: 0,
  checkedSources: 0,
};

const findingSortKey = (f: CacheScopeKeyFinding): string =>
  canonicalJson([
    f.code,
    f.entryId,
    f.scopeId,
    f.dimension ?? "",
    f.symbol ?? "",
    f.message,
  ]);

const dedupeSortedFindings = (
  violations: ReadonlyArray<CacheScopeKeyFinding>
): ReadonlyArray<CacheScopeKeyFinding> => {
  const sorted = kit.sortBy(violations, findingSortKey);
  const seen = new Set<string>();
  const out: Array<CacheScopeKeyFinding> = [];
  for (const finding of sorted) {
    const key = findingSortKey(finding);
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(finding);
  }
  return out;
};

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedDimensions: ReadonlyArray<string>;
  readonly checkedScopes: ReadonlyArray<string>;
  readonly checkedEntries: ReadonlyArray<string>;
  readonly totals: CacheScopeKeyTotals;
  readonly violations: ReadonlyArray<CacheScopeKeyFinding>;
}): CacheScopeKeyVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedDimensions = sortStrings(Arr.dedupe(body.checkedDimensions));
  const checkedScopes = sortStrings(Arr.dedupe(body.checkedScopes));
  const checkedEntries = sortStrings(Arr.dedupe(body.checkedEntries));
  const violations = dedupeSortedFindings(body.violations);
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: CACHE_SCOPE_KEY_SCHEMA_VERSION,
    seamId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedDimensions,
    checkedScopes,
    checkedEntries,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("cache-scope-key-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): CacheScopeKeyVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedDimensions: [],
    checkedScopes: [],
    checkedEntries: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        entryId: "<input>",
        scopeId: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Cache scope key input was refused",
      },
    ],
  });

export const refuseCacheScopeKey = (message: string): CacheScopeKeyVerdict =>
  refuseWithSeamId(message, "<input>");

interface ParsedTemplate {
  readonly ok: true;
  readonly placeholders: ReadonlyArray<string>;
  readonly gaps: ReadonlyArray<string>;
}

interface InvalidTemplate {
  readonly ok: false;
  readonly reason: string;
}

const parseTemplate = (template: string): ParsedTemplate | InvalidTemplate => {
  const placeholders: Array<string> = [];
  const gaps: Array<string> = [];
  let i = 0;
  let lastEnd = 0;
  let sawPlaceholder = false;
  while (i < template.length) {
    const ch = template[i];
    if (ch === "$" && template[i + 1] === "{") {
      const gap = Str.slice(lastEnd, i)(template);
      if (sawPlaceholder) gaps.push(gap);
      const closeOpt = Str.indexOf("}")(Str.slice(i + 2)(template));
      if (Option.isNone(closeOpt))
        return { ok: false, reason: "Template contains unclosed placeholder" };
      const closeIdx = i + 2 + closeOpt.value;
      const name = Str.slice(i + 2, closeIdx)(template);
      if (name === "" || Str.trim(name) !== name || Str.includes("${")(name))
        return {
          ok: false,
          reason: `Template contains invalid placeholder \${${name}}`,
        };
      if (FORBIDDEN_KEYS.has(name))
        return {
          ok: false,
          reason: `Template placeholder uses reserved name ${name}`,
        };
      placeholders.push(name);
      sawPlaceholder = true;
      i = closeIdx + 1;
      lastEnd = i;
      continue;
    }
    if (ch === "}")
      return { ok: false, reason: "Template contains stray closing brace" };
    i += 1;
  }
  return { ok: true, placeholders, gaps };
};

const IDENT_CHAR_RE = /^[\p{ID_Continue}$_]$/u;

const TS_REGEX_PRECEDING_KEYWORDS: ReadonlySet<string> = new Set([
  "return",
  "throw",
  "case",
  "delete",
  "void",
  "typeof",
  "yield",
  "await",
  "in",
  "instanceof",
  "of",
  "new",
  "else",
  "do",
  "default",
]);

const TS_CONTROL_HEADER_KEYWORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

const isIdentChar = (ch: string | undefined): boolean =>
  ch !== undefined && IDENT_CHAR_RE.test(ch);

const isAsciiHex = (ch: string | undefined): boolean =>
  ch !== undefined &&
  ((ch >= "0" && ch <= "9") ||
    (ch >= "a" && ch <= "f") ||
    (ch >= "A" && ch <= "F"));

const isLexWhitespace = (ch: string | undefined): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\r" ||
  ch === "\n" ||
  ch === "\v" ||
  ch === "\f" ||
  ch === "\u00a0" ||
  ch === "\ufeff";

const hasTrailingUnicodeEscape = (s: string, pos: number): boolean => {
  if (pos >= 6 && s[pos - 6] === "\\" && s[pos - 5] === "u") {
    if (
      isAsciiHex(s[pos - 4]) &&
      isAsciiHex(s[pos - 3]) &&
      isAsciiHex(s[pos - 2]) &&
      isAsciiHex(s[pos - 1])
    ) {
      return true;
    }
  }
  if (pos >= 4 && s[pos - 1] === "}") {
    let j = pos - 2;
    let hexCount = 0;
    while (j >= 0 && isAsciiHex(s[j])) {
      hexCount += 1;
      j -= 1;
    }
    if (
      hexCount > 0 &&
      j >= 2 &&
      s[j] === "{" &&
      s[j - 1] === "u" &&
      s[j - 2] === "\\"
    ) {
      return true;
    }
  }
  return false;
};

const isHighSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xd800, maximum: 0xdbff })(code);

const isLowSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xdc00, maximum: 0xdfff })(code);

const charCode = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.charCodeAt(index)(s));

const codePointNum = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.codePointAt(index)(s));

const firstCodePoint = (s: string): string | undefined => {
  const cp = codePointNum(s, 0);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const lastCodePoint = (s: string): string | undefined => {
  if (s.length === 0) return undefined;
  if (
    s.length >= 2 &&
    isLowSurrogate(charCode(s, s.length - 1)) &&
    isHighSurrogate(charCode(s, s.length - 2))
  ) {
    const cp = codePointNum(s, s.length - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[s.length - 1];
};

const codePointBefore = (s: string, index: number): string | undefined => {
  if (index <= 0) return undefined;
  if (
    index >= 2 &&
    isLowSurrogate(charCode(s, index - 1)) &&
    isHighSurrogate(charCode(s, index - 2))
  ) {
    const cp = codePointNum(s, index - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[index - 1];
};

const codePointAt = (s: string, index: number): string | undefined => {
  if (index < 0 || index >= s.length) return undefined;
  const cp = codePointNum(s, index);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const rustRawStringPrefixOffset = (
  ch: string | undefined,
  next: string | undefined
): number => {
  if (ch === "r") return 0;
  if ((ch === "b" || ch === "c") && next === "r") return 1;
  return -1;
};

const stripComments = (
  content: string,
  target: CacheScopeTargetKind,
  stripStrings: boolean
): string => {
  const out: Array<string> = [];
  const n = content.length;
  const isRustLike = target === "rust" || target === "solana";
  const isTs = target === "ts";
  const isWasm = target === "wasm";
  const templateBraceDepths: Array<number> = [];
  const parenStack: Array<boolean> = [];
  let inTemplate = false;
  let regexAllowed = true;
  let prevWasDot = false;
  let lastKeyword = "";
  let i = 0;

  const pushBlank = (ch: string | undefined): void => {
    out.push(ch === "\n" ? "\n" : " ");
  };

  const emit = (ch: string | undefined): void => {
    if (stripStrings) pushBlank(ch);
    else if (ch !== undefined) out.push(ch);
  };

  while (i < n) {
    if (inTemplate) {
      const ch = content[i];
      if (ch === "\\" && i + 1 < n) {
        emit(ch);
        if (content[i + 1] === "\r" && content[i + 2] === "\n") {
          emit("\r");
          emit("\n");
          i += 3;
        } else {
          emit(content[i + 1]);
          i += 2;
        }
        continue;
      }
      if (ch === "`") {
        emit(ch);
        i += 1;
        inTemplate = false;
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "$" && content[i + 1] === "{") {
        emit(ch);
        emit(content[i + 1]);
        i += 2;
        inTemplate = false;
        templateBraceDepths.push(0);
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      emit(ch);
      i += 1;
      continue;
    }

    const ch = content[i];
    const next = content[i + 1];

    if (ch === "/" && next === "/") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      while (i < n && content[i] !== "\n") {
        pushBlank(content[i]);
        i += 1;
      }
      continue;
    }

    if (ch === "/" && next === "*") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (isRustLike && content[i] === "/" && content[i + 1] === "*") {
          pushBlank("/");
          pushBlank("*");
          i += 2;
          depth += 1;
        } else if (content[i] === "*" && content[i + 1] === "/") {
          pushBlank("*");
          pushBlank("/");
          i += 2;
          depth -= 1;
        } else {
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (isWasm && ch === ";" && next === ";") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      while (i < n && content[i] !== "\n") {
        pushBlank(content[i]);
        i += 1;
      }
      continue;
    }

    if (isWasm && ch === "(" && next === ";") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (content[i] === "(" && content[i + 1] === ";") {
          pushBlank("(");
          pushBlank(";");
          i += 2;
          depth += 1;
        } else if (content[i] === ";" && content[i + 1] === ")") {
          pushBlank(";");
          pushBlank(")");
          i += 2;
          depth -= 1;
        } else {
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (isRustLike && stripStrings) {
      const prefixOff = rustRawStringPrefixOffset(ch, next);
      if (prefixOff >= 0) {
        const prev = codePointBefore(content, i);
        if (!isIdentChar(prev)) {
          let j = i + prefixOff + 1;
          let hashes = 0;
          while (j < n && content[j] === "#") {
            hashes += 1;
            j += 1;
          }
          if (content[j] === '"') {
            while (i <= j) {
              pushBlank(content[i]);
              i += 1;
            }
            while (i < n) {
              if (content[i] === '"') {
                let matched = 0;
                while (matched < hashes && content[i + 1 + matched] === "#")
                  matched += 1;
                if (matched === hashes) {
                  for (let k = 0; k <= hashes; k += 1) {
                    pushBlank(content[i]);
                    i += 1;
                  }
                  break;
                }
              }
              pushBlank(content[i]);
              i += 1;
            }
            continue;
          }
        }
      }
    }

    if (ch === '"') {
      if (stripStrings) {
        pushBlank(ch);
        i += 1;
        while (i < n) {
          if (content[i] === "\\" && i + 1 < n) {
            pushBlank(content[i]);
            pushBlank(content[i + 1]);
            i += 2;
            continue;
          }
          const c = content[i];
          pushBlank(c);
          i += 1;
          if (c === '"') break;
        }
      } else {
        out.push(ch);
        i += 1;
        while (i < n) {
          if (content[i] === "\\" && i + 1 < n) {
            out.push(content[i] ?? "", content[i + 1] ?? "");
            i += 2;
            continue;
          }
          const c = content[i] ?? "";
          out.push(c);
          i += 1;
          if (c === '"') break;
        }
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (ch === "'" && !isRustLike) {
      if (stripStrings) {
        pushBlank(ch);
        i += 1;
        while (i < n) {
          if (content[i] === "\\" && i + 1 < n) {
            pushBlank(content[i]);
            pushBlank(content[i + 1]);
            i += 2;
            continue;
          }
          const c = content[i];
          pushBlank(c);
          i += 1;
          if (c === "'") break;
        }
      } else {
        out.push(ch);
        i += 1;
        while (i < n) {
          if (content[i] === "\\" && i + 1 < n) {
            out.push(content[i] ?? "", content[i + 1] ?? "");
            i += 2;
            continue;
          }
          const c = content[i] ?? "";
          out.push(c);
          i += 1;
          if (c === "'") break;
        }
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isRustLike && ch === "'") {
      if (stripStrings) {
        if (content[i + 1] === "\\") {
          pushBlank(ch);
          i += 1;
          while (i < n && content[i] !== "'") {
            pushBlank(content[i]);
            i += 1;
          }
          if (i < n) {
            pushBlank(content[i]);
            i += 1;
          }
          continue;
        }
        if (content[i + 2] === "'") {
          pushBlank(ch);
          pushBlank(content[i + 1]);
          pushBlank(content[i + 2]);
          i += 3;
          continue;
        }
      }
      out.push(ch);
      i += 1;
      continue;
    }

    if (isTs && ch === "`") {
      emit(ch);
      i += 1;
      inTemplate = true;
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === "/" && regexAllowed) {
      emit(ch);
      i += 1;
      let inClass = false;
      while (i < n) {
        const c = content[i];
        if (c === "\n") break;
        if (c === "\\" && i + 1 < n) {
          emit(c);
          emit(content[i + 1]);
          i += 2;
          continue;
        }
        if (c === "[") inClass = true;
        else if (c === "]") inClass = false;
        emit(c);
        i += 1;
        if (c === "/" && !inClass) break;
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === "{") {
      if (templateBraceDepths.length > 0) {
        const top = templateBraceDepths[templateBraceDepths.length - 1] ?? 0;
        templateBraceDepths[templateBraceDepths.length - 1] = top + 1;
      }
      out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === "}") {
      if (templateBraceDepths.length > 0) {
        const top = templateBraceDepths[templateBraceDepths.length - 1] ?? 0;
        if (top === 0) {
          templateBraceDepths.pop();
          emit(ch);
          i += 1;
          inTemplate = true;
          continue;
        }
        templateBraceDepths[templateBraceDepths.length - 1] = top - 1;
      }
      out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === "(") {
      parenStack.push(
        !prevWasDot && TS_CONTROL_HEADER_KEYWORDS.has(lastKeyword)
      );
      out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === ")") {
      const isCtrl = parenStack.pop() ?? false;
      out.push(ch);
      i += 1;
      regexAllowed = isCtrl;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs) {
      if (isLexWhitespace(ch)) {
        if (ch !== undefined) out.push(ch);
        i += 1;
        continue;
      }
      const cp = codePointAt(content, i);
      if (cp !== undefined && isIdentChar(cp)) {
        const start = i;
        i += cp.length;
        while (i < n) {
          const nextCp = codePointAt(content, i);
          if (nextCp === undefined || !isIdentChar(nextCp)) break;
          i += nextCp.length;
        }
        const word = Str.slice(start, i)(content);
        out.push(word);
        regexAllowed = !prevWasDot && TS_REGEX_PRECEDING_KEYWORDS.has(word);
        lastKeyword = prevWasDot ? "" : word;
        prevWasDot = false;
        continue;
      }
      if (ch === ".") {
        out.push(".");
        i += 1;
        regexAllowed = false;
        prevWasDot = next === undefined || next < "0" || next > "9";
        lastKeyword = "";
        continue;
      }
      if (ch === "]") {
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch !== undefined) out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (ch !== undefined) out.push(ch);
    i += 1;
  }

  return Arr.join("")(out);
};

const containsSymbol = (stripped: string, symbol: string): boolean => {
  const startsIdent = isIdentChar(firstCodePoint(symbol));
  const endsIdent = isIdentChar(lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(codePointBefore(stripped, pos)) &&
        !hasTrailingUnicodeEscape(stripped, pos));
    const rightOk =
      !endsIdent ||
      (!isIdentChar(codePointAt(stripped, end)) &&
        !Str.startsWith("\\u", end)(stripped));
    if (leftOk && rightOk) return true;
    offset = pos + 1;
  }
  return false;
};

const isOppositeSignSeverityPair = (
  a: CacheScopeSeverityClass,
  b: CacheScopeSeverityClass
): boolean =>
  (a === "surplus" && b === "deficit") ||
  (a === "deficit" && b === "surplus") ||
  (a === "positive" && b === "negative") ||
  (a === "negative" && b === "positive");

const expectedPolaritySign = (
  severity: CacheScopeSeverityClass
): CacheScopeSign | undefined => {
  switch (severity) {
    case "surplus":
    case "positive":
      return "positive";
    case "deficit":
    case "negative":
      return "negative";
    case "zero":
      return "zero";
    case "info":
    case "warn":
    case "error":
    case "critical":
    case "neutral":
    case "ok":
    case "breach":
      return undefined;
  }
};

const hasUnseparatedOppositeSeverity = (
  transitions: ReadonlyArray<AlertStateTransition>
): boolean => {
  for (let i = 0; i < transitions.length; i += 1) {
    const a = transitions[i];
    if (a === undefined) continue;
    for (let j = i + 1; j < transitions.length; j += 1) {
      const b = transitions[j];
      if (b === undefined) continue;
      if (!isOppositeSignSeverityPair(a.severity, b.severity)) continue;
      if (a.sign === undefined || b.sign === undefined || a.sign === b.sign)
        return true;
    }
  }
  return false;
};

const evaluateEntry = (
  entry: CacheScopeEntry,
  scope: CacheScopeProfile,
  dimMap: ReadonlyMap<string, CacheScopeDimension>,
  violations: Array<CacheScopeKeyFinding>,
  sourceMap?: ReadonlyMap<string, string | null>
): boolean => {
  const requiredSet = new Set(scope.requiredDimensions);
  const compByName = new Map<string, Array<CacheKeyComponent>>();
  const compByDim = new Map<string, Array<CacheKeyComponent>>();
  const sortedComps = kit.sortBy(entry.components, canonicalComponentKey);

  for (const comp of sortedComps) {
    const byName = compByName.get(comp.name);
    if (byName === undefined) compByName.set(comp.name, [comp]);
    else byName.push(comp);

    if (comp.binding === "constant" && comp.constantValue === undefined) {
      violations.push({
        code: "malformed-entry",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: comp.name,
        message: `Constant component ${comp.name} in ${entry.id} must declare constantValue`,
      });
    }
    if (comp.binding === "dynamic" && comp.constantValue !== undefined) {
      violations.push({
        code: "malformed-entry",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: comp.name,
        message: `Dynamic component ${comp.name} in ${entry.id} must not declare constantValue`,
      });
    }

    if (comp.dimension !== undefined) {
      if (!dimMap.has(comp.dimension)) {
        violations.push({
          code: "unknown-dimension",
          entryId: entry.id,
          scopeId: entry.scopeId,
          dimension: comp.dimension,
          symbol: comp.name,
          message: `Component ${comp.name} in ${entry.id} references undeclared dimension ${comp.dimension}`,
        });
      }
      const byDim = compByDim.get(comp.dimension);
      if (byDim === undefined) compByDim.set(comp.dimension, [comp]);
      else byDim.push(comp);
    }
  }

  const shadowedDims = new Set<string>();
  const duplicateNames = new Set<string>();
  for (const [compName, group] of compByName) {
    if (group.length > 1) {
      duplicateNames.add(compName);
      for (const comp of group) {
        if (comp.dimension !== undefined) shadowedDims.add(comp.dimension);
      }
      violations.push({
        code: "shadowed-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: compName,
        message: `Entry ${entry.id} declares duplicate component name ${compName}`,
      });
    }
  }

  for (const [dimName, group] of compByDim) {
    if (group.length > 1) {
      shadowedDims.add(dimName);
      violations.push({
        code: "shadowed-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        dimension: dimName,
        message: `Entry ${entry.id} binds dimension ${dimName} multiple times without distinct binding`,
      });
    }
  }

  const templateOmittedNames = new Set<string>();
  const templateShadowedNames = new Set<string>();

  if (entry.encoding === "delimiter" && entry.delimiter === undefined) {
    violations.push({
      code: "missing-delimiter",
      entryId: entry.id,
      scopeId: entry.scopeId,
      message: `Entry ${entry.id} uses delimiter encoding without declaring a delimiter`,
    });
  }

  if (entry.delimiter !== undefined) {
    for (const comp of sortedComps) {
      if (
        comp.constantValue !== undefined &&
        Str.includes(entry.delimiter)(comp.constantValue)
      ) {
        violations.push({
          code: "delimiter-collision-hazard",
          entryId: entry.id,
          scopeId: entry.scopeId,
          symbol: comp.name,
          message: `Constant component ${comp.name} in ${entry.id} contains delimiter ${canonicalJson(entry.delimiter)}`,
        });
      }
    }
  }

  if (entry.encoding === "raw-concat" && sortedComps.length >= 2) {
    violations.push({
      code: "delimiter-collision-hazard",
      entryId: entry.id,
      scopeId: entry.scopeId,
      message: `Entry ${entry.id} uses raw-concat encoding across ${String(sortedComps.length)} components, allowing key aliasing such as ("ab","c")==("a","bc")`,
    });
  }

  if (entry.template !== undefined) {
    const parsedTpl = parseTemplate(entry.template);
    if (!parsedTpl.ok) {
      violations.push({
        code: "ambiguous-template",
        entryId: entry.id,
        scopeId: entry.scopeId,
        message: `Entry ${entry.id}: ${parsedTpl.reason}`,
      });
    } else {
      const seenPlaceholders = new Set<string>();
      for (const ph of parsedTpl.placeholders) {
        if (!compByName.has(ph)) {
          violations.push({
            code: "ambiguous-template",
            entryId: entry.id,
            scopeId: entry.scopeId,
            symbol: ph,
            message: `Template in ${entry.id} references unknown component \${${ph}}`,
          });
        }
        if (seenPlaceholders.has(ph)) {
          templateShadowedNames.add(ph);
          violations.push({
            code: "shadowed-discriminator",
            entryId: entry.id,
            scopeId: entry.scopeId,
            symbol: ph,
            message: `Template in ${entry.id} duplicates placeholder \${${ph}}`,
          });
        }
        seenPlaceholders.add(ph);
      }

      if (parsedTpl.placeholders.length >= 2) {
        for (const gap of parsedTpl.gaps) {
          if (entry.encoding === "delimiter") {
            if (
              gap === "" ||
              (entry.delimiter !== undefined &&
                !Str.includes(entry.delimiter)(gap))
            ) {
              violations.push({
                code: "delimiter-collision-hazard",
                entryId: entry.id,
                scopeId: entry.scopeId,
                message: `Template in ${entry.id} lacks delimiter separator between adjacent placeholders`,
              });
              break;
            }
          } else if (
            entry.encoding !== "canonical-json" &&
            entry.encoding !== "length-prefixed" &&
            gap === ""
          ) {
            violations.push({
              code: "delimiter-collision-hazard",
              entryId: entry.id,
              scopeId: entry.scopeId,
              message: `Template in ${entry.id} concatenates adjacent placeholders without a separator`,
            });
            break;
          }
        }
      }

      for (const comp of sortedComps) {
        if (comp.binding === "dynamic" && !seenPlaceholders.has(comp.name)) {
          templateOmittedNames.add(comp.name);
          if (comp.dimension === undefined || !requiredSet.has(comp.dimension))
            violations.push({
              code: "ambiguous-template",
              entryId: entry.id,
              scopeId: entry.scopeId,
              symbol: comp.name,
              message: `Template in ${entry.id} omits declared dynamic component ${comp.name}`,
            });
        }
      }
    }
  }

  for (const dimName of sortStrings(Arr.dedupe(scope.requiredDimensions))) {
    const bindings = compByDim.get(dimName);
    if (bindings === undefined || bindings.length === 0) {
      violations.push({
        code: "missing-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        dimension: dimName,
        message: `Entry ${entry.id} omits required discriminator ${dimName} for scope ${entry.scopeId}`,
      });
      continue;
    }
    const allConstant = Arr.every(bindings, (b) => b.binding === "constant");
    const anyConstant = Arr.some(bindings, (b) => b.binding === "constant");
    if (allConstant || anyConstant) {
      violations.push({
        code: "hardcoded-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        dimension: dimName,
        message: `Entry ${entry.id} hardcodes required discriminator ${dimName} to a constant literal`,
      });
      continue;
    }
    const single = bindings[0];
    if (
      single !== undefined &&
      bindings.length === 1 &&
      templateOmittedNames.has(single.name)
    ) {
      violations.push({
        code: "missing-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        dimension: dimName,
        symbol: single.name,
        message: `Template in ${entry.id} omits required discriminator ${dimName} (component ${single.name})`,
      });
    }
  }

  const validDynamicComponents = Arr.filter(
    sortedComps,
    (c) =>
      c.binding === "dynamic" &&
      !duplicateNames.has(c.name) &&
      !templateOmittedNames.has(c.name) &&
      !templateShadowedNames.has(c.name) &&
      (c.dimension === undefined || !shadowedDims.has(c.dimension))
  );

  if (entry.kind === "cache-key" && sortedComps.length === 0) {
    violations.push({
      code: "malformed-entry",
      entryId: entry.id,
      scopeId: entry.scopeId,
      message: `Cache key entry ${entry.id} declares no key components`,
    });
  }

  if (entry.kind === "dedup-fingerprint") {
    const transitions = entry.stateTransitions;
    if (transitions !== undefined) {
      if (transitions.length === 0) {
        violations.push({
          code: "malformed-entry",
          entryId: entry.id,
          scopeId: entry.scopeId,
          message: `Alert dedup entry ${entry.id} declares an empty stateTransitions array`,
        });
      } else {
        const sortedTransitions = kit.sortBy(
          transitions,
          canonicalTransitionKey
        );
        const seenStates = new Set<string>();
        const duplicateStates = new Set<string>();
        for (const t of sortedTransitions) {
          if (seenStates.has(t.state)) duplicateStates.add(t.state);
          seenStates.add(t.state);
        }
        for (const state of sortStrings(Arr.fromIterable(duplicateStates))) {
          violations.push({
            code: "duplicate-transition",
            entryId: entry.id,
            scopeId: entry.scopeId,
            symbol: state,
            message: `Alert dedup entry ${entry.id} declares duplicate state transition ${state}`,
          });
        }

        for (const t of sortedTransitions) {
          const expectedSign = expectedPolaritySign(t.severity);
          if (
            t.sign !== undefined &&
            expectedSign !== undefined &&
            t.sign !== expectedSign
          ) {
            violations.push({
              code: "malformed-entry",
              entryId: entry.id,
              scopeId: entry.scopeId,
              symbol: t.state,
              message: `Alert dedup entry ${entry.id} transition ${t.state} declares contradictory severity ${t.severity} and sign ${t.sign}`,
            });
          }
        }

        const severities = Arr.dedupe(
          Arr.map(sortedTransitions, (t) => t.severity)
        );
        const severitySet = new Set(severities);
        const hasOppositeSignSeverity =
          (severitySet.has("surplus") && severitySet.has("deficit")) ||
          (severitySet.has("positive") && severitySet.has("negative"));
        const explicitSigns = Arr.dedupe(
          Arr.flatMap(sortedTransitions, (t) =>
            t.sign === undefined ? [] : [t.sign]
          )
        );
        const hasMixedSignPresence =
          Arr.some(sortedTransitions, (t) => t.sign !== undefined) &&
          Arr.some(sortedTransitions, (t) => t.sign === undefined);
        const hasDistinctExplicitSign =
          explicitSigns.length >= 2 || hasMixedSignPresence;
        const hasDistinctSeverity = severities.length >= 2;
        const hasNonPolaritySeverityDiff =
          hasDistinctSeverity &&
          !(
            severities.length === 2 &&
            severities[0] !== undefined &&
            severities[1] !== undefined &&
            isOppositeSignSeverityPair(severities[0], severities[1])
          );

        if (
          (hasDistinctSeverity || hasDistinctExplicitSign) &&
          validDynamicComponents.length === 0
        ) {
          violations.push({
            code: "constant-dedup-fingerprint",
            entryId: entry.id,
            scopeId: entry.scopeId,
            message: `Alert dedup fingerprint ${entry.id} is constant or dimensionless across distinct alert states`,
          });
        } else {
          const validRoles = new Set<CacheScopeDimensionRole>();
          for (const comp of validDynamicComponents) {
            if (comp.dimension === undefined) continue;
            const dim = dimMap.get(comp.dimension);
            if (dim !== undefined) validRoles.add(dim.role);
          }

          if (hasDistinctExplicitSign && !validRoles.has("sign")) {
            violations.push({
              code: "sign-blind-fingerprint",
              entryId: entry.id,
              scopeId: entry.scopeId,
              message: `Alert dedup fingerprint ${entry.id} spans distinct sign classes without a dynamic sign discriminator`,
            });
          }

          if (hasNonPolaritySeverityDiff && !validRoles.has("severity")) {
            violations.push({
              code: "severity-blind-fingerprint",
              entryId: entry.id,
              scopeId: entry.scopeId,
              message: `Alert dedup fingerprint ${entry.id} spans distinct severity classes without a dynamic severity discriminator`,
            });
          }

          if (
            hasOppositeSignSeverity &&
            !validRoles.has("severity") &&
            (!validRoles.has("sign") ||
              hasUnseparatedOppositeSeverity(sortedTransitions))
          ) {
            violations.push({
              code: "severity-blind-fingerprint",
              entryId: entry.id,
              scopeId: entry.scopeId,
              message: `Alert dedup fingerprint ${entry.id} spans opposite-sign states (surplus/deficit or positive/negative) without a severity discriminator or distinct explicit signs on a dynamic sign discriminator`,
            });
          }
        }
      }
    }
  }

  let checkedSource = false;
  if (sourceMap !== undefined && entry.source !== undefined) {
    checkedSource = true;
    const spec = entry.source;
    const content = sourceMap.get(spec.path) ?? null;
    if (content === null) {
      violations.push({
        code: "unresolved-source",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: spec.path,
        message: `Source file ${spec.path} for ${entry.id} is missing or unreadable`,
      });
    } else {
      const codeOnly = stripComments(content, spec.target, true);
      const codeAndStrings = stripComments(content, spec.target, false);
      if (
        spec.builderSymbol !== undefined &&
        !containsSymbol(codeOnly, spec.builderSymbol)
      ) {
        violations.push({
          code: "unwired-builder-symbol",
          entryId: entry.id,
          scopeId: entry.scopeId,
          symbol: spec.builderSymbol,
          message: `Builder symbol ${spec.builderSymbol} is not present in ${spec.path}`,
        });
      }
      if (spec.requiredSymbols !== undefined) {
        for (const sym of sortStrings(Arr.dedupe(spec.requiredSymbols))) {
          if (!containsSymbol(codeOnly, sym)) {
            violations.push({
              code: "source-missing-discriminator",
              entryId: entry.id,
              scopeId: entry.scopeId,
              symbol: sym,
              message: `Required symbol ${sym} is not referenced outside comments/strings in ${spec.path}`,
            });
          }
        }
      }
      const checkedSourceDims = new Set<string>();
      for (const dimName of sortStrings(Arr.dedupe(scope.requiredDimensions))) {
        const bindings = compByDim.get(dimName);
        const first = bindings?.[0];
        if (first === undefined || first.binding !== "dynamic") continue;
        checkedSourceDims.add(dimName);
        const sym = first.sourceSymbol ?? first.name;
        if (!containsSymbol(codeOnly, sym)) {
          violations.push({
            code: "source-missing-discriminator",
            entryId: entry.id,
            scopeId: entry.scopeId,
            dimension: dimName,
            symbol: sym,
            message: `Discriminator ${dimName} (symbol ${sym}) is not referenced outside comments/strings in ${spec.path}`,
          });
        }
      }
      for (const comp of validDynamicComponents) {
        if (
          comp.dimension === undefined ||
          checkedSourceDims.has(comp.dimension)
        )
          continue;
        const dim = dimMap.get(comp.dimension);
        if (
          dim === undefined ||
          (dim.role !== "severity" && dim.role !== "sign")
        )
          continue;
        const sym = comp.sourceSymbol ?? comp.name;
        if (!containsSymbol(codeOnly, sym)) {
          violations.push({
            code: "source-missing-discriminator",
            entryId: entry.id,
            scopeId: entry.scopeId,
            dimension: comp.dimension,
            symbol: sym,
            message: `Discriminator ${comp.dimension} (symbol ${sym}) is not referenced outside comments/strings in ${spec.path}`,
          });
        }
      }
      if (spec.forbiddenLiterals !== undefined) {
        for (const lit of sortStrings(Arr.dedupe(spec.forbiddenLiterals))) {
          if (Str.includes(lit)(codeAndStrings)) {
            violations.push({
              code: "source-hardcoded-discriminator",
              entryId: entry.id,
              scopeId: entry.scopeId,
              symbol: lit,
              message: `Forbidden hardcoded literal ${canonicalJson(lit)} found in ${spec.path}`,
            });
          }
        }
      }
    }
  }

  return checkedSource;
};

const evaluateDecoded = (
  input: CacheScopeKeyInput,
  sources?: ReadonlyArray<CacheScopeKeySource>
): CacheScopeKeyVerdict => {
  if (sources !== undefined) {
    if (sources.length > MAX_CACHE_SCOPE_SOURCE_SPECS)
      return refuseWithSeamId(
        `Source count must not exceed ${String(MAX_CACHE_SCOPE_SOURCE_SPECS)}`,
        input.seamId
      );
    if (!kit.uniqueBy(sources, (s) => s.path))
      return refuseWithSeamId("Source paths must be unique", input.seamId);
    if (
      Arr.some(
        sources,
        (s) =>
          !isNonBlankWellFormed(s.path) ||
          (s.content !== null &&
            (!s.content.isWellFormed() ||
              s.content.length > MAX_CACHE_SCOPE_SOURCE_CHARS))
      )
    )
      return refuseWithSeamId(
        "Source paths and contents must be well-formed UTF-16 within size cap",
        input.seamId
      );
  }

  const violations: Array<CacheScopeKeyFinding> = [];
  if (input.dimensions.length === 0) {
    violations.push({
      code: "empty-dimensions",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one scope discriminator dimension is required",
    });
  }
  if (input.scopes.length === 0) {
    violations.push({
      code: "empty-scopes",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one scope profile is required",
    });
  }
  if (input.entries.length === 0) {
    violations.push({
      code: "empty-entries",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one cache or dedup fingerprint entry is required",
    });
  }

  const sortedDimensions = kit.sortBy(input.dimensions, canonicalDimensionKey);
  const dimGroups = new Map<string, Array<CacheScopeDimension>>();
  for (const d of sortedDimensions) {
    const g = dimGroups.get(d.name);
    if (g === undefined) dimGroups.set(d.name, [d]);
    else g.push(d);
  }
  const dimMap = new Map<string, CacheScopeDimension>();
  for (const [name, group] of dimGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-dimension",
        entryId: "<dimension>",
        scopeId: "<dimension>",
        dimension: name,
        message: `Duplicate dimension declaration: ${name}`,
      });
      continue;
    }
    dimMap.set(name, first);
  }

  const sortedScopes = kit.sortBy(input.scopes, canonicalScopeKey);
  const scopeGroups = new Map<string, Array<CacheScopeProfile>>();
  for (const s of sortedScopes) {
    const g = scopeGroups.get(s.id);
    if (g === undefined) scopeGroups.set(s.id, [s]);
    else g.push(s);
  }
  const scopeMap = new Map<string, CacheScopeProfile>();
  for (const [id, group] of scopeGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-scope",
        entryId: "<scope>",
        scopeId: id,
        message: `Duplicate scope profile declaration: ${id}`,
      });
      continue;
    }
    if (!kit.uniqueBy(first.requiredDimensions, (d) => d)) {
      violations.push({
        code: "duplicate-dimension",
        entryId: "<scope>",
        scopeId: id,
        message: `Scope profile ${id} repeats a required dimension`,
      });
    }
    for (const dimName of sortStrings(Arr.dedupe(first.requiredDimensions))) {
      if (!dimMap.has(dimName)) {
        violations.push({
          code: "unknown-dimension",
          entryId: "<scope>",
          scopeId: id,
          dimension: dimName,
          message: `Scope profile ${id} requires undeclared dimension ${dimName}`,
        });
      }
    }
    scopeMap.set(id, first);
  }

  const sourceMap =
    sources === undefined
      ? undefined
      : new Map(Arr.map(sources, (s) => [s.path, s.content] as const));

  const sortedEntries = kit.sortBy(input.entries, canonicalEntryKey);
  const entryGroups = new Map<string, Array<CacheScopeEntry>>();
  for (const e of sortedEntries) {
    const g = entryGroups.get(e.id);
    if (g === undefined) entryGroups.set(e.id, [e]);
    else g.push(e);
  }

  let cacheKeys = 0;
  let dedupFingerprints = 0;
  let checkedSources = 0;
  const checkedEntryIds: Array<string> = [];

  for (const [id, group] of entryGroups) {
    checkedEntryIds.push(id);
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-entry",
        entryId: id,
        scopeId: first.scopeId,
        message: `Duplicate cache or dedup entry declaration: ${id}`,
      });
      continue;
    }
    if (first.kind === "cache-key") cacheKeys += 1;
    else dedupFingerprints += 1;

    const scope = scopeMap.get(first.scopeId);
    if (scope === undefined) {
      violations.push({
        code: "unknown-scope",
        entryId: id,
        scopeId: first.scopeId,
        message: `Entry ${id} references undeclared scope profile ${first.scopeId}`,
      });
      continue;
    }

    if (evaluateEntry(first, scope, dimMap, violations, sourceMap))
      checkedSources += 1;
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeCacheScopeKeyInputDigest(input),
    sourcesDigest:
      sources === undefined ? null : computeCacheScopeKeySourcesDigest(sources),
    checkedDimensions: Arr.fromIterable(dimGroups.keys()),
    checkedScopes: Arr.fromIterable(scopeGroups.keys()),
    checkedEntries: checkedEntryIds,
    totals: {
      dimensions: dimGroups.size,
      scopes: scopeGroups.size,
      entries: entryGroups.size,
      cacheKeys,
      dedupFingerprints,
      checkedSources,
    },
    violations,
  });
};

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

export const evaluateCacheScopeKeySeam = (
  raw: unknown
): CacheScopeKeyVerdict => {
  const decoded = decodeCacheScopeKeyInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid cache-scope-key input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateCacheScopeKeySeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<CacheScopeKeySource>;
}): CacheScopeKeyVerdict => {
  const decoded = decodeCacheScopeKeyInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid cache-scope-key input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateCacheScopeKeySeamJson = (
  raw: string
): CacheScopeKeyVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseCacheScopeKey(parsed.failure.message);
  return evaluateCacheScopeKeySeam(parsed.success);
};
