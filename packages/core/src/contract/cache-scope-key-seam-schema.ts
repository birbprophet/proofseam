import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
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
import {
  digestOf,
  type Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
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

const { Struct: St, Array: A, Literals: Lit, optionalKey: Opt } = S;

export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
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

export interface CacheScopeKeyVerdictShape {
  readonly schemaVersion: typeof CACHE_SCOPE_KEY_SCHEMA_VERSION;
  readonly seamId: string;
  readonly accepted: boolean;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedDimensions: ReadonlyArray<string>;
  readonly checkedScopes: ReadonlyArray<string>;
  readonly checkedEntries: ReadonlyArray<string>;
  readonly totals: CacheScopeKeyTotals;
  readonly violations: ReadonlyArray<CacheScopeKeyFinding>;
  readonly verdictDigest: H;
}

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const formatSchemaIssue = SchemaIssue.makeFormatterDefault();

const collectSchemaIssues = (
  issue: SchemaIssue.Issue,
  path: ReadonlyArray<PropertyKey>,
  out: Array<string>,
  formatSchemaPath: (p: ReadonlyArray<PropertyKey>) => string
): void => {
  switch (issue._tag) {
    case "Composite":
      for (const sub of issue.issues)
        collectSchemaIssues(sub, path, out, formatSchemaPath);
      return;
    case "Pointer":
      collectSchemaIssues(
        issue.issue,
        [...path, ...issue.path],
        out,
        formatSchemaPath
      );
      return;
    case "Filter":
    case "Encoding":
      collectSchemaIssues(issue.issue, path, out, formatSchemaPath);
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

const canonicalSchemaFailureMessage = (
  issue: SchemaIssue.Issue,
  formatSchemaPath: (p: ReadonlyArray<PropertyKey>) => string
): string => {
  const issues: Array<string> = [];
  collectSchemaIssues(issue, [], issues, formatSchemaPath);
  if (issues.length === 0) return "Schema validation failed";
  return Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
};

const canonicalDimension = (d: CacheScopeDimension) => ({
  name: d.name,
  role: d.role,
});

export const canonicalDimensionKey = (d: CacheScopeDimension): string =>
  canonicalJson([d.name, d.role]);

const canonicalComponent = (c: CacheKeyComponent) => ({
  name: c.name,
  ...(c.dimension === undefined ? {} : { dimension: c.dimension }),
  binding: c.binding,
  ...(c.constantValue === undefined ? {} : { constantValue: c.constantValue }),
  ...(c.sourceSymbol === undefined ? {} : { sourceSymbol: c.sourceSymbol }),
});

export const canonicalComponentKey = (c: CacheKeyComponent): string =>
  canonicalJson([c.name, canonicalJson(canonicalComponent(c))]);

const canonicalTransition = (t: AlertStateTransition) => ({
  state: t.state,
  severity: t.severity,
  ...(t.sign === undefined ? {} : { sign: t.sign }),
});

export const canonicalTransitionKey = (t: AlertStateTransition): string =>
  canonicalJson([t.state, canonicalJson(canonicalTransition(t))]);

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

export const cacheScopeKeySourcePaths = (input: {
  readonly entries: ReadonlyArray<CacheScopeEntry>;
}): ReadonlyArray<string> =>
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

export const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedDimensions: ReadonlyArray<string>;
  readonly checkedScopes: ReadonlyArray<string>;
  readonly checkedEntries: ReadonlyArray<string>;
  readonly totals: CacheScopeKeyTotals;
  readonly violations: ReadonlyArray<CacheScopeKeyFinding>;
}): CacheScopeKeyVerdictShape => {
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
): CacheScopeKeyVerdictShape =>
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

export const refuseCacheScopeKey = (
  message: string
): CacheScopeKeyVerdictShape => refuseWithSeamId(message, "<input>");

export const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const collectEntryLimitIssues = (
  entries: ReadonlyArray<CacheScopeEntry>
): Array<string> => {
  const issues: Array<string> = [];
  for (const entry of entries) {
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
  return issues;
};

const canonicalEntryWith = (
  e: CacheScopeEntry,
  canonicalSourceSpec: (src: CacheScopeSourceSpec) => unknown
) => ({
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

const computeInputDigestWith = (args: {
  readonly schemaVersion: string;
  readonly seamId: string;
  readonly dimensions: ReadonlyArray<CacheScopeDimension>;
  readonly scopes: ReadonlyArray<CacheScopeProfile>;
  readonly entries: ReadonlyArray<CacheScopeEntry>;
  readonly canonicalScope: (s: CacheScopeProfile) => { readonly id: string };
  readonly canonicalEntry: (e: CacheScopeEntry) => { readonly id: string };
}): H =>
  digestOf("cache-scope-key-input/1", [
    canonicalJson({
      schemaVersion: args.schemaVersion,
      seamId: args.seamId,
      dimensions: kit.sortBy(
        Arr.map(args.dimensions, canonicalDimension),
        (d) => canonicalJson([d.name, d.role])
      ),
      scopes: kit.sortBy(Arr.map(args.scopes, args.canonicalScope), (s) =>
        canonicalJson([s.id, canonicalJson(s)])
      ),
      entries: kit.sortBy(Arr.map(args.entries, args.canonicalEntry), (e) =>
        canonicalJson([e.id, canonicalJson(e)])
      ),
    }),
  ]);

const formatForbiddenKeysError = (forbidden: {
  readonly keys: ReadonlyArray<string>;
  readonly truncated: boolean;
}): string | undefined => {
  if (forbidden.truncated) return "Input exceeded forbidden-key scan limit";
  if (forbidden.keys.length === 0) return undefined;
  return forbidden.keys.length === 1
    ? `Forbidden prototype-pollution key: ${forbidden.keys[0]}`
    : `Forbidden prototype-pollution keys: ${Arr.join(forbidden.keys, ", ")}`;
};

export const CacheScopeDimensionsField = A(CacheScopeDimension).check(
  S.makeFilter(
    (xs) =>
      xs.length <= MAX_CACHE_SCOPE_DIMENSIONS ||
      `dimensions count must not exceed ${String(MAX_CACHE_SCOPE_DIMENSIONS)}`
  )
);

export const CacheScopeScopesField = A(CacheScopeProfile).check(
  S.makeFilter(
    (xs) =>
      xs.length <= MAX_CACHE_SCOPE_SCOPES ||
      `scopes count must not exceed ${String(MAX_CACHE_SCOPE_SCOPES)}`
  )
);

export const CacheScopeEntriesField = A(CacheScopeEntry).check(
  S.makeFilter(
    (xs) =>
      xs.length <= MAX_CACHE_SCOPE_ENTRIES ||
      `entries count must not exceed ${String(MAX_CACHE_SCOPE_ENTRIES)}`
  )
);

const validateTemplateName = (name: string): string | undefined => {
  if (name === "" || Str.trim(name) !== name || Str.includes("${")(name))
    return `Template contains invalid placeholder \${${name}}`;
  if (FORBIDDEN_KEYS.has(name))
    return `Template placeholder uses reserved name ${name}`;
  return undefined;
};

const entryMsg = {
  missingDelim: (id: string) =>
    `Entry ${id} uses delimiter encoding without declaring a delimiter`,
  constDelim: (name: string, id: string, delim: string) =>
    `Constant component ${name} in ${id} contains delimiter ${canonicalJson(delim)}`,
  rawConcat: (id: string, len: number) =>
    `Entry ${id} uses raw-concat encoding across ${String(len)} components, allowing key aliasing such as ("ab","c")==("a","bc")`,
  lackDelimGap: (id: string) =>
    `Template in ${id} lacks delimiter separator between adjacent placeholders`,
  constDedup: (id: string) =>
    `Alert dedup fingerprint ${id} is constant or dimensionless across distinct alert states`,
  signBlind: (id: string) =>
    `Alert dedup fingerprint ${id} spans distinct sign classes without a dynamic sign discriminator`,
  sevBlind: (id: string) =>
    `Alert dedup fingerprint ${id} spans distinct severity classes without a dynamic severity discriminator`,
  oppBlind: (id: string) =>
    `Alert dedup fingerprint ${id} spans opposite-sign states (surplus/deficit or positive/negative) without a severity discriminator or distinct explicit signs on a dynamic sign discriminator`,
  srcMissing: (dim: string, sym: string, path: string) =>
    `Discriminator ${dim} (symbol ${sym}) is not referenced outside comments/strings in ${path}`,
};

export const cacheScopeSchemaOps = {
  canonicalSchemaFailureMessage,
  refuseWithSeamId,
  collectEntryLimitIssues,
  canonicalEntryWith,
  computeInputDigestWith,
  formatForbiddenKeysError,
  validateTemplateName,
  entryMsg,
};
