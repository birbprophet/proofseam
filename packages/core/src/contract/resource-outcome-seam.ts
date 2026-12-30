import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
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

export const RESOURCE_OUTCOME_SCHEMA_VERSION =
  "resource-outcome-seam/1" as const;

export const MAX_RESOURCE_OUTCOME_SYMBOL_LENGTH = 256;
export const MAX_RESOURCE_OUTCOME_PATH_LENGTH = 512;
export const MAX_RESOURCE_OUTCOME_SOURCE_CHARS = 262_144;
export const MAX_RESOURCE_OUTCOME_SOURCES = 128;
export const MAX_RESOURCE_OUTCOME_RESOURCES = 128;
export const MAX_RESOURCE_OUTCOME_FUNCTIONS = 64;
export const MAX_RESOURCE_OUTCOME_UNIONS = 64;
export const MAX_RESOURCE_OUTCOME_ADAPTERS = 128;
export const MAX_RESOURCE_OUTCOME_CONTROLS = 256;
export const MAX_RESOURCE_OUTCOME_VARIANTS = 256;
export const MAX_RESOURCE_OUTCOME_REASON_LENGTH = 512;

const MAX_FORBIDDEN_KEY_SCAN_NODES = 100_000;
const MAX_AST_DEPTH = 256;
const MAX_IMPORT_DEPTH = 16;

const { Struct: St, Array: A, Literal: L, Literals: Lit, Union: U } = S;
const { optionalKey: Opt } = S;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

export const ResourceOutcomeIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_RESOURCE_OUTCOME_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type ResourceOutcomeIdent = typeof ResourceOutcomeIdent.Type;

export const ResourceOutcomeReason = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s && s.length <= MAX_RESOURCE_OUTCOME_REASON_LENGTH) ||
      "reason must be non-blank, trimmed, and within length limit"
  )
);
export type ResourceOutcomeReason = typeof ResourceOutcomeReason.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const ResourceOutcomeRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_RESOURCE_OUTCOME_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type ResourceOutcomeRepoPath = typeof ResourceOutcomeRepoPath.Type;

export const ResourceGuardMode = Lit([
  "throws",
  "returns-boolean",
  "returns-result",
  "effect",
]);
export type ResourceGuardMode = typeof ResourceGuardMode.Type;

export const ResourceSourceKind = Lit([
  "table-factory",
  "const-array",
  "const-object",
  "enum",
]);
export type ResourceSourceKind = typeof ResourceSourceKind.Type;

export const ResourceSourceDecl = St({
  path: ResourceOutcomeRepoPath,
  kind: ResourceSourceKind,
  exportName: Opt(ResourceOutcomeIdent),
  factoryNames: Opt(A(ResourceOutcomeIdent)),
});
export type ResourceSourceDecl = typeof ResourceSourceDecl.Type;

export const ResourceFunctionRef = St({
  file: ResourceOutcomeRepoPath,
  fn: ResourceOutcomeIdent,
  scopeParam: Opt(ResourceOutcomeIdent),
});
export type ResourceFunctionRef = typeof ResourceFunctionRef.Type;

export const ResourceGuardSpec = St({
  fn: ResourceOutcomeIdent,
  mode: Opt(ResourceGuardMode),
  scopeArgIndex: Opt(StrictNat),
});
export type ResourceGuardSpec = typeof ResourceGuardSpec.Type;

export const ResourceErasureRoutine = St({
  kind: L("routine"),
  file: ResourceOutcomeRepoPath,
  fn: ResourceOutcomeIdent,
  scopeParam: Opt(ResourceOutcomeIdent),
  deleteCallees: Opt(A(ResourceOutcomeIdent)),
});
export type ResourceErasureRoutine = typeof ResourceErasureRoutine.Type;

export const ResourceErasureRetained = St({
  kind: L("retained"),
  reason: ResourceOutcomeReason,
});
export type ResourceErasureRetained = typeof ResourceErasureRetained.Type;

export const ResourceErasureSpec = U([
  ResourceErasureRoutine,
  ResourceErasureRetained,
]);
export type ResourceErasureSpec = typeof ResourceErasureSpec.Type;

export const ResourceEntry = St({
  id: ResourceOutcomeIdent,
  sourceName: Opt(ResourceOutcomeIdent),
  scope: ResourceOutcomeIdent,
  readFunctions: A(ResourceFunctionRef).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_FUNCTIONS ||
        `readFunctions exceeds ${String(MAX_RESOURCE_OUTCOME_FUNCTIONS)}`
    )
  ),
  writeFunctions: A(ResourceFunctionRef).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_FUNCTIONS ||
        `writeFunctions exceeds ${String(MAX_RESOURCE_OUTCOME_FUNCTIONS)}`
    )
  ),
  guard: ResourceGuardSpec,
  erasure: ResourceErasureSpec,
  accessCallees: Opt(A(ResourceOutcomeIdent)),
});
export type ResourceEntry = typeof ResourceEntry.Type;

export const ResourceRegistrySpec = St({
  resourceSource: ResourceSourceDecl,
  scanFiles: A(ResourceOutcomeRepoPath),
  resources: A(ResourceEntry).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_RESOURCES ||
        `resources exceeds ${String(MAX_RESOURCE_OUTCOME_RESOURCES)}`
    )
  ),
});
export type ResourceRegistrySpec = typeof ResourceRegistrySpec.Type;

export const OutcomeUnionKind = Lit([
  "literal-union",
  "tagged-union",
  "effect-schema-union",
  "tagged-error-union",
]);
export type OutcomeUnionKind = typeof OutcomeUnionKind.Type;

export const OutcomeUnionDecl = St({
  id: ResourceOutcomeIdent,
  file: ResourceOutcomeRepoPath,
  name: ResourceOutcomeIdent,
  kind: OutcomeUnionKind,
  tagField: Opt(ResourceOutcomeIdent),
});
export type OutcomeUnionDecl = typeof OutcomeUnionDecl.Type;

export const OutcomeAdapterStyle = Lit([
  "switch",
  "if-chain",
  "object-map",
  "effect-match",
  "effect-catch-tag",
]);
export type OutcomeAdapterStyle = typeof OutcomeAdapterStyle.Type;

export const OutcomeDistinctPair = St({
  left: ResourceOutcomeIdent,
  right: ResourceOutcomeIdent,
});
export type OutcomeDistinctPair = typeof OutcomeDistinctPair.Type;

export const OutcomeAdapterDecl = St({
  id: ResourceOutcomeIdent,
  unionId: ResourceOutcomeIdent,
  file: ResourceOutcomeRepoPath,
  fn: ResourceOutcomeIdent,
  style: OutcomeAdapterStyle,
  tagField: Opt(ResourceOutcomeIdent),
  distinctResults: Opt(S.Boolean),
  mustDifferPairs: Opt(A(OutcomeDistinctPair)),
});
export type OutcomeAdapterDecl = typeof OutcomeAdapterDecl.Type;

export const OutcomeRegistrySpec = St({
  unions: A(OutcomeUnionDecl).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_UNIONS ||
        `unions exceeds ${String(MAX_RESOURCE_OUTCOME_UNIONS)}`
    )
  ),
  adapters: A(OutcomeAdapterDecl).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_ADAPTERS ||
        `adapters exceeds ${String(MAX_RESOURCE_OUTCOME_ADAPTERS)}`
    )
  ),
});
export type OutcomeRegistrySpec = typeof OutcomeRegistrySpec.Type;

export const ResourceOutcomeViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "duplicate-declaration",
  "unresolved-source",
  "unfollowable-construct",
  "resource-unregistered",
  "resource-missing-in-source",
  "resource-unguarded-access",
  "resource-guard-after-access",
  "resource-guard-result-ignored",
  "resource-guard-scope-mismatch",
  "resource-constant-scope",
  "resource-bypass-access",
  "resource-erasure-missing",
  "resource-erasure-wrong-resource",
  "resource-erasure-scope-mismatch",
  "outcome-missing-variant",
  "outcome-catch-all",
  "outcome-noop-or-generic-error",
  "outcome-stale-variant",
  "outcome-collapsed-result",
  "control-missing",
  "control-duplicate",
  "control-noop",
  "control-unnoticed",
  "control-wrong-rule",
]);
export type ResourceOutcomeViolationCode =
  typeof ResourceOutcomeViolationCode.Type;

export const RESOURCE_RULES: ReadonlyArray<ResourceOutcomeViolationCode> = [
  "resource-unregistered",
  "resource-missing-in-source",
  "resource-unguarded-access",
  "resource-guard-after-access",
  "resource-guard-result-ignored",
  "resource-guard-scope-mismatch",
  "resource-constant-scope",
  "resource-bypass-access",
  "resource-erasure-missing",
  "resource-erasure-wrong-resource",
  "resource-erasure-scope-mismatch",
];

export const OUTCOME_RULES: ReadonlyArray<ResourceOutcomeViolationCode> = [
  "outcome-missing-variant",
  "outcome-catch-all",
  "outcome-noop-or-generic-error",
  "outcome-stale-variant",
  "outcome-collapsed-result",
];

export const ResourceOutcomeControl = St({
  id: ResourceOutcomeIdent,
  expectedCode: ResourceOutcomeViolationCode,
  file: ResourceOutcomeRepoPath,
  find: S.String.check(
    S.makeFilter(
      (s: string) =>
        (s.length > 0 && s.isWellFormed()) || "find must be non-empty"
    )
  ),
  replace: S.String.check(
    S.makeFilter(
      (s: string) => s.isWellFormed() || "replace must be well-formed"
    )
  ),
});
export type ResourceOutcomeControl = typeof ResourceOutcomeControl.Type;

export const ResourceOutcomeInput = St({
  schemaVersion: L(RESOURCE_OUTCOME_SCHEMA_VERSION),
  seamId: ResourceOutcomeIdent,
  resourceRegistry: Opt(ResourceRegistrySpec),
  outcomeRegistry: Opt(OutcomeRegistrySpec),
  requiredRules: Opt(A(ResourceOutcomeViolationCode)),
  controls: A(ResourceOutcomeControl).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_RESOURCE_OUTCOME_CONTROLS ||
        `controls exceeds ${String(MAX_RESOURCE_OUTCOME_CONTROLS)}`
    )
  ),
});
export type ResourceOutcomeInput = typeof ResourceOutcomeInput.Type;

export interface ResourceOutcomeSource {
  readonly path: string;
  readonly content: string | null;
}

export const ResourceOutcomeFinding = St({
  code: ResourceOutcomeViolationCode,
  target: NB,
  file: Opt(NB),
  line: Opt(StrictNat),
  symbol: Opt(NB),
  message: NB,
});
export type ResourceOutcomeFinding = typeof ResourceOutcomeFinding.Type;

export const RetainedResourceRecord = St({
  resourceId: NB,
  reason: NB,
});
export type RetainedResourceRecord = typeof RetainedResourceRecord.Type;

export const UncheckedItemRecord = St({
  target: NB,
  reason: NB,
});
export type UncheckedItemRecord = typeof UncheckedItemRecord.Type;

export const ResourceOutcomeTotals = St({
  resources: StrictNat,
  readFunctions: StrictNat,
  writeFunctions: StrictNat,
  erasureRoutines: StrictNat,
  coveredByErasure: StrictNat,
  retainedResources: StrictNat,
  unions: StrictNat,
  adapters: StrictNat,
  controls: StrictNat,
  checkedSources: StrictNat,
  unchecked: StrictNat,
});
export type ResourceOutcomeTotals = typeof ResourceOutcomeTotals.Type;

export const ResourceOutcomeVerdict = St({
  schemaVersion: L(RESOURCE_OUTCOME_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedResources: A(NB),
  checkedFunctions: A(NB),
  checkedUnions: A(NB),
  checkedAdapters: A(NB),
  checkedControls: A(NB),
  coveredByErasure: A(NB),
  retainedResources: A(RetainedResourceRecord),
  unchecked: A(UncheckedItemRecord),
  totals: ResourceOutcomeTotals,
  violations: A(ResourceOutcomeFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ResourceOutcomeVerdict = typeof ResourceOutcomeVerdict.Type;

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
  return { keys: sortStrings(Arr.fromIterable(found)), truncated: false };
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
  S.decodeUnknownResult(ResourceOutcomeInput)(raw, {
    ...strict,
    errors: "all",
  });

export const decodeResourceOutcomeInput = (
  raw: unknown
): Result.Result<ResourceOutcomeInput, { readonly message: string }> => {
  const forbidden = findForbiddenKeys(raw);
  if (forbidden.truncated)
    return Result.fail({ message: "Input exceeded forbidden-key scan limit" });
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

export const decodeResourceOutcomeInputJson = (
  raw: string
): Result.Result<ResourceOutcomeInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeResourceOutcomeInput(parsed.success),
    (e) => `Invalid resource-outcome input: ${e.message}`
  );
};

export const resourceOutcomeSourcePaths = (
  input: ResourceOutcomeInput
): ReadonlyArray<string> => {
  const out: Array<string> = [];
  if (input.resourceRegistry !== undefined) {
    out.push(input.resourceRegistry.resourceSource.path);
    for (const f of input.resourceRegistry.scanFiles) out.push(f);
    for (const r of input.resourceRegistry.resources) {
      for (const fn of r.readFunctions) out.push(fn.file);
      for (const fn of r.writeFunctions) out.push(fn.file);
      if (r.erasure.kind === "routine") out.push(r.erasure.file);
    }
  }
  if (input.outcomeRegistry !== undefined) {
    for (const u of input.outcomeRegistry.unions) out.push(u.file);
    for (const a of input.outcomeRegistry.adapters) out.push(a.file);
  }
  for (const c of input.controls) out.push(c.file);
  return sortStrings(Arr.dedupe(out));
};

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("resource-outcome-malformed-utf16/1", units);
};

export const computeResourceOutcomeSourcesDigest = (
  sources: ReadonlyArray<ResourceOutcomeSource>
): H =>
  digestOf(
    "resource-outcome-sources/1",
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

const canonicalFnRef = (f: ResourceFunctionRef) => ({
  file: f.file,
  fn: f.fn,
  ...(f.scopeParam === undefined ? {} : { scopeParam: f.scopeParam }),
});

const canonicalResource = (r: ResourceEntry) => ({
  id: r.id,
  ...(r.sourceName === undefined ? {} : { sourceName: r.sourceName }),
  scope: r.scope,
  readFunctions: kit.sortBy(Arr.map(r.readFunctions, canonicalFnRef), (x) =>
    canonicalJson(x)
  ),
  writeFunctions: kit.sortBy(Arr.map(r.writeFunctions, canonicalFnRef), (x) =>
    canonicalJson(x)
  ),
  guard: {
    fn: r.guard.fn,
    ...(r.guard.mode === undefined ? {} : { mode: r.guard.mode }),
    ...(r.guard.scopeArgIndex === undefined
      ? {}
      : { scopeArgIndex: r.guard.scopeArgIndex }),
  },
  erasure:
    r.erasure.kind === "retained"
      ? { kind: "retained", reason: r.erasure.reason }
      : {
          kind: "routine",
          file: r.erasure.file,
          fn: r.erasure.fn,
          ...(r.erasure.scopeParam === undefined
            ? {}
            : { scopeParam: r.erasure.scopeParam }),
          ...(r.erasure.deleteCallees === undefined
            ? {}
            : { deleteCallees: sortStrings(r.erasure.deleteCallees) }),
        },
  ...(r.accessCallees === undefined
    ? {}
    : { accessCallees: sortStrings(r.accessCallees) }),
});

const canonicalUnion = (u: OutcomeUnionDecl) => ({
  id: u.id,
  file: u.file,
  name: u.name,
  kind: u.kind,
  ...(u.tagField === undefined ? {} : { tagField: u.tagField }),
});

const canonicalAdapter = (a: OutcomeAdapterDecl) => ({
  id: a.id,
  unionId: a.unionId,
  file: a.file,
  fn: a.fn,
  style: a.style,
  ...(a.tagField === undefined ? {} : { tagField: a.tagField }),
  ...(a.distinctResults === undefined
    ? {}
    : { distinctResults: a.distinctResults }),
  ...(a.mustDifferPairs === undefined
    ? {}
    : {
        mustDifferPairs: kit.sortBy(
          Arr.map(a.mustDifferPairs, (p) =>
            p.left <= p.right
              ? { left: p.left, right: p.right }
              : { left: p.right, right: p.left }
          ),
          (p) => canonicalJson([p.left, p.right])
        ),
      }),
});

const canonicalControl = (c: ResourceOutcomeControl) => ({
  id: c.id,
  expectedCode: c.expectedCode,
  file: c.file,
  find: c.find,
  replace: c.replace,
});

export const computeResourceOutcomeInputDigest = (
  input: ResourceOutcomeInput
): H =>
  digestOf("resource-outcome-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      ...(input.resourceRegistry === undefined
        ? {}
        : {
            resourceRegistry: {
              resourceSource: {
                path: input.resourceRegistry.resourceSource.path,
                kind: input.resourceRegistry.resourceSource.kind,
                ...(input.resourceRegistry.resourceSource.exportName ===
                undefined
                  ? {}
                  : {
                      exportName:
                        input.resourceRegistry.resourceSource.exportName,
                    }),
                ...(input.resourceRegistry.resourceSource.factoryNames ===
                undefined
                  ? {}
                  : {
                      factoryNames: sortStrings(
                        input.resourceRegistry.resourceSource.factoryNames
                      ),
                    }),
              },
              scanFiles: sortStrings(
                Arr.dedupe(input.resourceRegistry.scanFiles)
              ),
              resources: kit.sortBy(
                Arr.map(input.resourceRegistry.resources, canonicalResource),
                (r) => canonicalJson([r.id, canonicalJson(r)])
              ),
            },
          }),
      ...(input.outcomeRegistry === undefined
        ? {}
        : {
            outcomeRegistry: {
              unions: kit.sortBy(
                Arr.map(input.outcomeRegistry.unions, canonicalUnion),
                (u) => canonicalJson([u.id, canonicalJson(u)])
              ),
              adapters: kit.sortBy(
                Arr.map(input.outcomeRegistry.adapters, canonicalAdapter),
                (a) => canonicalJson([a.id, canonicalJson(a)])
              ),
            },
          }),
      ...(input.requiredRules === undefined
        ? {}
        : { requiredRules: sortStrings(Arr.dedupe(input.requiredRules)) }),
      controls: kit.sortBy(Arr.map(input.controls, canonicalControl), (c) =>
        canonicalJson([c.id, canonicalJson(c)])
      ),
    }),
  ]);

const EMPTY_TOTALS: ResourceOutcomeTotals = {
  resources: 0,
  readFunctions: 0,
  writeFunctions: 0,
  erasureRoutines: 0,
  coveredByErasure: 0,
  retainedResources: 0,
  unions: 0,
  adapters: 0,
  controls: 0,
  checkedSources: 0,
  unchecked: 0,
};

const findingSortKey = (f: ResourceOutcomeFinding): string =>
  canonicalJson([
    f.code,
    f.target,
    f.file ?? "",
    f.line ?? 0,
    f.symbol ?? "",
    f.message,
  ]);

const dedupeSortedFindings = (
  violations: ReadonlyArray<ResourceOutcomeFinding>
): ReadonlyArray<ResourceOutcomeFinding> => {
  const sorted = kit.sortBy(violations, findingSortKey);
  const seen = new Set<string>();
  const out: Array<ResourceOutcomeFinding> = [];
  for (const f of sorted) {
    const key = findingSortKey(f);
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(f);
  }
  return out;
};

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedResources: ReadonlyArray<string>;
  readonly checkedFunctions: ReadonlyArray<string>;
  readonly checkedUnions: ReadonlyArray<string>;
  readonly checkedAdapters: ReadonlyArray<string>;
  readonly checkedControls: ReadonlyArray<string>;
  readonly coveredByErasure: ReadonlyArray<string>;
  readonly retainedResources: ReadonlyArray<RetainedResourceRecord>;
  readonly unchecked: ReadonlyArray<UncheckedItemRecord>;
  readonly totals: ResourceOutcomeTotals;
  readonly violations: ReadonlyArray<ResourceOutcomeFinding>;
}): ResourceOutcomeVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedResources = sortStrings(Arr.dedupe(body.checkedResources));
  const checkedFunctions = sortStrings(Arr.dedupe(body.checkedFunctions));
  const checkedUnions = sortStrings(Arr.dedupe(body.checkedUnions));
  const checkedAdapters = sortStrings(Arr.dedupe(body.checkedAdapters));
  const checkedControls = sortStrings(Arr.dedupe(body.checkedControls));
  const coveredByErasure = sortStrings(Arr.dedupe(body.coveredByErasure));
  const retainedResources = kit.sortBy(body.retainedResources, (r) =>
    canonicalJson([r.resourceId, r.reason])
  );
  const unchecked = kit.sortBy(body.unchecked, (u) =>
    canonicalJson([u.target, u.reason])
  );
  const violations = dedupeSortedFindings(body.violations);
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: RESOURCE_OUTCOME_SCHEMA_VERSION,
    seamId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedResources,
    checkedFunctions,
    checkedUnions,
    checkedAdapters,
    checkedControls,
    coveredByErasure,
    retainedResources,
    unchecked,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("resource-outcome-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        retainedResources: Arr.map(retainedResources, (r) => ({ ...r })),
        unchecked: Arr.map(unchecked, (u) => ({ ...u })),
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): ResourceOutcomeVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedResources: [],
    checkedFunctions: [],
    checkedUnions: [],
    checkedAdapters: [],
    checkedControls: [],
    coveredByErasure: [],
    retainedResources: [],
    unchecked: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        target: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Resource-outcome input was refused",
      },
    ],
  });

export const refuseResourceOutcomeSeam = (
  message: string
): ResourceOutcomeVerdict => refuseWithSeamId(message, "<input>");

type AstNode = Record<string, unknown>;

const isNode = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const nodeType = (n: unknown): string =>
  isNode(n) && typeof n["type"] === "string" ? n["type"] : "";

const nodeLine = (n: unknown): number => {
  if (!isNode(n)) return 1;
  const loc = n["loc"];
  if (!isNode(loc)) return 1;
  const start = loc["start"];
  if (!isNode(start)) return 1;
  return typeof start["line"] === "number" ? start["line"] : 1;
};

const nodeArray = (n: AstNode, key: string): ReadonlyArray<AstNode> => {
  const v = n[key];
  if (!Arr.isArray(v)) return [];
  const out: Array<AstNode> = [];
  for (const item of v) {
    if (isNode(item)) out.push(item);
  }
  return out;
};

const nodeChild = (n: AstNode, key: string): AstNode | null => {
  const v = n[key];
  return isNode(v) ? v : null;
};

const nodeStr = (n: AstNode, key: string): string | null => {
  const v = n[key];
  return typeof v === "string" ? v : null;
};

const unwrapExpr = (raw: AstNode | null): AstNode | null => {
  let cur = raw;
  let steps = 0;
  while (cur !== null && steps < 32) {
    steps += 1;
    const t = nodeType(cur);
    if (
      t === "ParenthesizedExpression" ||
      t === "TSAsExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "TSNonNullExpression" ||
      t === "TSTypeAssertion" ||
      t === "TSInstantiationExpression"
    ) {
      cur = nodeChild(cur, "expression");
      continue;
    }
    return cur;
  }
  return cur;
};

const unwrapType = (raw: AstNode | null): AstNode | null => {
  let cur = raw;
  let steps = 0;
  while (cur !== null && steps < 32) {
    steps += 1;
    if (nodeType(cur) === "TSParenthesizedType") {
      cur = nodeChild(cur, "typeAnnotation");
      continue;
    }
    return cur;
  }
  return cur;
};

const literalText = (raw: AstNode | null): string | null => {
  const n = unwrapExpr(raw);
  if (n === null) return null;
  const t = nodeType(n);
  if (t === "StringLiteral") return nodeStr(n, "value");
  if (t === "NumericLiteral")
    return typeof n["value"] === "number" ? String(n["value"]) : null;
  if (t === "BooleanLiteral")
    return typeof n["value"] === "boolean" ? String(n["value"]) : null;
  if (t === "NullLiteral") return "null";
  if (t === "BigIntLiteral") return nodeStr(n, "value");
  if (t === "UnaryExpression") {
    const op = nodeStr(n, "operator");
    const arg = unwrapExpr(nodeChild(n, "argument"));
    if (
      op === "-" &&
      arg !== null &&
      nodeType(arg) === "NumericLiteral" &&
      typeof arg["value"] === "number"
    ) {
      return `-${String(arg["value"])}`;
    }
    if (op === "void") return "undefined";
  }
  if (t === "TemplateLiteral") {
    const exprs = nodeArray(n, "expressions");
    const quasis = nodeArray(n, "quasis");
    if (exprs.length === 0 && quasis.length === 1) {
      const value = nodeChild(quasis[0] ?? {}, "value");
      return value !== null ? nodeStr(value, "cooked") : null;
    }
  }
  return null;
};

const propKeyName = (
  prop: AstNode
):
  | { readonly ok: true; readonly name: string }
  | { readonly ok: false; readonly line: number; readonly reason: string } => {
  const key = nodeChild(prop, "key");
  if (prop["computed"] === true) {
    const lit = literalText(key);
    if (lit !== null) return { ok: true, name: lit };
    return {
      ok: false,
      line: nodeLine(prop),
      reason: "computed property key cannot be statically resolved",
    };
  }
  if (key === null)
    return { ok: false, line: nodeLine(prop), reason: "missing property key" };
  const kt = nodeType(key);
  if (kt === "Identifier") {
    const name = nodeStr(key, "name");
    return name !== null
      ? { ok: true, name }
      : { ok: false, line: nodeLine(prop), reason: "unnamed identifier key" };
  }
  const lit = literalText(key);
  if (lit !== null) return { ok: true, name: lit };
  return {
    ok: false,
    line: nodeLine(prop),
    reason: `unsupported property key node ${kt}`,
  };
};

const TS_PARSER_OPTIONS: ParserOptions = {
  sourceType: "module",
  plugins: ["typescript", "jsx", "decorators-legacy"] as Array<ParserPlugin>,
  allowReturnOutsideFunction: false,
  errorRecovery: false,
};

interface ParsedFile {
  readonly path: string;
  readonly program: AstNode;
  readonly body: ReadonlyArray<AstNode>;
  readonly imports: ReadonlyMap<string, ImportBinding>;
  readonly topLevelConsts: ReadonlyMap<string, string>;
}

interface ImportBinding {
  readonly local: string;
  readonly imported: string;
  readonly source: string;
  readonly isType: boolean;
  readonly isNamespace: boolean;
  readonly line: number;
}

const KNOWN_EXTERNAL_MODULES: ReadonlySet<string> = new Set([
  "effect",
  "effect/Effect",
  "effect/Match",
  "effect/Schema",
  "effect/Data",
  "effect/Either",
  "effect/Result",
  "effect/Option",
]);

const collectImports = (
  body: ReadonlyArray<AstNode>
): Map<string, ImportBinding> => {
  const map = new Map<string, ImportBinding>();
  for (const stmt of body) {
    if (nodeType(stmt) !== "ImportDeclaration") continue;
    const srcNode = nodeChild(stmt, "source");
    const source = srcNode !== null ? nodeStr(srcNode, "value") : null;
    if (source === null) continue;
    const declIsType = stmt["importKind"] === "type";
    const line = nodeLine(stmt);
    for (const spec of nodeArray(stmt, "specifiers")) {
      const st = nodeType(spec);
      const localNode = nodeChild(spec, "local");
      const local = localNode !== null ? nodeStr(localNode, "name") : null;
      if (local === null) continue;
      if (st === "ImportSpecifier") {
        const importedNode = nodeChild(spec, "imported");
        const imported =
          importedNode !== null
            ? (nodeStr(importedNode, "name") ?? nodeStr(importedNode, "value"))
            : null;
        if (imported === null) continue;
        map.set(local, {
          local,
          imported,
          source,
          isType: declIsType || spec["importKind"] === "type",
          isNamespace: false,
          line,
        });
      } else if (st === "ImportDefaultSpecifier") {
        map.set(local, {
          local,
          imported: "default",
          source,
          isType: declIsType,
          isNamespace: false,
          line,
        });
      } else if (st === "ImportNamespaceSpecifier") {
        map.set(local, {
          local,
          imported: "*",
          source,
          isType: declIsType,
          isNamespace: true,
          line,
        });
      }
    }
  }
  return map;
};

const collectTopLevelConsts = (
  body: ReadonlyArray<AstNode>
): Map<string, string> => {
  const map = new Map<string, string>();
  for (const rawStmt of body) {
    const stmt =
      nodeType(rawStmt) === "ExportNamedDeclaration"
        ? nodeChild(rawStmt, "declaration")
        : rawStmt;
    if (stmt === null || nodeType(stmt) !== "VariableDeclaration") continue;
    if (stmt["kind"] !== "const") continue;
    for (const decl of nodeArray(stmt, "declarations")) {
      const id = nodeChild(decl, "id");
      if (id === null || nodeType(id) !== "Identifier") continue;
      const name = nodeStr(id, "name");
      if (name === null) continue;
      const lit = literalText(nodeChild(decl, "init"));
      if (lit !== null) map.set(name, lit);
    }
  }
  return map;
};

const parseSourceFile = (
  path: string,
  content: string
): Result.Result<ParsedFile, string> => {
  let ast: unknown;
  try {
    ast = parse(content, TS_PARSER_OPTIONS);
  } catch (err) {
    return Result.fail(
      `Failed to parse ${path}: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (!isNode(ast)) return Result.fail(`Invalid AST for ${path}`);
  const errors = ast["errors"];
  if (Arr.isArray(errors) && errors.length > 0)
    return Result.fail(`Syntax errors in ${path}`);
  const program = nodeChild(ast, "program");
  if (program === null) return Result.fail(`Missing program node in ${path}`);
  const body = nodeArray(program, "body");
  return Result.succeed({
    path,
    program,
    body,
    imports: collectImports(body),
    topLevelConsts: collectTopLevelConsts(body),
  });
};

const dirOf = (p: string): string => {
  const parts = Str.split("/")(p);
  if (parts.length <= 1) return "";
  return Arr.join("/")(parts.slice(0, -1));
};

const resolveRelativeImport = (
  fromFile: string,
  specifier: string,
  parsedFiles: ReadonlyMap<string, ParsedFile>
): string | null => {
  if (!Str.startsWith("./")(specifier) && !Str.startsWith("../")(specifier))
    return null;
  const baseDir = dirOf(fromFile);
  const combined =
    baseDir === ""
      ? Str.split("/")(specifier)
      : [...Str.split("/")(baseDir), ...Str.split("/")(specifier)];
  const resolved: Array<string> = [];
  for (const seg of combined) {
    if (seg === "" || seg === ".") continue;
    if (seg === "..") {
      if (resolved.length === 0) return null;
      resolved.pop();
      continue;
    }
    resolved.push(seg);
  }
  const base = Arr.join("/")(resolved);
  const candidates: Array<string> = [
    base,
    `${base}.ts`,
    `${base}.tsx`,
    `${base}.mts`,
    `${base}.cts`,
    `${base}/index.ts`,
  ];
  if (Str.endsWith(".js")(base))
    candidates.push(`${Str.slice(0, -3)(base)}.ts`);
  if (Str.endsWith(".mjs")(base))
    candidates.push(`${Str.slice(0, -4)(base)}.mts`);
  if (Str.endsWith(".cjs")(base))
    candidates.push(`${Str.slice(0, -4)(base)}.cts`);
  for (const c of candidates) {
    if (parsedFiles.has(c)) return c;
  }
  return null;
};

const exprPath = (raw: AstNode | null): string | null => {
  const n = unwrapExpr(raw);
  if (n === null) return null;
  const t = nodeType(n);
  if (t === "Identifier") return nodeStr(n, "name");
  if (t === "ThisExpression") return "this";
  if (t === "MemberExpression" || t === "OptionalMemberExpression") {
    const obj = exprPath(nodeChild(n, "object"));
    if (obj === null) return null;
    if (n["computed"] === true) {
      const lit = literalText(nodeChild(n, "property"));
      if (lit === null) return null;
      return `${obj}[${canonicalJson(lit)}]`;
    }
    const prop = nodeChild(n, "property");
    const name = prop !== null ? nodeStr(prop, "name") : null;
    if (name === null) return null;
    return `${obj}.${name}`;
  }
  return null;
};

const exprRootIdent = (raw: AstNode | null): string | null => {
  const n = unwrapExpr(raw);
  if (n === null) return null;
  const t = nodeType(n);
  if (t === "Identifier") return nodeStr(n, "name");
  if (t === "MemberExpression" || t === "OptionalMemberExpression")
    return exprRootIdent(nodeChild(n, "object"));
  return null;
};

const isConstantExpr = (
  raw: AstNode | null,
  consts: ReadonlyMap<string, string>
): boolean => {
  const n = unwrapExpr(raw);
  if (n === null) return false;
  if (literalText(n) !== null) return true;
  if (nodeType(n) === "Identifier") {
    const name = nodeStr(n, "name");
    return name !== null && consts.has(name);
  }
  return false;
};

const constantValueOf = (
  raw: AstNode | null,
  consts: ReadonlyMap<string, string>
): string | null => {
  const n = unwrapExpr(raw);
  if (n === null) return null;
  const lit = literalText(n);
  if (lit !== null) return lit;
  if (nodeType(n) === "Identifier") {
    const name = nodeStr(n, "name");
    if (name !== null) return consts.get(name) ?? null;
  }
  return null;
};

interface FoundFn {
  readonly name: string;
  readonly node: AstNode;
  readonly body: AstNode;
  readonly params: ReadonlyArray<AstNode>;
  readonly isGenerator: boolean;
  readonly isAsync: boolean;
}

const findFunctionInFile = (
  file: ParsedFile,
  fnName: string
): FoundFn | null => {
  const checkDecl = (stmt: AstNode): FoundFn | null => {
    const t = nodeType(stmt);
    if (t === "FunctionDeclaration") {
      const id = nodeChild(stmt, "id");
      const name = id !== null ? nodeStr(id, "name") : null;
      const body = nodeChild(stmt, "body");
      if (name === fnName && body !== null) {
        return {
          name,
          node: stmt,
          body,
          params: nodeArray(stmt, "params"),
          isGenerator: stmt["generator"] === true,
          isAsync: stmt["async"] === true,
        };
      }
    }
    if (t === "VariableDeclaration") {
      for (const decl of nodeArray(stmt, "declarations")) {
        const id = nodeChild(decl, "id");
        const name = id !== null ? nodeStr(id, "name") : null;
        if (name !== fnName) continue;
        const init = unwrapExpr(nodeChild(decl, "init"));
        if (init === null) continue;
        const it = nodeType(init);
        if (it === "ArrowFunctionExpression" || it === "FunctionExpression") {
          const body = nodeChild(init, "body");
          if (body !== null) {
            return {
              name,
              node: init,
              body,
              params: nodeArray(init, "params"),
              isGenerator: init["generator"] === true,
              isAsync: init["async"] === true,
            };
          }
        }
      }
    }
    return null;
  };

  for (const stmt of file.body) {
    const st = nodeType(stmt);
    if (st === "ExportNamedDeclaration" || st === "ExportDefaultDeclaration") {
      const decl = nodeChild(stmt, "declaration");
      if (decl !== null) {
        const found = checkDecl(decl);
        if (found !== null) return found;
      }
      continue;
    }
    const found = checkDecl(stmt);
    if (found !== null) return found;
  }
  return null;
};

const findExportedValueNode = (
  file: ParsedFile,
  name: string
): AstNode | null => {
  for (const stmt of file.body) {
    const st = nodeType(stmt);
    const inner =
      st === "ExportNamedDeclaration" ? nodeChild(stmt, "declaration") : stmt;
    if (inner === null) continue;
    if (nodeType(inner) === "VariableDeclaration") {
      for (const decl of nodeArray(inner, "declarations")) {
        const id = nodeChild(decl, "id");
        if (id !== null && nodeStr(id, "name") === name) {
          return unwrapExpr(nodeChild(decl, "init"));
        }
      }
    }
  }
  return null;
};

const checkForbiddenSyntaxInNode = (
  root: AstNode,
  file: ParsedFile,
  target: string,
  violations: Array<ResourceOutcomeFinding>,
  unchecked: Array<UncheckedItemRecord>
): boolean => {
  let bad = false;
  const walk = (n: AstNode, depth: number): void => {
    if (depth > MAX_AST_DEPTH) {
      bad = true;
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        message: `AST nesting exceeded ${String(MAX_AST_DEPTH)} in ${file.path}:${String(nodeLine(n))}`,
      });
      unchecked.push({
        target,
        reason: `AST depth limit exceeded in ${file.path}:${String(nodeLine(n))}`,
      });
      return;
    }
    const t = nodeType(n);
    if (t === "WithStatement") {
      bad = true;
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        symbol: "with",
        message: `Unfollowable with statement at ${file.path}:${String(nodeLine(n))}`,
      });
      unchecked.push({
        target,
        reason: `with statement at ${file.path}:${String(nodeLine(n))}`,
      });
      return;
    }
    if (t === "CallExpression" || t === "NewExpression") {
      const callee = unwrapExpr(nodeChild(n, "callee"));
      if (callee !== null && nodeType(callee) === "Identifier") {
        const cn = nodeStr(callee, "name");
        if (cn === "eval" || cn === "Function") {
          bad = true;
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(n),
            symbol: cn,
            message: `Unfollowable dynamic ${cn} at ${file.path}:${String(nodeLine(n))}`,
          });
          unchecked.push({
            target,
            reason: `dynamic ${cn} at ${file.path}:${String(nodeLine(n))}`,
          });
          return;
        }
      }
    }
    for (const key of Rec.keys(n)) {
      if (
        key === "loc" ||
        key === "start" ||
        key === "end" ||
        key === "leadingComments" ||
        key === "trailingComments" ||
        key === "innerComments"
      )
        continue;
      const val = n[key];
      if (isNode(val)) walk(val, depth + 1);
      else if (Arr.isArray(val)) {
        for (const el of val) {
          if (isNode(el)) walk(el, depth + 1);
        }
      }
    }
  };
  walk(root, 0);
  return bad;
};

const isEffectHelperImport = (
  file: ParsedFile,
  ident: string,
  expectedNames: ReadonlyArray<string>
): boolean => {
  const imp = file.imports.get(ident);
  if (imp === undefined) return false;
  if (!KNOWN_EXTERNAL_MODULES.has(imp.source)) return false;
  return Arr.contains(expectedNames, imp.imported);
};

const matchesEffectMember = (
  file: ParsedFile,
  callee: AstNode,
  namespaceNames: ReadonlyArray<string>,
  methodNames: ReadonlyArray<string>
): boolean => {
  const c = unwrapExpr(callee);
  if (c === null) return false;
  const t = nodeType(c);
  if (t === "Identifier") {
    const name = nodeStr(c, "name");
    if (name === null) return false;
    return (
      Arr.contains(methodNames, name) &&
      (isEffectHelperImport(file, name, methodNames) || !file.imports.has(name))
    );
  }
  if (t === "MemberExpression" || t === "OptionalMemberExpression") {
    if (c["computed"] === true) return false;
    const obj = unwrapExpr(nodeChild(c, "object"));
    const prop = nodeChild(c, "property");
    const objName =
      obj !== null && nodeType(obj) === "Identifier"
        ? nodeStr(obj, "name")
        : null;
    const propName = prop !== null ? nodeStr(prop, "name") : null;
    if (objName === null || propName === null) return false;
    if (!Arr.contains(methodNames, propName)) return false;
    if (Arr.contains(namespaceNames, objName)) return true;
    const imp = file.imports.get(objName);
    if (
      imp !== undefined &&
      KNOWN_EXTERNAL_MODULES.has(imp.source) &&
      (imp.isNamespace || Arr.contains(namespaceNames, imp.imported))
    ) {
      return true;
    }
  }
  return false;
};

const DEFAULT_TABLE_FACTORIES: ReadonlyArray<string> = [
  "pgTable",
  "sqliteTable",
  "mysqlTable",
  "defineTable",
  "defineStore",
  "defineBucket",
];

const DEFAULT_DELETE_CALLEES: ReadonlyArray<string> = [
  "delete",
  "remove",
  "destroy",
  "drop",
  "truncate",
  "erase",
  "purge",
  "del",
  "deleteMany",
  "deleteOne",
  "deleteByScope",
  "deleteWhere",
];

const DEFAULT_ACCESS_METHODS: ReadonlyArray<string> = [
  "select",
  "insert",
  "update",
  "delete",
  "query",
  "get",
  "put",
  "set",
  "read",
  "write",
  "find",
  "findMany",
  "findOne",
  "findFirst",
  "create",
  "upsert",
  "remove",
  "destroy",
  "erase",
  "purge",
  "del",
  "deleteMany",
  "deleteOne",
  "deleteByScope",
  "deleteWhere",
  "list",
  "head",
  "fetch",
];

const extractResourcesFromSource = (
  decl: ResourceSourceDecl,
  file: ParsedFile,
  violations: Array<ResourceOutcomeFinding>,
  unchecked: Array<UncheckedItemRecord>
): ReadonlyArray<string> | null => {
  const found: Array<string> = [];
  const target = `resourceSource:${decl.path}`;

  if (decl.kind === "table-factory") {
    const factories = new Set(decl.factoryNames ?? DEFAULT_TABLE_FACTORIES);
    const visit = (n: AstNode): void => {
      if (nodeType(n) === "CallExpression") {
        const callee = unwrapExpr(nodeChild(n, "callee"));
        let isFactory = false;
        if (callee !== null && nodeType(callee) === "Identifier") {
          const cn = nodeStr(callee, "name");
          if (cn !== null && factories.has(cn)) isFactory = true;
        }
        if (isFactory) {
          const args = nodeArray(n, "arguments");
          const first = args[0];
          const lit = first !== undefined ? literalText(first) : null;
          if (lit === null) {
            violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: nodeLine(n),
              message: `Computed or missing resource name in table factory call at ${file.path}:${String(nodeLine(n))}`,
            });
            unchecked.push({
              target,
              reason: `computed resource name at ${file.path}:${String(nodeLine(n))}`,
            });
            return;
          }
          found.push(lit);
        }
      }
      for (const key of Rec.keys(n)) {
        if (key === "loc" || key === "start" || key === "end") continue;
        const v = n[key];
        if (isNode(v)) visit(v);
        else if (Arr.isArray(v)) {
          for (const el of v) {
            if (isNode(el)) visit(el);
          }
        }
      }
    };
    visit(file.program);
    return sortStrings(Arr.dedupe(found));
  }

  if (decl.kind === "const-array") {
    const exportName = decl.exportName ?? "RESOURCES";
    const init = findExportedValueNode(file, exportName);
    if (init === null || nodeType(init) !== "ArrayExpression") {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: exportName,
        message: `Expected exported array ${exportName} in ${file.path}`,
      });
      unchecked.push({
        target,
        reason: `missing or non-array export ${exportName} in ${file.path}`,
      });
      return null;
    }
    for (const el of nodeArray(init, "elements")) {
      const lit = literalText(el);
      if (lit === null) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: nodeLine(el),
          message: `Computed or spread element in ${exportName} at ${file.path}:${String(nodeLine(el))}`,
        });
        unchecked.push({
          target,
          reason: `computed element in ${exportName} at ${file.path}:${String(nodeLine(el))}`,
        });
        return null;
      }
      found.push(lit);
    }
    return sortStrings(Arr.dedupe(found));
  }

  if (decl.kind === "const-object") {
    const exportName = decl.exportName ?? "RESOURCES";
    const init = findExportedValueNode(file, exportName);
    if (init === null || nodeType(init) !== "ObjectExpression") {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: exportName,
        message: `Expected exported object ${exportName} in ${file.path}`,
      });
      unchecked.push({
        target,
        reason: `missing or non-object export ${exportName} in ${file.path}`,
      });
      return null;
    }
    for (const prop of nodeArray(init, "properties")) {
      if (nodeType(prop) === "SpreadElement") {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: nodeLine(prop),
          message: `Spread element in ${exportName} at ${file.path}:${String(nodeLine(prop))}`,
        });
        unchecked.push({
          target,
          reason: `spread element in ${exportName} at ${file.path}:${String(nodeLine(prop))}`,
        });
        return null;
      }
      const pk = propKeyName(prop);
      if (!pk.ok) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: pk.line,
          message: `Unfollowable property in ${exportName} at ${file.path}:${String(pk.line)}: ${pk.reason}`,
        });
        unchecked.push({
          target,
          reason: `${pk.reason} at ${file.path}:${String(pk.line)}`,
        });
        return null;
      }
      found.push(pk.name);
    }
    return sortStrings(Arr.dedupe(found));
  }

  const enumName = decl.exportName ?? "Resource";
  for (const rawStmt of file.body) {
    const stmt =
      nodeType(rawStmt) === "ExportNamedDeclaration"
        ? nodeChild(rawStmt, "declaration")
        : rawStmt;
    if (stmt === null || nodeType(stmt) !== "TSEnumDeclaration") continue;
    const id = nodeChild(stmt, "id");
    if (id === null || nodeStr(id, "name") !== enumName) continue;
    const enumBody = nodeChild(stmt, "body");
    const enumMembers =
      enumBody !== null
        ? nodeArray(enumBody, "members")
        : nodeArray(stmt, "members");
    for (const member of enumMembers) {
      const mInit = nodeChild(member, "initializer");
      if (mInit !== null) {
        const lit = literalText(mInit);
        if (lit === null) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(member),
            message: `Computed enum initializer in ${enumName} at ${file.path}:${String(nodeLine(member))}`,
          });
          unchecked.push({
            target,
            reason: `computed enum initializer at ${file.path}:${String(nodeLine(member))}`,
          });
          return null;
        }
        found.push(lit);
      } else {
        const mid = nodeChild(member, "id");
        const mname =
          mid !== null ? (nodeStr(mid, "name") ?? nodeStr(mid, "value")) : null;
        if (mname === null) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(member),
            message: `Unnamed enum member in ${enumName} at ${file.path}:${String(nodeLine(member))}`,
          });
          return null;
        }
        found.push(mname);
      }
    }
    return sortStrings(Arr.dedupe(found));
  }
  violations.push({
    code: "unfollowable-construct",
    target,
    file: file.path,
    symbol: enumName,
    message: `Expected enum ${enumName} in ${file.path}`,
  });
  unchecked.push({
    target,
    reason: `missing enum ${enumName} in ${file.path}`,
  });
  return null;
};

interface CallInfo {
  readonly calleeName: string;
  readonly objectName: string | null;
  readonly isMember: boolean;
  readonly computed: boolean;
  readonly args: ReadonlyArray<AstNode>;
  readonly node: AstNode;
  readonly line: number;
}

const inspectCall = (node: AstNode): CallInfo | null => {
  if (
    nodeType(node) !== "CallExpression" &&
    nodeType(node) !== "OptionalCallExpression"
  )
    return null;
  const callee = unwrapExpr(nodeChild(node, "callee"));
  if (callee === null) return null;
  const args = nodeArray(node, "arguments");
  const ct = nodeType(callee);
  if (ct === "Identifier") {
    const name = nodeStr(callee, "name");
    if (name === null) return null;
    return {
      calleeName: name,
      objectName: null,
      isMember: false,
      computed: false,
      args,
      node,
      line: nodeLine(node),
    };
  }
  if (ct === "MemberExpression" || ct === "OptionalMemberExpression") {
    const objName = exprPath(nodeChild(callee, "object"));
    if (callee["computed"] === true) {
      const lit = literalText(nodeChild(callee, "property"));
      if (lit === null) {
        return {
          calleeName: "<computed>",
          objectName: objName,
          isMember: true,
          computed: true,
          args,
          node,
          line: nodeLine(node),
        };
      }
      return {
        calleeName: lit,
        objectName: objName,
        isMember: true,
        computed: false,
        args,
        node,
        line: nodeLine(node),
      };
    }
    const prop = nodeChild(callee, "property");
    const propName = prop !== null ? nodeStr(prop, "name") : null;
    if (propName === null) return null;
    return {
      calleeName: propName,
      objectName: objName,
      isMember: true,
      computed: false,
      args,
      node,
      line: nodeLine(node),
    };
  }
  return null;
};

const isResourceMatch = (
  expr: AstNode | null,
  resourceNames: ReadonlySet<string>
): boolean => {
  const n = unwrapExpr(expr);
  if (n === null) return false;
  if (nodeType(n) === "Identifier") {
    const name = nodeStr(n, "name");
    return name !== null && resourceNames.has(name);
  }
  const lit = literalText(n);
  if (lit !== null && resourceNames.has(lit)) return true;
  if (
    nodeType(n) === "MemberExpression" ||
    nodeType(n) === "OptionalMemberExpression"
  ) {
    if (n["computed"] === false) {
      const prop = nodeChild(n, "property");
      const pn = prop !== null ? nodeStr(prop, "name") : null;
      if (pn !== null && resourceNames.has(pn)) return true;
    }
    const root = exprRootIdent(n);
    if (root !== null && resourceNames.has(root)) return true;
  }
  return false;
};

const callTargetsResource = (
  call: CallInfo,
  resourceNames: ReadonlySet<string>,
  accessMethods: ReadonlySet<string>
): boolean => {
  if (call.computed) return false;
  if (
    call.isMember &&
    call.objectName !== null &&
    Arr.some(Str.split(".")(call.objectName), (seg) =>
      resourceNames.has(seg)
    ) &&
    accessMethods.has(call.calleeName)
  ) {
    return true;
  }
  if (accessMethods.has(call.calleeName) && call.args.length > 0) {
    if (isResourceMatch(call.args[0] ?? null, resourceNames)) return true;
  }
  if (
    !call.isMember &&
    accessMethods.has(call.calleeName) &&
    Arr.some(call.args, (a) => isResourceMatch(a, resourceNames))
  ) {
    return true;
  }
  return false;
};

const extractAccessScopeArg = (
  call: CallInfo,
  resourceNames: ReadonlySet<string>,
  declaredScopeName: string | undefined,
  consts: ReadonlyMap<string, string>,
  aliases: ReadonlyMap<string, string>
): {
  readonly scopeKey: string | null;
  readonly isConstant: boolean;
  readonly line: number;
} => {
  const candidates =
    call.isMember &&
    call.objectName !== null &&
    Arr.some(Str.split(".")(call.objectName), (seg) => resourceNames.has(seg))
      ? call.args
      : call.args.slice(1);
  if (candidates.length === 0) {
    return { scopeKey: null, isConstant: false, line: call.line };
  }
  const resolveExpr = (
    expr: AstNode
  ): { readonly key: string | null; readonly isConstant: boolean } => {
    const u = unwrapExpr(expr);
    if (u === null) return { key: null, isConstant: false };
    if (isConstantExpr(u, consts)) {
      return { key: constantValueOf(u, consts), isConstant: true };
    }
    const p = exprPath(u);
    if (p !== null) {
      return { key: aliases.get(p) ?? p, isConstant: false };
    }
    return { key: null, isConstant: false };
  };

  for (const arg of candidates) {
    const u = unwrapExpr(arg);
    if (u !== null && nodeType(u) === "ObjectExpression") {
      for (const prop of nodeArray(u, "properties")) {
        if (nodeType(prop) !== "ObjectProperty") continue;
        const pk = propKeyName(prop);
        if (!pk.ok) continue;
        if (
          pk.name === "scope" ||
          pk.name === "scopeId" ||
          (declaredScopeName !== undefined && pk.name === declaredScopeName) ||
          Str.endsWith("Id")(pk.name)
        ) {
          const val = nodeChild(prop, "value");
          if (val !== null) {
            const resolved = resolveExpr(val);
            if (resolved.key !== null || resolved.isConstant) {
              return {
                scopeKey: resolved.key,
                isConstant: resolved.isConstant,
                line: call.line,
              };
            }
          }
        }
      }
      continue;
    }
    const resolved = resolveExpr(arg);
    if (resolved.key !== null || resolved.isConstant) {
      return {
        scopeKey: resolved.key,
        isConstant: resolved.isConstant,
        line: call.line,
      };
    }
  }
  return { scopeKey: null, isConstant: false, line: call.line };
};

interface GuardFact {
  readonly scopeKey: string | null;
  readonly isConstant: boolean;
  readonly refusalRespected: boolean;
  readonly line: number;
}

interface PendingGuard {
  readonly varName: string;
  readonly fact: GuardFact;
}

interface GuardFlowState {
  readonly terminated: boolean;
  mustGuards: Array<GuardFact>;
  readonly pendingGuards: Map<string, PendingGuard>;
  readonly consts: Map<string, string>;
  readonly aliases: Map<string, string>;
}

const cloneFlowState = (s: GuardFlowState): GuardFlowState => ({
  terminated: s.terminated,
  mustGuards: [...s.mustGuards],
  pendingGuards: new Map(s.pendingGuards),
  consts: new Map(s.consts),
  aliases: new Map(s.aliases),
});

const intersectGuards = (
  a: ReadonlyArray<GuardFact>,
  b: ReadonlyArray<GuardFact>
): Array<GuardFact> => {
  const out: Array<GuardFact> = [];
  for (const ga of a) {
    const match = Arr.findFirst(
      b,
      (gb) =>
        ga.scopeKey === gb.scopeKey &&
        ga.isConstant === gb.isConstant &&
        ga.refusalRespected === gb.refusalRespected
    );
    if (Option.isSome(match)) out.push(ga);
  }
  return out;
};

const guardKey = (g: GuardFact): string =>
  `${g.scopeKey ?? "<unknown>"}:${String(g.isConstant)}:${String(g.refusalRespected)}`;

const mergeFlowStates = (
  states: ReadonlyArray<GuardFlowState>
): GuardFlowState => {
  const live = Arr.filter(states, (s) => !s.terminated);
  if (live.length === 0) {
    const first = states[0];
    return {
      terminated: true,
      mustGuards: [],
      pendingGuards: new Map(),
      consts:
        first !== undefined
          ? new Map<string, string>(first.consts)
          : new Map<string, string>(),
      aliases:
        first !== undefined
          ? new Map<string, string>(first.aliases)
          : new Map<string, string>(),
    };
  }
  const first = live[0];
  if (first === undefined) {
    return {
      terminated: true,
      mustGuards: [],
      pendingGuards: new Map(),
      consts: new Map(),
      aliases: new Map(),
    };
  }
  let mergedGuards = first.mustGuards;
  const mergedPending = new Map<string, PendingGuard>(first.pendingGuards);
  const mergedConsts = new Map<string, string>(first.consts);
  const mergedAliases = new Map<string, string>(first.aliases);
  for (let i = 1; i < live.length; i += 1) {
    const s = live[i];
    if (s === undefined) continue;
    mergedGuards = intersectGuards(mergedGuards, s.mustGuards);
    for (const [k, v] of mergedPending) {
      const other = s.pendingGuards.get(k);
      if (other === undefined || guardKey(other.fact) !== guardKey(v.fact)) {
        mergedPending.delete(k);
      }
    }
    for (const [k, v] of mergedConsts) {
      if (s.consts.get(k) !== v) mergedConsts.delete(k);
    }
    for (const [k, v] of mergedAliases) {
      if (s.aliases.get(k) !== v) mergedAliases.delete(k);
    }
  }
  return {
    terminated: false,
    mustGuards: mergedGuards,
    pendingGuards: mergedPending,
    consts: mergedConsts,
    aliases: mergedAliases,
  };
};

const statementAlwaysTerminates = (stmt: AstNode | null): boolean => {
  if (stmt === null) return false;
  const t = nodeType(stmt);
  if (t === "ReturnStatement" || t === "ThrowStatement") return true;
  if (t === "BlockStatement") {
    for (const s of nodeArray(stmt, "body")) {
      if (statementAlwaysTerminates(s)) return true;
    }
    return false;
  }
  if (t === "IfStatement") {
    const alt = nodeChild(stmt, "alternate");
    if (alt === null) return false;
    return (
      statementAlwaysTerminates(nodeChild(stmt, "consequent")) &&
      statementAlwaysTerminates(alt)
    );
  }
  return false;
};

const isGuardRefusalTest = (
  test: AstNode,
  pendingGuards: ReadonlyMap<string, PendingGuard>,
  guardFnName: string,
  guardMode: ResourceGuardMode,
  scopeArgIndex: number,
  consts: ReadonlyMap<string, string>,
  aliases: ReadonlyMap<string, string>
): {
  readonly kind: "refuse-on-true" | "refuse-on-false";
  readonly fact: GuardFact;
} | null => {
  const u = unwrapExpr(test);
  if (u === null) return null;
  const ut = nodeType(u);

  const inspectDirectCall = (expr: AstNode): GuardFact | null => {
    const inner = unwrapExpr(expr);
    if (inner === null) return null;
    const callExpr =
      nodeType(inner) === "AwaitExpression"
        ? unwrapExpr(nodeChild(inner, "argument"))
        : inner;
    if (callExpr === null) return null;
    const ci = inspectCall(callExpr);
    if (ci === null || ci.calleeName !== guardFnName || ci.computed)
      return null;
    const arg = ci.args[scopeArgIndex];
    if (arg === undefined) {
      return {
        scopeKey: null,
        isConstant: false,
        refusalRespected: true,
        line: ci.line,
      };
    }
    const isConst = isConstantExpr(arg, consts);
    const key = isConst
      ? constantValueOf(arg, consts)
      : (() => {
          const p = exprPath(arg);
          return p !== null ? (aliases.get(p) ?? p) : null;
        })();
    return {
      scopeKey: key,
      isConstant: isConst,
      refusalRespected: true,
      line: ci.line,
    };
  };

  if (ut === "UnaryExpression" && nodeStr(u, "operator") === "!") {
    const arg = unwrapExpr(nodeChild(u, "argument"));
    if (arg !== null && nodeType(arg) === "Identifier") {
      const name = nodeStr(arg, "name");
      const pg = name !== null ? pendingGuards.get(name) : undefined;
      if (pg !== undefined) {
        return {
          kind: "refuse-on-true",
          fact: { ...pg.fact, refusalRespected: true },
        };
      }
    }
    if (arg !== null && nodeType(arg) === "MemberExpression") {
      const obj = unwrapExpr(nodeChild(arg, "object"));
      const prop = nodeChild(arg, "property");
      const oname =
        obj !== null && nodeType(obj) === "Identifier"
          ? nodeStr(obj, "name")
          : null;
      const pname = prop !== null ? nodeStr(prop, "name") : null;
      const pg = oname !== null ? pendingGuards.get(oname) : undefined;
      if (
        pg !== undefined &&
        (pname === "ok" || pname === "allowed" || pname === "valid")
      ) {
        return {
          kind: "refuse-on-true",
          fact: { ...pg.fact, refusalRespected: true },
        };
      }
    }
    if (arg !== null && guardMode !== "effect") {
      const direct = inspectDirectCall(arg);
      if (direct !== null) return { kind: "refuse-on-true", fact: direct };
    }
  }

  if (ut === "Identifier") {
    const name = nodeStr(u, "name");
    const pg = name !== null ? pendingGuards.get(name) : undefined;
    if (pg !== undefined) {
      return {
        kind: "refuse-on-false",
        fact: { ...pg.fact, refusalRespected: true },
      };
    }
  }

  if (ut === "MemberExpression") {
    const obj = unwrapExpr(nodeChild(u, "object"));
    const prop = nodeChild(u, "property");
    const oname =
      obj !== null && nodeType(obj) === "Identifier"
        ? nodeStr(obj, "name")
        : null;
    const pname = prop !== null ? nodeStr(prop, "name") : null;
    const pg = oname !== null ? pendingGuards.get(oname) : undefined;
    if (
      pg !== undefined &&
      (pname === "ok" || pname === "allowed" || pname === "valid")
    ) {
      return {
        kind: "refuse-on-false",
        fact: { ...pg.fact, refusalRespected: true },
      };
    }
  }

  if (ut === "CallExpression") {
    const ci = inspectCall(u);
    if (ci !== null && ci.args.length === 1) {
      const arg0 = unwrapExpr(ci.args[0] ?? null);
      const aname =
        arg0 !== null && nodeType(arg0) === "Identifier"
          ? nodeStr(arg0, "name")
          : null;
      const pg = aname !== null ? pendingGuards.get(aname) : undefined;
      if (pg !== undefined) {
        if (
          ci.calleeName === "isFailure" ||
          ci.calleeName === "isLeft" ||
          ci.calleeName === "isErr" ||
          ci.calleeName === "isNone"
        ) {
          return {
            kind: "refuse-on-true",
            fact: { ...pg.fact, refusalRespected: true },
          };
        }
        if (
          ci.calleeName === "isSuccess" ||
          ci.calleeName === "isRight" ||
          ci.calleeName === "isOk" ||
          ci.calleeName === "isSome"
        ) {
          return {
            kind: "refuse-on-false",
            fact: { ...pg.fact, refusalRespected: true },
          };
        }
      }
    }
    if (guardMode !== "effect") {
      const direct = inspectDirectCall(u);
      if (direct !== null) return { kind: "refuse-on-false", fact: direct };
    }
  }

  if (ut === "BinaryExpression") {
    const op = nodeStr(u, "operator");
    if (op === "===" || op === "==") {
      const left = unwrapExpr(nodeChild(u, "left"));
      const right = unwrapExpr(nodeChild(u, "right"));
      const checkPair = (a: AstNode | null, b: AstNode | null) => {
        if (a === null || b === null) return null;
        if (nodeType(a) === "MemberExpression") {
          const obj = unwrapExpr(nodeChild(a, "object"));
          const prop = nodeChild(a, "property");
          const oname =
            obj !== null && nodeType(obj) === "Identifier"
              ? nodeStr(obj, "name")
              : null;
          const pname = prop !== null ? nodeStr(prop, "name") : null;
          const pg = oname !== null ? pendingGuards.get(oname) : undefined;
          const lit = literalText(b);
          if (pg !== undefined && pname === "_tag" && lit !== null) {
            if (
              lit === "Failure" ||
              lit === "Err" ||
              lit === "Left" ||
              lit === "Denied"
            ) {
              return {
                kind: "refuse-on-true" as const,
                fact: { ...pg.fact, refusalRespected: true },
              };
            }
            if (
              lit === "Success" ||
              lit === "Ok" ||
              lit === "Right" ||
              lit === "Allowed"
            ) {
              return {
                kind: "refuse-on-false" as const,
                fact: { ...pg.fact, refusalRespected: true },
              };
            }
          }
        }
        return null;
      };
      return checkPair(left, right) ?? checkPair(right, left);
    }
  }

  return null;
};

const containsGuardCall = (
  node: AstNode | null,
  guardFnName: string
): boolean => {
  if (node === null) return false;
  let found = false;
  const walk = (n: AstNode): void => {
    if (found) return;
    const ci = inspectCall(n);
    if (ci !== null && ci.calleeName === guardFnName) {
      found = true;
      return;
    }
    for (const key of Rec.keys(n)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      const v = n[key];
      if (isNode(v)) walk(v);
      else if (Arr.isArray(v)) {
        for (const el of v) {
          if (isNode(el)) walk(el);
        }
      }
    }
  };
  walk(node);
  return found;
};

const isEffectIgnoredWrapper = (
  expr: AstNode,
  guardFnName: string
): boolean => {
  const u = unwrapExpr(expr);
  if (u === null) return false;
  const ci = inspectCall(u);
  if (ci === null) return false;
  if (
    ci.calleeName === "ignore" ||
    ci.calleeName === "catchAll" ||
    ci.calleeName === "catchAllDefect" ||
    ci.calleeName === "orElseSucceed"
  ) {
    if (Arr.some(ci.args, (a) => containsGuardCall(a, guardFnName)))
      return true;
  }
  if (ci.calleeName === "pipe") {
    const hasGuardBase =
      ci.args.length > 0 && containsGuardCall(ci.args[0] ?? null, guardFnName);
    if (hasGuardBase) {
      for (const arg of ci.args.slice(1)) {
        const aci = inspectCall(arg);
        if (
          aci !== null &&
          (aci.calleeName === "ignore" ||
            aci.calleeName === "catchAll" ||
            aci.calleeName === "orElseSucceed" ||
            aci.calleeName === "orElse")
        ) {
          return true;
        }
        const p = exprPath(arg);
        if (p !== null && (p === "ignore" || Str.endsWith(".ignore")(p))) {
          return true;
        }
      }
    }
  }
  return false;
};

const analyzeResourceFunction = (params: {
  readonly resource: ResourceEntry;
  readonly fnRef: ResourceFunctionRef;
  readonly file: ParsedFile;
  readonly fn: FoundFn;
  readonly resourceNames: ReadonlySet<string>;
  readonly accessMethods: ReadonlySet<string>;
  readonly violations: Array<ResourceOutcomeFinding>;
  readonly unchecked: Array<UncheckedItemRecord>;
}): void => {
  const { resource, fnRef, file, fn, resourceNames, accessMethods } = params;
  const target = `${resource.id}:${fnRef.file}#${fnRef.fn}`;
  const guardMode: ResourceGuardMode = resource.guard.mode ?? "throws";
  const scopeArgIndex = resource.guard.scopeArgIndex ?? 0;

  if (
    checkForbiddenSyntaxInNode(
      fn.body,
      file,
      target,
      params.violations,
      params.unchecked
    )
  ) {
    return;
  }

  const checkAccess = (
    call: CallInfo,
    state: GuardFlowState,
    hasGuardLaterInBlock: boolean
  ): void => {
    if (call.computed) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: call.line,
        message: `Computed member access at ${file.path}:${String(call.line)} cannot be verified`,
      });
      params.unchecked.push({
        target,
        reason: `computed member access at ${file.path}:${String(call.line)}`,
      });
      return;
    }

    for (const arg of call.args) {
      const u = unwrapExpr(arg);
      if (u !== null && nodeType(u) === "Identifier") {
        const an = nodeStr(u, "name");
        if (an !== null && file.imports.has(an)) {
          const imp = file.imports.get(an);
          if (imp !== undefined && !KNOWN_EXTERNAL_MODULES.has(imp.source)) {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: call.line,
              symbol: an,
              message: `Callback or value ${an} imported from ${imp.source} leaves ${file.path}:${String(call.line)}`,
            });
            params.unchecked.push({
              target,
              reason: `imported callback ${an} at ${file.path}:${String(call.line)}`,
            });
            return;
          }
        }
      }
    }

    const accessScope = extractAccessScopeArg(
      call,
      resourceNames,
      fnRef.scopeParam,
      state.consts,
      state.aliases
    );

    if (state.mustGuards.length === 0) {
      for (const pg of state.pendingGuards.values()) {
        params.violations.push({
          code: "resource-guard-result-ignored",
          target,
          file: file.path,
          line: pg.fact.line,
          symbol: resource.guard.fn,
          message: `Guard ${resource.guard.fn} result ${pg.varName} is not checked before accessing ${resource.id} at ${file.path}:${String(call.line)}`,
        });
        return;
      }
      if (accessScope.isConstant) {
        params.violations.push({
          code: "resource-constant-scope",
          target,
          file: file.path,
          line: accessScope.line,
          symbol: accessScope.scopeKey ?? "<literal>",
          message: `Resource ${resource.id} accessed with constant scope at ${file.path}:${String(call.line)}`,
        });
      }
      if (hasGuardLaterInBlock) {
        params.violations.push({
          code: "resource-guard-after-access",
          target,
          file: file.path,
          line: call.line,
          symbol: resource.guard.fn,
          message: `Guard ${resource.guard.fn} runs after access to ${resource.id} at ${file.path}:${String(call.line)}`,
        });
      } else {
        params.violations.push({
          code: "resource-unguarded-access",
          target,
          file: file.path,
          line: call.line,
          symbol: resource.id,
          message: `Resource ${resource.id} accessed without dominating guard ${resource.guard.fn} at ${file.path}:${String(call.line)}`,
        });
      }
      return;
    }

    const respected = Arr.filter(state.mustGuards, (g) => g.refusalRespected);
    if (respected.length === 0) {
      const first = state.mustGuards[0];
      params.violations.push({
        code: "resource-guard-result-ignored",
        target,
        file: file.path,
        line: first?.line ?? call.line,
        symbol: resource.guard.fn,
        message: `Guard ${resource.guard.fn} refusal is ignored before accessing ${resource.id} at ${file.path}:${String(call.line)}`,
      });
      return;
    }

    const anyConstGuard = Arr.some(respected, (g) => g.isConstant);
    if (anyConstGuard || accessScope.isConstant) {
      params.violations.push({
        code: "resource-constant-scope",
        target,
        file: file.path,
        line: call.line,
        symbol: accessScope.scopeKey ?? respected[0]?.scopeKey ?? "<literal>",
        message: `Constant scope used with ${resource.id} at ${file.path}:${String(call.line)}`,
      });
      return;
    }

    const matching = Arr.filter(
      respected,
      (g) =>
        g.scopeKey !== null &&
        accessScope.scopeKey !== null &&
        g.scopeKey === accessScope.scopeKey
    );
    if (matching.length === 0) {
      params.violations.push({
        code: "resource-guard-scope-mismatch",
        target,
        file: file.path,
        line: call.line,
        symbol: accessScope.scopeKey ?? "<missing>",
        message: `Guard ${resource.guard.fn} scope (${respected[0]?.scopeKey ?? "<missing>"}) does not match access scope (${accessScope.scopeKey ?? "<missing>"}) for ${resource.id} at ${file.path}:${String(call.line)}`,
      });
      return;
    }

    if (
      fnRef.scopeParam !== undefined &&
      accessScope.scopeKey !== null &&
      accessScope.scopeKey !== fnRef.scopeParam &&
      !Str.startsWith(`${fnRef.scopeParam}.`)(accessScope.scopeKey)
    ) {
      params.violations.push({
        code: "resource-guard-scope-mismatch",
        target,
        file: file.path,
        line: call.line,
        symbol: accessScope.scopeKey,
        message: `Guard and access use ${accessScope.scopeKey} instead of declared scope parameter ${fnRef.scopeParam} for ${resource.id} at ${file.path}:${String(call.line)}`,
      });
    }
  };

  const inspectExprForCalls = (
    expr: AstNode | null,
    state: GuardFlowState,
    hasGuardLater: boolean,
    inYield: boolean,
    inSwallowingTry: boolean,
    assignedToVar: string | null
  ): GuardFlowState => {
    const u = unwrapExpr(expr);
    if (u === null) return state;
    const t = nodeType(u);

    if (t === "YieldExpression" && u["delegate"] === true) {
      const arg = unwrapExpr(nodeChild(u, "argument"));
      if (arg !== null && isEffectIgnoredWrapper(arg, resource.guard.fn)) {
        const next = cloneFlowState(state);
        next.mustGuards.push({
          scopeKey: null,
          isConstant: false,
          refusalRespected: false,
          line: nodeLine(u),
        });
        return next;
      }
      return inspectExprForCalls(
        arg,
        state,
        hasGuardLater,
        true,
        inSwallowingTry,
        assignedToVar
      );
    }

    if (t === "AwaitExpression") {
      return inspectExprForCalls(
        nodeChild(u, "argument"),
        state,
        hasGuardLater,
        inYield,
        inSwallowingTry,
        assignedToVar
      );
    }

    if (isEffectIgnoredWrapper(u, resource.guard.fn)) {
      const next = cloneFlowState(state);
      next.mustGuards.push({
        scopeKey: null,
        isConstant: false,
        refusalRespected: false,
        line: nodeLine(u),
      });
      return next;
    }

    if (t === "AssignmentExpression") {
      const right = inspectExprForCalls(
        nodeChild(u, "right"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      const next = cloneFlowState(right);
      const leftPath = exprPath(nodeChild(u, "left"));
      if (leftPath !== null) {
        next.consts.delete(leftPath);
        next.aliases.delete(leftPath);
        const filtered = Arr.filter(
          next.mustGuards,
          (g) => g.scopeKey !== leftPath
        );
        return { ...next, mustGuards: filtered };
      }
      return next;
    }

    if (t === "UpdateExpression") {
      const argPath = exprPath(nodeChild(u, "argument"));
      if (argPath !== null) {
        const next = cloneFlowState(state);
        next.consts.delete(argPath);
        next.aliases.delete(argPath);
        return {
          ...next,
          mustGuards: Arr.filter(
            next.mustGuards,
            (g) => g.scopeKey !== argPath
          ),
        };
      }
      return state;
    }

    const ci = inspectCall(u);
    if (ci !== null) {
      if (ci.computed && ci.objectName !== null) {
        const segs = Str.split(".")(ci.objectName);
        if (Arr.some(segs, (s) => resourceNames.has(s))) {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: ci.line,
            message: `Computed call on resource ${ci.objectName} at ${file.path}:${String(ci.line)}`,
          });
          params.unchecked.push({
            target,
            reason: `computed call on ${ci.objectName} at ${file.path}:${String(ci.line)}`,
          });
          return state;
        }
      }

      if (ci.calleeName === resource.guard.fn && !ci.computed) {
        const arg = ci.args[scopeArgIndex];
        const isConst = arg !== undefined && isConstantExpr(arg, state.consts);
        let scopeKey: string | null = null;
        if (arg !== undefined) {
          if (isConst) {
            scopeKey = constantValueOf(arg, state.consts);
          } else {
            const p = exprPath(arg);
            scopeKey = p !== null ? (state.aliases.get(p) ?? p) : null;
          }
        }
        let refusalRespected = !inSwallowingTry;
        if (guardMode === "returns-boolean" || guardMode === "returns-result") {
          refusalRespected = false;
        } else if (guardMode === "effect" && !inYield) {
          refusalRespected = false;
        }
        const fact: GuardFact = {
          scopeKey,
          isConstant: isConst,
          refusalRespected,
          line: ci.line,
        };
        const next = cloneFlowState(state);
        if (
          assignedToVar !== null &&
          (guardMode === "returns-boolean" || guardMode === "returns-result") &&
          !inSwallowingTry
        ) {
          next.pendingGuards.set(assignedToVar, {
            varName: assignedToVar,
            fact,
          });
        } else {
          next.mustGuards.push(fact);
        }
        return next;
      }

      if (callTargetsResource(ci, resourceNames, accessMethods)) {
        checkAccess(ci, state, hasGuardLater);
        return state;
      }

      let cur = state;
      const objNode =
        nodeType(unwrapExpr(nodeChild(u, "callee"))) === "MemberExpression"
          ? nodeChild(unwrapExpr(nodeChild(u, "callee")) ?? {}, "object")
          : null;
      if (objNode !== null) {
        cur = inspectExprForCalls(
          objNode,
          cur,
          hasGuardLater,
          false,
          inSwallowingTry,
          null
        );
      }
      for (const arg of ci.args) {
        cur = inspectExprForCalls(
          arg,
          cur,
          hasGuardLater,
          false,
          inSwallowingTry,
          null
        );
      }
      return cur;
    }

    if (t === "MemberExpression" || t === "OptionalMemberExpression") {
      if (u["computed"] === true) {
        const objP = exprPath(nodeChild(u, "object"));
        const lit = literalText(nodeChild(u, "property"));
        if (
          lit === null &&
          objP !== null &&
          Arr.some(Str.split(".")(objP), (s) => resourceNames.has(s))
        ) {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(u),
            message: `Computed property access on ${objP} at ${file.path}:${String(nodeLine(u))}`,
          });
          params.unchecked.push({
            target,
            reason: `computed property access on ${objP} at ${file.path}:${String(nodeLine(u))}`,
          });
        }
      }
      return state;
    }

    if (t === "ConditionalExpression") {
      const afterTest = inspectExprForCalls(
        nodeChild(u, "test"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      const cons = inspectExprForCalls(
        nodeChild(u, "consequent"),
        cloneFlowState(afterTest),
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      const alt = inspectExprForCalls(
        nodeChild(u, "alternate"),
        cloneFlowState(afterTest),
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      return mergeFlowStates([cons, alt]);
    }

    if (t === "BinaryExpression" || t === "LogicalExpression") {
      const left = inspectExprForCalls(
        nodeChild(u, "left"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      if (t === "LogicalExpression") {
        const right = inspectExprForCalls(
          nodeChild(u, "right"),
          cloneFlowState(left),
          hasGuardLater,
          false,
          inSwallowingTry,
          null
        );
        return mergeFlowStates([left, right]);
      }
      return inspectExprForCalls(
        nodeChild(u, "right"),
        left,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
    }

    if (t === "ArrayExpression") {
      let cur = state;
      for (const el of nodeArray(u, "elements")) {
        cur = inspectExprForCalls(
          el,
          cur,
          hasGuardLater,
          false,
          inSwallowingTry,
          null
        );
      }
      return cur;
    }

    if (t === "ObjectExpression") {
      let cur = state;
      for (const prop of nodeArray(u, "properties")) {
        if (nodeType(prop) === "ObjectProperty") {
          cur = inspectExprForCalls(
            nodeChild(prop, "value"),
            cur,
            hasGuardLater,
            false,
            inSwallowingTry,
            null
          );
        } else if (nodeType(prop) === "SpreadElement") {
          cur = inspectExprForCalls(
            nodeChild(prop, "argument"),
            cur,
            hasGuardLater,
            false,
            inSwallowingTry,
            null
          );
        }
      }
      return cur;
    }

    if (t === "UnaryExpression") {
      return inspectExprForCalls(
        nodeChild(u, "argument"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
    }

    if (t === "ArrowFunctionExpression" || t === "FunctionExpression") {
      const body = nodeChild(u, "body");
      if (body !== null) {
        if (nodeType(body) === "BlockStatement") {
          walkBlock(body, cloneFlowState(state), inSwallowingTry);
        } else {
          inspectExprForCalls(
            body,
            cloneFlowState(state),
            false,
            false,
            inSwallowingTry,
            null
          );
        }
      }
      return state;
    }

    return state;
  };

  const walkStmt = (
    stmt: AstNode,
    state: GuardFlowState,
    hasGuardLater: boolean,
    inSwallowingTry: boolean
  ): GuardFlowState => {
    if (state.terminated) return state;
    const t = nodeType(stmt);

    if (t === "BlockStatement") {
      return walkBlockWithOuterLater(
        stmt,
        state,
        hasGuardLater,
        inSwallowingTry
      );
    }

    if (t === "ExpressionStatement") {
      return inspectExprForCalls(
        nodeChild(stmt, "expression"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
    }

    if (t === "VariableDeclaration") {
      let cur = state;
      for (const decl of nodeArray(stmt, "declarations")) {
        const id = nodeChild(decl, "id");
        const name =
          id !== null && nodeType(id) === "Identifier"
            ? nodeStr(id, "name")
            : null;
        const init = nodeChild(decl, "init");
        if (init === null) continue;
        cur = inspectExprForCalls(
          init,
          cur,
          hasGuardLater,
          false,
          inSwallowingTry,
          name
        );
        if (name !== null && stmt["kind"] === "const") {
          const lit = literalText(init);
          if (lit !== null) {
            const next = cloneFlowState(cur);
            next.consts.set(name, lit);
            cur = next;
          } else {
            const ip = exprPath(init);
            if (ip !== null) {
              const next = cloneFlowState(cur);
              next.aliases.set(name, cur.aliases.get(ip) ?? ip);
              cur = next;
            }
          }
        }
      }
      return cur;
    }

    if (t === "ReturnStatement" || t === "ThrowStatement") {
      const arg = nodeChild(stmt, "argument");
      const after = inspectExprForCalls(
        arg,
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      return { ...after, terminated: true };
    }

    if (t === "IfStatement") {
      const test = nodeChild(stmt, "test");
      const cons = nodeChild(stmt, "consequent");
      const alt = nodeChild(stmt, "alternate");
      const refusal =
        test !== null
          ? isGuardRefusalTest(
              test,
              state.pendingGuards,
              resource.guard.fn,
              guardMode,
              scopeArgIndex,
              state.consts,
              state.aliases
            )
          : null;

      if (refusal !== null) {
        const promotedState = cloneFlowState(state);
        promotedState.mustGuards.push(refusal.fact);
        if (refusal.kind === "refuse-on-true") {
          const consState =
            cons !== null
              ? walkStmt(cons, cloneFlowState(state), false, inSwallowingTry)
              : cloneFlowState(state);
          const altState =
            alt !== null
              ? walkStmt(alt, promotedState, hasGuardLater, inSwallowingTry)
              : promotedState;
          if (statementAlwaysTerminates(cons)) {
            return altState;
          }
          return mergeFlowStates([consState, altState]);
        }
        const consState =
          cons !== null
            ? walkStmt(cons, promotedState, hasGuardLater, inSwallowingTry)
            : promotedState;
        const altState =
          alt !== null
            ? walkStmt(alt, cloneFlowState(state), false, inSwallowingTry)
            : cloneFlowState(state);
        if (alt !== null && statementAlwaysTerminates(alt)) {
          return consState;
        }
        return mergeFlowStates([consState, altState]);
      }

      const afterTest = inspectExprForCalls(
        test,
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      const consState =
        cons !== null
          ? walkStmt(
              cons,
              cloneFlowState(afterTest),
              hasGuardLater,
              inSwallowingTry
            )
          : cloneFlowState(afterTest);
      const altState =
        alt !== null
          ? walkStmt(
              alt,
              cloneFlowState(afterTest),
              hasGuardLater,
              inSwallowingTry
            )
          : cloneFlowState(afterTest);
      return mergeFlowStates([consState, altState]);
    }

    if (t === "TryStatement") {
      const block = nodeChild(stmt, "block");
      const handler = nodeChild(stmt, "handler");
      const finalizer = nodeChild(stmt, "finalizer");
      const catchBody = handler !== null ? nodeChild(handler, "body") : null;
      const catchSwallows =
        catchBody !== null && !statementAlwaysTerminates(catchBody);
      let afterTry =
        block !== null
          ? walkBlock(
              block,
              cloneFlowState(state),
              inSwallowingTry || catchSwallows
            )
          : cloneFlowState(state);
      const ignoredInTry = catchSwallows
        ? Arr.filter(afterTry.mustGuards, (g) => !g.refusalRespected)
        : [];
      if (catchBody !== null) {
        const afterCatch = walkBlock(
          catchBody,
          cloneFlowState(state),
          inSwallowingTry
        );
        afterTry = mergeFlowStates([afterTry, afterCatch]);
        if (
          !afterTry.terminated &&
          ignoredInTry.length > 0 &&
          afterTry.mustGuards.length === 0
        ) {
          afterTry = {
            ...afterTry,
            mustGuards: ignoredInTry,
          };
        }
      }
      if (finalizer !== null) {
        afterTry = walkBlock(finalizer, afterTry, inSwallowingTry);
      }
      return afterTry;
    }

    if (
      t === "ForStatement" ||
      t === "ForInStatement" ||
      t === "ForOfStatement" ||
      t === "WhileStatement"
    ) {
      const body = nodeChild(stmt, "body");
      if (body !== null) {
        walkStmt(body, cloneFlowState(state), false, inSwallowingTry);
      }
      return state;
    }

    if (t === "DoWhileStatement") {
      const body = nodeChild(stmt, "body");
      if (body !== null) {
        return walkStmt(
          body,
          cloneFlowState(state),
          hasGuardLater,
          inSwallowingTry
        );
      }
      return state;
    }

    if (t === "SwitchStatement") {
      const disc = inspectExprForCalls(
        nodeChild(stmt, "discriminant"),
        state,
        hasGuardLater,
        false,
        inSwallowingTry,
        null
      );
      const cases = nodeArray(stmt, "cases");
      const hasDefault = Arr.some(cases, (c) => nodeChild(c, "test") === null);
      const exits: Array<GuardFlowState> = hasDefault ? [] : [disc];
      for (const c of cases) {
        let cs = cloneFlowState(disc);
        for (const s of nodeArray(c, "consequent")) {
          if (nodeType(s) === "BreakStatement") break;
          cs = walkStmt(s, cs, false, inSwallowingTry);
        }
        exits.push(cs);
      }
      return mergeFlowStates(exits);
    }

    return state;
  };

  const walkBlockWithOuterLater = (
    block: AstNode,
    initial: GuardFlowState,
    outerHasGuardLater: boolean,
    inSwallowingTry: boolean
  ): GuardFlowState => {
    const stmts = nodeArray(block, "body");
    let cur = initial;
    for (let i = 0; i < stmts.length; i += 1) {
      const stmt = stmts[i];
      if (stmt === undefined) continue;
      let laterInBlock = outerHasGuardLater;
      if (!laterInBlock) {
        for (let j = i + 1; j < stmts.length; j += 1) {
          const sj = stmts[j];
          if (sj !== undefined && containsGuardCall(sj, resource.guard.fn)) {
            laterInBlock = true;
            break;
          }
        }
      }
      cur = walkStmt(stmt, cur, laterInBlock, inSwallowingTry);
      if (cur.terminated) break;
    }
    return cur;
  };

  const walkBlock = (
    block: AstNode,
    initial: GuardFlowState,
    inSwallowingTry: boolean
  ): GuardFlowState =>
    walkBlockWithOuterLater(block, initial, false, inSwallowingTry);

  const initial: GuardFlowState = {
    terminated: false,
    mustGuards: [],
    pendingGuards: new Map(),
    consts: new Map(file.topLevelConsts),
    aliases: new Map(),
  };

  if (nodeType(fn.body) === "BlockStatement") {
    walkBlock(fn.body, initial, false);
  } else {
    inspectExprForCalls(fn.body, initial, false, false, false, null);
  }
};

const scanBypassAccesses = (params: {
  readonly file: ParsedFile;
  readonly resource: ResourceEntry;
  readonly resourceNames: ReadonlySet<string>;
  readonly accessMethods: ReadonlySet<string>;
  readonly allowedFns: ReadonlySet<string>;
  readonly schemaFile: string;
  readonly violations: Array<ResourceOutcomeFinding>;
  readonly unchecked: Array<UncheckedItemRecord>;
}): void => {
  const { file, resource, resourceNames, accessMethods, allowedFns } = params;
  if (file.path === params.schemaFile) return;

  const isTopLevelAllowedFn = (stmt: AstNode): string | null => {
    const inner =
      nodeType(stmt) === "ExportNamedDeclaration" ||
      nodeType(stmt) === "ExportDefaultDeclaration"
        ? nodeChild(stmt, "declaration")
        : stmt;
    if (inner === null) return null;
    if (nodeType(inner) === "FunctionDeclaration") {
      const id = nodeChild(inner, "id");
      const name = id !== null ? nodeStr(id, "name") : null;
      return name !== null && allowedFns.has(name) ? name : null;
    }
    if (nodeType(inner) === "VariableDeclaration") {
      const decls = nodeArray(inner, "declarations");
      if (decls.length === 1) {
        const d0 = decls[0];
        if (d0 !== undefined) {
          const id = nodeChild(d0, "id");
          const name = id !== null ? nodeStr(id, "name") : null;
          if (name !== null && allowedFns.has(name)) return name;
        }
      }
    }
    return null;
  };

  const walk = (n: AstNode): void => {
    const ci = inspectCall(n);
    if (ci !== null && !ci.computed) {
      if (callTargetsResource(ci, resourceNames, accessMethods)) {
        params.violations.push({
          code: "resource-bypass-access",
          target: `${resource.id}:${file.path}`,
          file: file.path,
          line: ci.line,
          symbol: ci.calleeName,
          message: `Direct access to ${resource.id} outside declared read/write/erasure functions at ${file.path}:${String(ci.line)}`,
        });
      }
    }
    for (const key of Rec.keys(n)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      const v = n[key];
      if (isNode(v)) walk(v);
      else if (Arr.isArray(v)) {
        for (const el of v) {
          if (isNode(el)) walk(el);
        }
      }
    }
  };

  for (const stmt of file.body) {
    if (isTopLevelAllowedFn(stmt) !== null) continue;
    walk(stmt);
  }
};

const checkErasureRoutine = (params: {
  readonly resource: ResourceEntry;
  readonly erasure: ResourceErasureRoutine;
  readonly file: ParsedFile;
  readonly fn: FoundFn;
  readonly resourceNames: ReadonlySet<string>;
  readonly violations: Array<ResourceOutcomeFinding>;
  readonly unchecked: Array<UncheckedItemRecord>;
}): boolean => {
  const { resource, erasure, file, fn, resourceNames } = params;
  const target = `${resource.id}:erasure:${erasure.file}#${erasure.fn}`;

  if (
    checkForbiddenSyntaxInNode(
      fn.body,
      file,
      target,
      params.violations,
      params.unchecked
    )
  ) {
    return false;
  }

  const deleteCallees = new Set(
    erasure.deleteCallees ?? DEFAULT_DELETE_CALLEES
  );
  const consts = new Map<string, string>(file.topLevelConsts);
  const aliases = new Map<string, string>();
  const deleteCalls: Array<CallInfo> = [];

  const collectBindingsAndDeletes = (n: AstNode): void => {
    const t = nodeType(n);
    if (t === "VariableDeclaration" && n["kind"] === "const") {
      for (const decl of nodeArray(n, "declarations")) {
        const id = nodeChild(decl, "id");
        const name =
          id !== null && nodeType(id) === "Identifier"
            ? nodeStr(id, "name")
            : null;
        const init = nodeChild(decl, "init");
        if (name !== null && init !== null) {
          const lit = literalText(init);
          if (lit !== null) consts.set(name, lit);
          else {
            const p = exprPath(init);
            if (p !== null) aliases.set(name, aliases.get(p) ?? p);
          }
        }
      }
    }
    const ci = inspectCall(n);
    if (ci !== null && deleteCallees.has(ci.calleeName)) {
      deleteCalls.push(ci);
    }
    for (const key of Rec.keys(n)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      const v = n[key];
      if (isNode(v)) collectBindingsAndDeletes(v);
      else if (Arr.isArray(v)) {
        for (const el of v) {
          if (isNode(el)) collectBindingsAndDeletes(el);
        }
      }
    }
  };
  collectBindingsAndDeletes(fn.body);

  if (deleteCalls.length === 0) {
    params.violations.push({
      code: "resource-erasure-missing",
      target,
      file: file.path,
      symbol: erasure.fn,
      message: `Erasure routine ${erasure.fn} contains no delete operation for ${resource.id}`,
    });
    return false;
  }

  const matching = Arr.filter(deleteCalls, (ci) =>
    callTargetsResource(ci, resourceNames, deleteCallees)
  );
  if (matching.length === 0) {
    params.violations.push({
      code: "resource-erasure-wrong-resource",
      target,
      file: file.path,
      symbol: erasure.fn,
      message: `Erasure routine ${erasure.fn} does not delete in resource ${resource.id}`,
    });
    return false;
  }

  const expectedScope = erasure.scopeParam ?? resource.scope;
  let allOk = true;

  for (const ci of matching) {
    const scopeInfo = extractAccessScopeArg(
      ci,
      resourceNames,
      expectedScope,
      consts,
      aliases
    );
    if (scopeInfo.isConstant) {
      params.violations.push({
        code: "resource-constant-scope",
        target,
        file: file.path,
        line: ci.line,
        symbol: scopeInfo.scopeKey ?? "<literal>",
        message: `Erasure routine ${erasure.fn} uses constant scope for ${resource.id} at ${file.path}:${String(ci.line)}`,
      });
      allOk = false;
      continue;
    }
    if (
      scopeInfo.scopeKey === null ||
      (scopeInfo.scopeKey !== expectedScope &&
        !Str.startsWith(`${expectedScope}.`)(scopeInfo.scopeKey))
    ) {
      params.violations.push({
        code: "resource-erasure-scope-mismatch",
        target,
        file: file.path,
        line: ci.line,
        symbol: scopeInfo.scopeKey ?? "<missing>",
        message: `Erasure routine ${erasure.fn} deletes ${resource.id} with scope ${scopeInfo.scopeKey ?? "<missing>"} instead of ${expectedScope} at ${file.path}:${String(ci.line)}`,
      });
      allOk = false;
    }
  }
  return allOk;
};

interface ExtractedUnion {
  readonly variants: ReadonlyArray<string>;
  readonly tagField: string | null;
}

const extractSchemaVariants = (
  expr: AstNode | null,
  file: ParsedFile,
  parsedFiles: ReadonlyMap<string, ParsedFile>,
  tagField: string,
  depth: number,
  seen: ReadonlySet<string>,
  target: string,
  violations: Array<ResourceOutcomeFinding>,
  unchecked: Array<UncheckedItemRecord>
): ReadonlyArray<string> | null => {
  if (depth > MAX_IMPORT_DEPTH) {
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      message: `Schema union nesting exceeded ${String(MAX_IMPORT_DEPTH)} in ${file.path}`,
    });
    return null;
  }
  const u = unwrapExpr(expr);
  if (u === null) return null;
  const t = nodeType(u);

  if (t === "Identifier") {
    const name = nodeStr(u, "name");
    if (name === null) return null;
    const key = `${file.path}#${name}`;
    if (seen.has(key)) {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(u),
        symbol: name,
        message: `Cyclic schema reference ${name} in ${file.path}`,
      });
      return null;
    }
    const nextSeen = new Set(seen);
    nextSeen.add(key);
    const localInit = findExportedValueNode(file, name);
    if (localInit !== null) {
      return extractSchemaVariants(
        localInit,
        file,
        parsedFiles,
        tagField,
        depth + 1,
        nextSeen,
        target,
        violations,
        unchecked
      );
    }
    const imp = file.imports.get(name);
    if (imp !== undefined) {
      const targetPath = resolveRelativeImport(
        file.path,
        imp.source,
        parsedFiles
      );
      if (targetPath === null) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: imp.line,
          symbol: name,
          message: `Unresolved import ${name} from ${imp.source} at ${file.path}:${String(imp.line)}`,
        });
        unchecked.push({
          target,
          reason: `unresolved import ${name} from ${imp.source}`,
        });
        return null;
      }
      const targetFile = parsedFiles.get(targetPath);
      if (targetFile === undefined) return null;
      const otherInit = findExportedValueNode(targetFile, imp.imported);
      if (otherInit === null) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: targetFile.path,
          symbol: imp.imported,
          message: `Exported schema ${imp.imported} not found in ${targetFile.path}`,
        });
        return null;
      }
      return extractSchemaVariants(
        otherInit,
        targetFile,
        parsedFiles,
        tagField,
        depth + 1,
        nextSeen,
        target,
        violations,
        unchecked
      );
    }
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      line: nodeLine(u),
      symbol: name,
      message: `Unresolved schema identifier ${name} at ${file.path}:${String(nodeLine(u))}`,
    });
    return null;
  }

  if (t === "CallExpression") {
    const ci = inspectCall(u);
    if (ci === null) return null;
    if (ci.calleeName === "Literals" || ci.calleeName === "Literal") {
      const arg0 = ci.args[0];
      if (
        ci.calleeName === "Literals" &&
        arg0 !== undefined &&
        nodeType(unwrapExpr(arg0) ?? {}) === "ArrayExpression"
      ) {
        const out: Array<string> = [];
        for (const el of nodeArray(unwrapExpr(arg0) ?? {}, "elements")) {
          const lit = literalText(el);
          if (lit === null) {
            violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: nodeLine(el),
              message: `Non-literal element in Literals at ${file.path}:${String(nodeLine(el))}`,
            });
            return null;
          }
          out.push(lit);
        }
        return out;
      }
      const out: Array<string> = [];
      for (const arg of ci.args) {
        const lit = literalText(arg);
        if (lit === null) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(arg),
            message: `Non-literal argument in ${ci.calleeName} at ${file.path}:${String(nodeLine(arg))}`,
          });
          return null;
        }
        out.push(lit);
      }
      return out;
    }

    if (ci.calleeName === "Union") {
      const rawMembers =
        ci.args.length === 1 &&
        nodeType(unwrapExpr(ci.args[0] ?? null) ?? {}) === "ArrayExpression"
          ? nodeArray(unwrapExpr(ci.args[0] ?? null) ?? {}, "elements")
          : ci.args;
      if (rawMembers.length === 0) return null;
      const out: Array<string> = [];
      for (const m of rawMembers) {
        const sub = extractSchemaVariants(
          m,
          file,
          parsedFiles,
          tagField,
          depth + 1,
          seen,
          target,
          violations,
          unchecked
        );
        if (sub === null) return null;
        for (const s of sub) out.push(s);
      }
      return out;
    }

    if (ci.calleeName === "TaggedUnion") {
      const arg0 = unwrapExpr(ci.args[0] ?? null);
      if (arg0 === null || nodeType(arg0) !== "ObjectExpression") return null;
      const out: Array<string> = [];
      for (const prop of nodeArray(arg0, "properties")) {
        if (nodeType(prop) === "SpreadElement") {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: nodeLine(prop),
            message: `Spread in TaggedUnion at ${file.path}:${String(nodeLine(prop))}`,
          });
          return null;
        }
        const pk = propKeyName(prop);
        if (!pk.ok) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: pk.line,
            message: `Unfollowable TaggedUnion key at ${file.path}:${String(pk.line)}: ${pk.reason}`,
          });
          return null;
        }
        out.push(pk.name);
      }
      return out;
    }

    if (ci.calleeName === "TaggedStruct") {
      const arg0 = ci.args[0];
      const lit = arg0 !== undefined ? literalText(arg0) : null;
      if (lit === null) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: ci.line,
          message: `Computed tag in TaggedStruct at ${file.path}:${String(ci.line)}`,
        });
        return null;
      }
      return [lit];
    }

    if (ci.calleeName === "Struct") {
      const arg0 = unwrapExpr(ci.args[0] ?? null);
      if (arg0 === null || nodeType(arg0) !== "ObjectExpression") return null;
      for (const prop of nodeArray(arg0, "properties")) {
        if (nodeType(prop) !== "ObjectProperty") continue;
        const pk = propKeyName(prop);
        if (pk.ok && pk.name === tagField) {
          return extractSchemaVariants(
            nodeChild(prop, "value"),
            file,
            parsedFiles,
            tagField,
            depth + 1,
            seen,
            target,
            violations,
            unchecked
          );
        }
      }
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: ci.line,
        symbol: tagField,
        message: `Struct schema member is missing tag field ${tagField} at ${file.path}:${String(ci.line)}`,
      });
      return null;
    }

    if (
      ci.calleeName === "TaggedError" ||
      ci.calleeName === "TaggedErrorClass"
    ) {
      const arg0 = ci.args[0];
      const lit = arg0 !== undefined ? literalText(arg0) : null;
      if (lit !== null) return [lit];
    }
  }

  violations.push({
    code: "unfollowable-construct",
    target,
    file: file.path,
    line: nodeLine(u),
    message: `Unsupported schema union expression ${t} at ${file.path}:${String(nodeLine(u))}`,
  });
  return null;
};

const findTaggedErrorTagInClass = (
  file: ParsedFile,
  className: string
): string | null => {
  for (const rawStmt of file.body) {
    const stmt =
      nodeType(rawStmt) === "ExportNamedDeclaration" ||
      nodeType(rawStmt) === "ExportDefaultDeclaration"
        ? nodeChild(rawStmt, "declaration")
        : rawStmt;
    if (stmt === null || nodeType(stmt) !== "ClassDeclaration") continue;
    const id = nodeChild(stmt, "id");
    if (id === null || nodeStr(id, "name") !== className) continue;
    const superClass = unwrapExpr(nodeChild(stmt, "superClass"));
    if (superClass !== null && nodeType(superClass) === "CallExpression") {
      const ci = inspectCall(superClass);
      if (ci !== null) {
        for (const arg of ci.args) {
          const lit = literalText(arg);
          if (lit !== null) return lit;
        }
      }
      const innerCallee = unwrapExpr(nodeChild(superClass, "callee"));
      if (innerCallee !== null && nodeType(innerCallee) === "CallExpression") {
        const innerCi = inspectCall(innerCallee);
        if (innerCi !== null) {
          for (const arg of innerCi.args) {
            const lit = literalText(arg);
            if (lit !== null) return lit;
          }
        }
      }
    }
    const body = nodeChild(stmt, "body");
    if (body !== null) {
      for (const member of nodeArray(body, "body")) {
        if (nodeType(member) === "ClassProperty") {
          const pk = propKeyName(member);
          if (pk.ok && pk.name === "_tag") {
            const lit = literalText(nodeChild(member, "value"));
            if (lit !== null) return lit;
          }
        }
      }
    }
  }
  return null;
};

const findTypeAliasInFile = (
  file: ParsedFile,
  name: string
): AstNode | null => {
  for (const rawStmt of file.body) {
    const stmt =
      nodeType(rawStmt) === "ExportNamedDeclaration"
        ? nodeChild(rawStmt, "declaration")
        : rawStmt;
    if (stmt === null || nodeType(stmt) !== "TSTypeAliasDeclaration") continue;
    const id = nodeChild(stmt, "id");
    if (id !== null && nodeStr(id, "name") === name) {
      return nodeChild(stmt, "typeAnnotation");
    }
  }
  return null;
};

const extractTagFromTypeLiteral = (
  typeNode: AstNode,
  tagField: string
): string | null => {
  if (nodeType(typeNode) !== "TSTypeLiteral") return null;
  for (const m of nodeArray(typeNode, "members")) {
    if (nodeType(m) !== "TSPropertySignature") continue;
    const pk = propKeyName(m);
    if (!pk.ok || pk.name !== tagField) continue;
    const ta = nodeChild(m, "typeAnnotation");
    const inner =
      ta !== null ? unwrapType(nodeChild(ta, "typeAnnotation")) : null;
    if (inner !== null && nodeType(inner) === "TSLiteralType") {
      return literalText(nodeChild(inner, "literal"));
    }
  }
  return null;
};

const extractVariantsFromTsType = (
  rawNode: AstNode | null,
  file: ParsedFile,
  parsedFiles: ReadonlyMap<string, ParsedFile>,
  kind: OutcomeUnionKind,
  tagField: string,
  depth: number,
  seen: ReadonlySet<string>,
  target: string,
  violations: Array<ResourceOutcomeFinding>,
  unchecked: Array<UncheckedItemRecord>
): ReadonlyArray<string> | null => {
  if (depth > MAX_IMPORT_DEPTH) {
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      message: `Union type nesting exceeded ${String(MAX_IMPORT_DEPTH)} in ${file.path}`,
    });
    return null;
  }
  const n = unwrapType(rawNode);
  if (n === null) return null;
  const t = nodeType(n);

  if (t === "TSUnionType") {
    const out: Array<string> = [];
    for (const member of nodeArray(n, "types")) {
      const sub = extractVariantsFromTsType(
        member,
        file,
        parsedFiles,
        kind,
        tagField,
        depth + 1,
        seen,
        target,
        violations,
        unchecked
      );
      if (sub === null) return null;
      for (const s of sub) out.push(s);
    }
    return out;
  }

  if (t === "TSLiteralType") {
    const lit = literalText(nodeChild(n, "literal"));
    if (lit === null) {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        message: `Unfollowable literal type at ${file.path}:${String(nodeLine(n))}`,
      });
      return null;
    }
    return [lit];
  }

  if (t === "TSNullKeyword") return ["null"];
  if (t === "TSUndefinedKeyword") return ["undefined"];

  if (t === "TSTypeLiteral") {
    const tag = extractTagFromTypeLiteral(n, tagField);
    if (tag === null) {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        symbol: tagField,
        message: `Union member object type is missing literal tag field ${tagField} at ${file.path}:${String(nodeLine(n))}`,
      });
      return null;
    }
    return [tag];
  }

  if (t === "TSIntersectionType") {
    for (const part of nodeArray(n, "types")) {
      const up = unwrapType(part);
      if (up !== null && nodeType(up) === "TSTypeLiteral") {
        const tag = extractTagFromTypeLiteral(up, tagField);
        if (tag !== null) return [tag];
      }
    }
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      line: nodeLine(n),
      symbol: tagField,
      message: `Intersection union member is missing literal tag field ${tagField} at ${file.path}:${String(nodeLine(n))}`,
    });
    return null;
  }

  if (t === "TSTypeReference") {
    const typeName = nodeChild(n, "typeName");
    const name = typeName !== null ? nodeStr(typeName, "name") : null;
    if (name === null) {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        message: `Qualified or computed type reference at ${file.path}:${String(nodeLine(n))}`,
      });
      return null;
    }
    if (name === "Readonly") {
      const tp =
        nodeChild(n, "typeParameters") ?? nodeChild(n, "typeArguments");
      const params = tp !== null ? nodeArray(tp, "params") : [];
      if (params.length === 1) {
        return extractVariantsFromTsType(
          params[0] ?? null,
          file,
          parsedFiles,
          kind,
          tagField,
          depth + 1,
          seen,
          target,
          violations,
          unchecked
        );
      }
    }

    const key = `${file.path}#${name}`;
    if (seen.has(key)) {
      violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: nodeLine(n),
        symbol: name,
        message: `Cyclic type reference ${name} in ${file.path}`,
      });
      return null;
    }
    const nextSeen = new Set(seen);
    nextSeen.add(key);

    if (kind === "tagged-error-union") {
      const errTag = findTaggedErrorTagInClass(file, name);
      if (errTag !== null) return [errTag];
    }

    const localAlias = findTypeAliasInFile(file, name);
    if (localAlias !== null) {
      return extractVariantsFromTsType(
        localAlias,
        file,
        parsedFiles,
        kind,
        tagField,
        depth + 1,
        nextSeen,
        target,
        violations,
        unchecked
      );
    }

    const imp = file.imports.get(name);
    if (imp !== undefined) {
      const targetPath = resolveRelativeImport(
        file.path,
        imp.source,
        parsedFiles
      );
      if (targetPath === null) {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: imp.line,
          symbol: name,
          message: `Unresolved import ${name} from ${imp.source} at ${file.path}:${String(imp.line)}`,
        });
        unchecked.push({
          target,
          reason: `unresolved import ${name} from ${imp.source}`,
        });
        return null;
      }
      const targetFile = parsedFiles.get(targetPath);
      if (targetFile === undefined) return null;
      if (kind === "tagged-error-union") {
        const errTag = findTaggedErrorTagInClass(targetFile, imp.imported);
        if (errTag !== null) return [errTag];
      }
      const otherAlias = findTypeAliasInFile(targetFile, imp.imported);
      if (otherAlias !== null) {
        return extractVariantsFromTsType(
          otherAlias,
          targetFile,
          parsedFiles,
          kind,
          tagField,
          depth + 1,
          nextSeen,
          target,
          violations,
          unchecked
        );
      }
      violations.push({
        code: "unfollowable-construct",
        target,
        file: targetFile.path,
        symbol: imp.imported,
        message: `Type or error class ${imp.imported} not found in ${targetFile.path}`,
      });
      return null;
    }

    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      line: nodeLine(n),
      symbol: name,
      message: `Unresolved type reference ${name} at ${file.path}:${String(nodeLine(n))}`,
    });
    unchecked.push({
      target,
      reason: `unresolved type reference ${name} at ${file.path}:${String(nodeLine(n))}`,
    });
    return null;
  }

  if (
    t === "TSTemplateLiteralType" ||
    t === "TSConditionalType" ||
    t === "TSMappedType"
  ) {
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      line: nodeLine(n),
      message: `Unfollowable dynamic type ${t} at ${file.path}:${String(nodeLine(n))}`,
    });
    unchecked.push({
      target,
      reason: `dynamic type ${t} at ${file.path}:${String(nodeLine(n))}`,
    });
    return null;
  }

  violations.push({
    code: "unfollowable-construct",
    target,
    file: file.path,
    line: nodeLine(n),
    message: `Unsupported union member type ${t} at ${file.path}:${String(nodeLine(n))}`,
  });
  return null;
};

const extractUnionVariants = (
  decl: OutcomeUnionDecl,
  file: ParsedFile,
  parsedFiles: ReadonlyMap<string, ParsedFile>,
  violations: Array<ResourceOutcomeFinding>,
  unchecked: Array<UncheckedItemRecord>
): ExtractedUnion | null => {
  const target = `union:${decl.id}`;
  const tagField =
    decl.tagField ?? (decl.kind === "literal-union" ? null : "_tag");

  let variants: ReadonlyArray<string> | null = null;
  if (decl.kind === "effect-schema-union") {
    const init = findExportedValueNode(file, decl.name);
    if (init === null) {
      const imp = file.imports.get(decl.name);
      if (imp !== undefined) {
        const tp = resolveRelativeImport(file.path, imp.source, parsedFiles);
        if (tp === null) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: imp.line,
            symbol: decl.name,
            message: `Unresolved import ${decl.name} from ${imp.source} at ${file.path}:${String(imp.line)}`,
          });
          unchecked.push({
            target,
            reason: `unresolved import ${decl.name} from ${imp.source}`,
          });
          return null;
        }
        const tf = parsedFiles.get(tp);
        if (tf !== undefined) {
          variants = extractSchemaVariants(
            findExportedValueNode(tf, imp.imported),
            tf,
            parsedFiles,
            tagField ?? "_tag",
            0,
            new Set([`${file.path}#${decl.name}`]),
            target,
            violations,
            unchecked
          );
        }
      } else {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          symbol: decl.name,
          message: `Effect Schema union ${decl.name} not found in ${file.path}`,
        });
        return null;
      }
    } else {
      variants = extractSchemaVariants(
        init,
        file,
        parsedFiles,
        tagField ?? "_tag",
        0,
        new Set([`${file.path}#${decl.name}`]),
        target,
        violations,
        unchecked
      );
    }
  } else {
    const alias = findTypeAliasInFile(file, decl.name);
    if (alias === null) {
      const imp = file.imports.get(decl.name);
      if (imp !== undefined) {
        const tp = resolveRelativeImport(file.path, imp.source, parsedFiles);
        if (tp === null) {
          violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: imp.line,
            symbol: decl.name,
            message: `Unresolved import ${decl.name} from ${imp.source} at ${file.path}:${String(imp.line)}`,
          });
          unchecked.push({
            target,
            reason: `unresolved import ${decl.name} from ${imp.source}`,
          });
          return null;
        }
        const tf = parsedFiles.get(tp);
        if (tf !== undefined) {
          variants = extractVariantsFromTsType(
            findTypeAliasInFile(tf, imp.imported),
            tf,
            parsedFiles,
            decl.kind,
            tagField ?? "_tag",
            0,
            new Set([`${file.path}#${decl.name}`]),
            target,
            violations,
            unchecked
          );
        }
      } else {
        violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          symbol: decl.name,
          message: `Union type alias ${decl.name} not found in ${file.path}`,
        });
        return null;
      }
    } else {
      variants = extractVariantsFromTsType(
        alias,
        file,
        parsedFiles,
        decl.kind,
        tagField ?? "_tag",
        0,
        new Set([`${file.path}#${decl.name}`]),
        target,
        violations,
        unchecked
      );
    }
  }

  if (variants === null) return null;
  const deduped = sortStrings(Arr.dedupe(variants));
  if (deduped.length === 0) {
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      symbol: decl.name,
      message: `Union ${decl.name} resolved to zero variants in ${file.path}`,
    });
    return null;
  }
  if (deduped.length > MAX_RESOURCE_OUTCOME_VARIANTS) {
    violations.push({
      code: "unfollowable-construct",
      target,
      file: file.path,
      symbol: decl.name,
      message: `Union ${decl.name} exceeds ${String(MAX_RESOURCE_OUTCOME_VARIANTS)} variants`,
    });
    return null;
  }
  return { variants: deduped, tagField };
};

interface HandlerBranch {
  readonly variant: string;
  readonly line: number;
  readonly isNoopOrGenericError: boolean;
  readonly resultFingerprint: string;
  readonly isExternalCallback: boolean;
  readonly externalName?: string;
}

const GENERIC_ERROR_NAMES: ReadonlySet<string> = new Set([
  "Error",
  "TypeError",
  "RangeError",
  "SyntaxError",
  "ReferenceError",
  "URIError",
  "EvalError",
]);

const isGenericErrorExpr = (raw: AstNode | null): boolean => {
  const n = unwrapExpr(raw);
  if (n === null) return false;
  const t = nodeType(n);
  if (t === "NewExpression" || t === "CallExpression") {
    const callee = unwrapExpr(nodeChild(n, "callee"));
    if (callee !== null && nodeType(callee) === "Identifier") {
      const cn = nodeStr(callee, "name");
      if (cn !== null && GENERIC_ERROR_NAMES.has(cn)) return true;
    }
    const ci = inspectCall(n);
    if (ci !== null) {
      if (ci.calleeName === "die" || ci.calleeName === "dieMessage") {
        return true;
      }
      if (ci.calleeName === "fail" || ci.calleeName === "reject") {
        const arg0 = ci.args[0] ?? null;
        if (arg0 === null || isGenericErrorExpr(arg0)) return true;
        if (literalText(arg0) !== null) return false;
      }
    }
  }
  if (literalText(n) !== null) return false;
  return false;
};

const isNoopOrGenericErrorExpr = (raw: AstNode | null): boolean => {
  const n = unwrapExpr(raw);
  if (n === null) return true;
  const t = nodeType(n);
  if (t === "Identifier" && nodeStr(n, "name") === "undefined") return true;
  if (t === "UnaryExpression" && nodeStr(n, "operator") === "void") return true;
  if (t === "MemberExpression") {
    const p = exprPath(n);
    if (p === "Effect.void" || p === "Effect.undefined" || p === "Effect.unit")
      return true;
  }
  if (isGenericErrorExpr(n)) return true;
  if (t === "ArrowFunctionExpression" || t === "FunctionExpression") {
    return isNoopOrGenericErrorBody(nodeChild(n, "body"));
  }
  return false;
};

const isNoopOrGenericErrorBody = (raw: AstNode | null): boolean => {
  if (raw === null) return true;
  const t = nodeType(raw);
  let stmts: ReadonlyArray<AstNode> | null = null;
  if (t === "BlockStatement") {
    stmts = Arr.filter(
      nodeArray(raw, "body"),
      (s) => nodeType(s) !== "EmptyStatement"
    );
  } else if (t === "EmptyStatement") {
    stmts = [];
  } else if (
    t === "ReturnStatement" ||
    t === "ThrowStatement" ||
    t === "ExpressionStatement" ||
    t === "BreakStatement" ||
    t === "ContinueStatement"
  ) {
    stmts = [raw];
  }
  if (stmts === null) return isNoopOrGenericErrorExpr(raw);
  if (stmts.length === 0) return true;
  if (stmts.length === 1) {
    const s0 = stmts[0];
    if (s0 === undefined) return true;
    const st = nodeType(s0);
    if (st === "BreakStatement" || st === "ContinueStatement") return true;
    if (st === "ReturnStatement") {
      const arg = nodeChild(s0, "argument");
      return arg === null || isNoopOrGenericErrorExpr(arg);
    }
    if (st === "ThrowStatement") {
      const arg = nodeChild(s0, "argument");
      if (arg === null) return true;
      if (literalText(arg) !== null) return true;
      return isGenericErrorExpr(arg);
    }
    if (st === "ExpressionStatement") {
      return isNoopOrGenericErrorExpr(nodeChild(s0, "expression"));
    }
  }
  return false;
};

const fingerprintAst = (raw: AstNode | null, depth: number): string => {
  if (raw === null || depth > 24) return "null";
  const n = unwrapExpr(raw);
  if (n === null) return "null";
  const t = nodeType(n);
  if (t === "StringLiteral") return `S:${canonicalJson(nodeStr(n, "value"))}`;
  if (t === "NumericLiteral") return `N:${String(n["value"])}`;
  if (t === "BooleanLiteral") return `B:${String(n["value"])}`;
  if (t === "NullLiteral") return "NULL";
  if (t === "BigIntLiteral") return `BI:${nodeStr(n, "value") ?? ""}`;
  if (t === "Identifier") return `ID:${nodeStr(n, "name") ?? ""}`;
  if (t === "TemplateLiteral") {
    const q = Arr.map(nodeArray(n, "quasis"), (el) => {
      const v = nodeChild(el, "value");
      return v !== null ? (nodeStr(v, "raw") ?? "") : "";
    });
    const e = Arr.map(nodeArray(n, "expressions"), (el) =>
      fingerprintAst(el, depth + 1)
    );
    return `TPL:${canonicalJson([q, e])}`;
  }
  if (t === "ObjectExpression") {
    const entries = Arr.map(nodeArray(n, "properties"), (p) => {
      if (nodeType(p) === "SpreadElement") {
        return `...${fingerprintAst(nodeChild(p, "argument"), depth + 1)}`;
      }
      const pk = propKeyName(p);
      const k = pk.ok ? pk.name : "<computed>";
      return `${canonicalJson(k)}:${fingerprintAst(nodeChild(p, "value"), depth + 1)}`;
    });
    return `OBJ:{${Arr.join(",")(sortStrings(entries))}}`;
  }
  if (t === "ArrayExpression") {
    const items = Arr.map(nodeArray(n, "elements"), (el) =>
      fingerprintAst(el, depth + 1)
    );
    return `ARR:[${Arr.join(",")(items)}]`;
  }
  if (t === "CallExpression" || t === "NewExpression") {
    const callee = fingerprintAst(nodeChild(n, "callee"), depth + 1);
    const args = Arr.map(nodeArray(n, "arguments"), (a) =>
      fingerprintAst(a, depth + 1)
    );
    return `${t}(${callee}|${Arr.join(",")(args)})`;
  }
  if (t === "MemberExpression" || t === "OptionalMemberExpression") {
    const obj = fingerprintAst(nodeChild(n, "object"), depth + 1);
    const prop =
      n["computed"] === true
        ? `[${fingerprintAst(nodeChild(n, "property"), depth + 1)}]`
        : `.${nodeStr(nodeChild(n, "property") ?? {}, "name") ?? ""}`;
    return `MEM(${obj}${prop})`;
  }
  if (t === "BinaryExpression" || t === "LogicalExpression") {
    return `BIN(${nodeStr(n, "operator") ?? ""},${fingerprintAst(nodeChild(n, "left"), depth + 1)},${fingerprintAst(nodeChild(n, "right"), depth + 1)})`;
  }
  if (t === "UnaryExpression") {
    return `UN(${nodeStr(n, "operator") ?? ""},${fingerprintAst(nodeChild(n, "argument"), depth + 1)})`;
  }
  if (t === "ConditionalExpression") {
    return `COND(${fingerprintAst(nodeChild(n, "test"), depth + 1)},${fingerprintAst(nodeChild(n, "consequent"), depth + 1)},${fingerprintAst(nodeChild(n, "alternate"), depth + 1)})`;
  }
  if (t === "ArrowFunctionExpression" || t === "FunctionExpression") {
    return `FN(${fingerprintBody(nodeChild(n, "body"), depth + 1)})`;
  }
  return `NODE:${t}`;
};

const fingerprintBody = (raw: AstNode | null, depth: number): string => {
  if (raw === null) return "EMPTY";
  const rt = nodeType(raw);
  if (rt === "ReturnStatement")
    return `RET:${fingerprintAst(nodeChild(raw, "argument"), depth + 1)}`;
  if (rt === "ThrowStatement")
    return `THROW:${fingerprintAst(nodeChild(raw, "argument"), depth + 1)}`;
  if (rt === "ExpressionStatement")
    return `EXP:${fingerprintAst(nodeChild(raw, "expression"), depth + 1)}`;
  if (rt !== "BlockStatement") return fingerprintAst(raw, depth);
  const stmts = Arr.filter(
    nodeArray(raw, "body"),
    (s) => nodeType(s) !== "EmptyStatement" && nodeType(s) !== "BreakStatement"
  );
  if (stmts.length === 0) return "EMPTY";
  const last = stmts[stmts.length - 1];
  if (stmts.length === 1 && last !== undefined) {
    const lt = nodeType(last);
    if (lt === "ReturnStatement")
      return `RET:${fingerprintAst(nodeChild(last, "argument"), depth + 1)}`;
    if (lt === "ThrowStatement")
      return `THROW:${fingerprintAst(nodeChild(last, "argument"), depth + 1)}`;
    if (lt === "ExpressionStatement")
      return `EXP:${fingerprintAst(nodeChild(last, "expression"), depth + 1)}`;
  }
  const parts = Arr.map(stmts, (s) => {
    const st = nodeType(s);
    if (st === "ReturnStatement")
      return `RET:${fingerprintAst(nodeChild(s, "argument"), depth + 1)}`;
    if (st === "ThrowStatement")
      return `THROW:${fingerprintAst(nodeChild(s, "argument"), depth + 1)}`;
    if (st === "ExpressionStatement")
      return `EXP:${fingerprintAst(nodeChild(s, "expression"), depth + 1)}`;
    if (st === "VariableDeclaration") {
      const ds = Arr.map(nodeArray(s, "declarations"), (d) =>
        fingerprintAst(nodeChild(d, "init"), depth + 1)
      );
      return `VAR:${Arr.join(",")(ds)}`;
    }
    return `STMT:${st}`;
  });
  return `BLK:${Arr.join(";")(parts)}`;
};

const isAbsurdBody = (raw: AstNode | null): boolean => {
  if (raw === null) return false;
  const stmts =
    nodeType(raw) === "BlockStatement"
      ? Arr.filter(
          nodeArray(raw, "body"),
          (s) => nodeType(s) !== "EmptyStatement"
        )
      : [raw];
  for (const s of stmts) {
    if (nodeType(s) === "VariableDeclaration") {
      for (const d of nodeArray(s, "declarations")) {
        const id = nodeChild(d, "id");
        const ta = id !== null ? nodeChild(id, "typeAnnotation") : null;
        const inner = ta !== null ? nodeChild(ta, "typeAnnotation") : null;
        if (inner !== null && nodeType(inner) === "TSNeverKeyword") {
          return true;
        }
      }
    }
    if (
      nodeType(s) === "ExpressionStatement" ||
      nodeType(s) === "ReturnStatement"
    ) {
      const expr =
        nodeType(s) === "ReturnStatement"
          ? nodeChild(s, "argument")
          : nodeChild(s, "expression");
      const ci = expr !== null ? inspectCall(expr) : null;
      if (ci !== null && ci.calleeName === "assertNever") return true;
    }
  }
  return false;
};

const isExternalImportedIdent = (
  raw: AstNode | null,
  file: ParsedFile
): string | null => {
  const n = unwrapExpr(raw);
  if (n === null || nodeType(n) !== "Identifier") return null;
  const name = nodeStr(n, "name");
  if (name === null) return null;
  const imp = file.imports.get(name);
  if (imp !== undefined && !KNOWN_EXTERNAL_MODULES.has(imp.source)) return name;
  return null;
};

const extractVariantFromIfTest = (
  raw: AstNode | null,
  tagField: string | null,
  consts: ReadonlyMap<string, string>
): string | null => {
  const n = unwrapExpr(raw);
  if (n === null || nodeType(n) !== "BinaryExpression") return null;
  const op = nodeStr(n, "operator");
  if (op !== "===" && op !== "==") return null;
  const left = unwrapExpr(nodeChild(n, "left"));
  const right = unwrapExpr(nodeChild(n, "right"));
  if (left === null || right === null) return null;
  const checkSide = (litSide: AstNode, other: AstNode): string | null => {
    const lit = constantValueOf(litSide, consts);
    if (lit === null) return null;
    if (tagField === null) {
      if (nodeType(other) === "Identifier") return lit;
      return null;
    }
    if (nodeType(other) === "MemberExpression") {
      if (other["computed"] === false) {
        const prop = nodeChild(other, "property");
        if (prop !== null && nodeStr(prop, "name") === tagField) return lit;
      } else {
        const keyLit = literalText(nodeChild(other, "property"));
        if (keyLit === tagField) return lit;
      }
    }
    if (nodeType(other) === "Identifier") return lit;
    return null;
  };
  return checkSide(left, right) ?? checkSide(right, left);
};

interface AdapterExtraction {
  readonly branches: ReadonlyArray<HandlerBranch>;
  readonly catchAllLine: number | null;
  readonly catchAllReason: string | null;
}

interface CallScanState {
  catchAllLine: number | null;
  catchAllReason: string | null;
  sawCall: boolean;
}

const analyzeAdapter = (params: {
  readonly adapter: OutcomeAdapterDecl;
  readonly union: ExtractedUnion;
  readonly file: ParsedFile;
  readonly fn: FoundFn;
  readonly violations: Array<ResourceOutcomeFinding>;
  readonly unchecked: Array<UncheckedItemRecord>;
}): void => {
  const { adapter, union, file, fn } = params;
  const target = `adapter:${adapter.id}`;
  const tagField = adapter.tagField ?? union.tagField;

  if (
    checkForbiddenSyntaxInNode(
      fn.body,
      file,
      target,
      params.violations,
      params.unchecked
    )
  ) {
    return;
  }

  let extraction: AdapterExtraction | null = null;
  const stmts =
    nodeType(fn.body) === "BlockStatement" ? nodeArray(fn.body, "body") : [];

  if (adapter.style === "switch") {
    let switchNode: AstNode | null = null;
    for (const s of stmts) {
      if (nodeType(s) === "SwitchStatement") {
        switchNode = s;
        break;
      }
    }
    if (switchNode === null) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: adapter.fn,
        message: `Expected switch statement in adapter ${adapter.fn} at ${file.path}`,
      });
      params.unchecked.push({
        target,
        reason: `missing switch statement in ${adapter.fn}`,
      });
      return;
    }

    const branches: Array<HandlerBranch> = [];
    let catchAllLine: number | null = null;
    let catchAllReason: string | null = null;
    const cases = nodeArray(switchNode, "cases");
    const pendingLabels: Array<{
      readonly variant: string;
      readonly line: number;
    }> = [];

    for (const c of cases) {
      const test = nodeChild(c, "test");
      const consequent = nodeArray(c, "consequent");
      if (test === null) {
        const syntheticBlock = { type: "BlockStatement", body: consequent };
        if (!isAbsurdBody(syntheticBlock)) {
          catchAllLine = nodeLine(c);
          catchAllReason = "default branch";
        }
        continue;
      }
      const lit = constantValueOf(test, file.topLevelConsts);
      if (lit === null) {
        params.violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: nodeLine(c),
          message: `Computed switch case label at ${file.path}:${String(nodeLine(c))}`,
        });
        params.unchecked.push({
          target,
          reason: `computed switch case at ${file.path}:${String(nodeLine(c))}`,
        });
        return;
      }
      pendingLabels.push({ variant: lit, line: nodeLine(c) });
      if (consequent.length === 0) continue;

      const bodyBlock = { type: "BlockStatement", body: consequent };
      const noopOrErr = isNoopOrGenericErrorBody(bodyBlock);
      const fp = fingerprintBody(bodyBlock, 0);
      let externalName: string | undefined;
      for (const s of consequent) {
        if (nodeType(s) === "ReturnStatement") {
          const arg = unwrapExpr(nodeChild(s, "argument"));
          const ext = isExternalImportedIdent(arg, file);
          if (ext !== null) externalName = ext;
          const ci = arg !== null ? inspectCall(arg) : null;
          if (ci !== null && !ci.isMember) {
            const imp = file.imports.get(ci.calleeName);
            if (imp !== undefined && !KNOWN_EXTERNAL_MODULES.has(imp.source)) {
              externalName = ci.calleeName;
            }
          }
        }
      }
      for (const lbl of pendingLabels) {
        branches.push({
          variant: lbl.variant,
          line: lbl.line,
          isNoopOrGenericError: noopOrErr,
          resultFingerprint: fp,
          isExternalCallback: externalName !== undefined,
          ...(externalName === undefined ? {} : { externalName }),
        });
      }
      pendingLabels.length = 0;
    }

    for (const lbl of pendingLabels) {
      branches.push({
        variant: lbl.variant,
        line: lbl.line,
        isNoopOrGenericError: true,
        resultFingerprint: "EMPTY",
        isExternalCallback: false,
      });
    }

    extraction = { branches, catchAllLine, catchAllReason };
  } else if (adapter.style === "if-chain") {
    let ifNode: AstNode | null = null;
    for (const s of stmts) {
      if (nodeType(s) === "IfStatement") {
        ifNode = s;
        break;
      }
    }
    if (ifNode === null) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: adapter.fn,
        message: `Expected if-chain in adapter ${adapter.fn} at ${file.path}`,
      });
      params.unchecked.push({
        target,
        reason: `missing if-chain in ${adapter.fn}`,
      });
      return;
    }

    const branches: Array<HandlerBranch> = [];
    let catchAllLine: number | null = null;
    let catchAllReason: string | null = null;
    let sawIf = false;
    for (const s of stmts) {
      if (nodeType(s) === "IfStatement") {
        sawIf = true;
        let cur: AstNode = s;
        while (nodeType(cur) === "IfStatement") {
          const test = nodeChild(cur, "test");
          const variant = extractVariantFromIfTest(
            test,
            tagField,
            file.topLevelConsts
          );
          if (variant === null) {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: nodeLine(cur),
              message: `Unfollowable if-chain condition at ${file.path}:${String(nodeLine(cur))}`,
            });
            params.unchecked.push({
              target,
              reason: `unfollowable if-chain condition at ${file.path}:${String(nodeLine(cur))}`,
            });
            return;
          }
          const cons = nodeChild(cur, "consequent");
          const noopOrErr = isNoopOrGenericErrorBody(cons);
          const fp = fingerprintBody(cons, 0);
          branches.push({
            variant,
            line: nodeLine(cur),
            isNoopOrGenericError: noopOrErr,
            resultFingerprint: fp,
            isExternalCallback: false,
          });
          const alt = nodeChild(cur, "alternate");
          if (alt === null) break;
          if (nodeType(alt) === "IfStatement") {
            cur = alt;
            continue;
          }
          if (!isAbsurdBody(alt)) {
            catchAllLine = nodeLine(alt);
            catchAllReason = "else catch-all branch";
          }
          break;
        }
        continue;
      }
      if (sawIf && nodeType(s) === "ReturnStatement" && !isAbsurdBody(s)) {
        catchAllLine = nodeLine(s);
        catchAllReason = "trailing fallback return";
      }
    }
    extraction = { branches, catchAllLine, catchAllReason };
  } else if (adapter.style === "object-map") {
    let objNode: AstNode | null = null;
    if (nodeType(fn.body) === "ObjectExpression") {
      objNode = fn.body;
    } else {
      for (const s of stmts) {
        if (nodeType(s) === "VariableDeclaration") {
          for (const d of nodeArray(s, "declarations")) {
            const init = unwrapExpr(nodeChild(d, "init"));
            if (init !== null && nodeType(init) === "ObjectExpression") {
              objNode = init;
              break;
            }
          }
        }
        if (nodeType(s) === "ReturnStatement") {
          const arg = unwrapExpr(nodeChild(s, "argument"));
          if (arg !== null && nodeType(arg) === "ObjectExpression") {
            objNode = arg;
            break;
          }
        }
        if (objNode !== null) break;
      }
    }
    if (objNode === null) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: adapter.fn,
        message: `Expected object map in adapter ${adapter.fn} at ${file.path}`,
      });
      params.unchecked.push({
        target,
        reason: `missing object map in ${adapter.fn}`,
      });
      return;
    }

    const branches: Array<HandlerBranch> = [];
    for (const prop of nodeArray(objNode, "properties")) {
      if (nodeType(prop) === "SpreadElement") {
        params.violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: nodeLine(prop),
          message: `Spread element in object map at ${file.path}:${String(nodeLine(prop))}`,
        });
        params.unchecked.push({
          target,
          reason: `spread element in object map at ${file.path}:${String(nodeLine(prop))}`,
        });
        return;
      }
      const pk = propKeyName(prop);
      if (!pk.ok) {
        params.violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          line: pk.line,
          message: `Unfollowable object map key at ${file.path}:${String(pk.line)}: ${pk.reason}`,
        });
        params.unchecked.push({
          target,
          reason: `${pk.reason} at ${file.path}:${String(pk.line)}`,
        });
        return;
      }
      const val =
        nodeType(prop) === "ObjectMethod"
          ? nodeChild(prop, "body")
          : nodeChild(prop, "value");
      const ext = isExternalImportedIdent(val, file);
      branches.push({
        variant: pk.name,
        line: nodeLine(prop),
        isNoopOrGenericError:
          ext === null &&
          (nodeType(prop) === "ObjectMethod"
            ? isNoopOrGenericErrorBody(val)
            : isNoopOrGenericErrorExpr(val)),
        resultFingerprint:
          nodeType(prop) === "ObjectMethod"
            ? fingerprintBody(val, 0)
            : fingerprintAst(val, 0),
        isExternalCallback: ext !== null,
        ...(ext === null ? {} : { externalName: ext }),
      });
    }
    extraction = { branches, catchAllLine: null, catchAllReason: null };
  } else if (adapter.style === "effect-match") {
    const rootExpr =
      nodeType(fn.body) === "BlockStatement"
        ? (() => {
            for (const s of stmts) {
              if (nodeType(s) === "ReturnStatement")
                return unwrapExpr(nodeChild(s, "argument"));
            }
            return null;
          })()
        : unwrapExpr(fn.body);

    const branches: Array<HandlerBranch> = [];
    const matchState: CallScanState = {
      catchAllLine: null,
      catchAllReason: null,
      sawCall: false,
    };

    const visitMatchNode = (expr: AstNode | null): boolean => {
      const u = unwrapExpr(expr);
      if (u === null) return true;
      const ci = inspectCall(u);
      if (ci === null) return true;
      if (
        ci.calleeName === "pipe" &&
        matchesEffectMember(
          file,
          nodeChild(u, "callee") ?? {},
          ["Match"],
          ["pipe"]
        ) === false
      ) {
        const pipeArgs = ci.args;
        for (const a of pipeArgs) {
          if (!visitMatchNode(a)) return false;
        }
        return true;
      }

      if (ci.calleeName === "tag" || ci.calleeName === "when") {
        matchState.sawCall = true;
        if (ci.args.length < 2) return true;
        const first = unwrapExpr(ci.args[0] ?? null);
        let variant: string | null = null;
        if (ci.calleeName === "tag") {
          variant = constantValueOf(first, file.topLevelConsts);
        } else if (first !== null && nodeType(first) === "ObjectExpression") {
          const tf = tagField ?? "_tag";
          for (const prop of nodeArray(first, "properties")) {
            const pk = propKeyName(prop);
            if (pk.ok && pk.name === tf) {
              variant = constantValueOf(
                nodeChild(prop, "value"),
                file.topLevelConsts
              );
            }
          }
        }
        if (variant === null) {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: ci.line,
            symbol: ci.calleeName,
            message: `Computed Match.${ci.calleeName} discriminator at ${file.path}:${String(ci.line)}`,
          });
          params.unchecked.push({
            target,
            reason: `computed Match.${ci.calleeName} at ${file.path}:${String(ci.line)}`,
          });
          return false;
        }
        const handler = ci.args[1] ?? null;
        const ext = isExternalImportedIdent(handler, file);
        branches.push({
          variant,
          line: ci.line,
          isNoopOrGenericError:
            ext === null && isNoopOrGenericErrorExpr(handler),
          resultFingerprint: fingerprintAst(handler, 0),
          isExternalCallback: ext !== null,
          ...(ext === null ? {} : { externalName: ext }),
        });
        return true;
      }

      if (ci.calleeName === "tags" || ci.calleeName === "tagsExhaustive") {
        matchState.sawCall = true;
        const mapArg = unwrapExpr(ci.args[0] ?? null);
        if (mapArg === null || nodeType(mapArg) !== "ObjectExpression") {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: ci.line,
            symbol: ci.calleeName,
            message: `Non-literal Match.${ci.calleeName} map at ${file.path}:${String(ci.line)}`,
          });
          params.unchecked.push({
            target,
            reason: `non-literal Match.${ci.calleeName} at ${file.path}:${String(ci.line)}`,
          });
          return false;
        }
        for (const prop of nodeArray(mapArg, "properties")) {
          if (nodeType(prop) === "SpreadElement") {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: nodeLine(prop),
              message: `Spread in Match.${ci.calleeName} at ${file.path}:${String(nodeLine(prop))}`,
            });
            return false;
          }
          const pk = propKeyName(prop);
          if (!pk.ok) {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: pk.line,
              message: `Unfollowable Match.${ci.calleeName} key at ${file.path}:${String(pk.line)}: ${pk.reason}`,
            });
            return false;
          }
          const val = nodeChild(prop, "value");
          const ext = isExternalImportedIdent(val, file);
          branches.push({
            variant: pk.name,
            line: nodeLine(prop),
            isNoopOrGenericError: ext === null && isNoopOrGenericErrorExpr(val),
            resultFingerprint: fingerprintAst(val, 0),
            isExternalCallback: ext !== null,
            ...(ext === null ? {} : { externalName: ext }),
          });
        }
        return true;
      }

      if (ci.calleeName === "orElse") {
        matchState.sawCall = true;
        matchState.catchAllLine = ci.line;
        matchState.catchAllReason = "Match.orElse catch-all";
        return true;
      }

      if (ci.calleeName === "exhaustive" || ci.calleeName === "orElseAbsurd") {
        matchState.sawCall = true;
        return true;
      }

      if (ci.calleeName === "value" || ci.calleeName === "type") {
        matchState.sawCall = true;
        return true;
      }

      const callee = unwrapExpr(nodeChild(u, "callee"));
      if (callee !== null && nodeType(callee) === "MemberExpression") {
        if (!visitMatchNode(nodeChild(callee, "object"))) return false;
      }
      for (const a of ci.args) {
        if (!visitMatchNode(a)) return false;
      }
      return true;
    };

    if (rootExpr === null || !visitMatchNode(rootExpr)) {
      if (rootExpr === null) {
        params.violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          symbol: adapter.fn,
          message: `Expected Effect Match expression in adapter ${adapter.fn} at ${file.path}`,
        });
      }
      return;
    }
    if (!matchState.sawCall) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: adapter.fn,
        message: `Expected Effect Match call in adapter ${adapter.fn} at ${file.path}`,
      });
      return;
    }
    extraction = {
      branches,
      catchAllLine: matchState.catchAllLine,
      catchAllReason: matchState.catchAllReason,
    };
  } else {
    const rootExpr =
      nodeType(fn.body) === "BlockStatement"
        ? (() => {
            for (const s of stmts) {
              if (nodeType(s) === "ReturnStatement")
                return unwrapExpr(nodeChild(s, "argument"));
            }
            return null;
          })()
        : unwrapExpr(fn.body);

    const branches: Array<HandlerBranch> = [];
    const catchState: CallScanState = {
      catchAllLine: null,
      catchAllReason: null,
      sawCall: false,
    };

    const visitCatchNode = (expr: AstNode | null): boolean => {
      const u = unwrapExpr(expr);
      if (u === null) return true;
      const ci = inspectCall(u);
      if (ci === null) return true;
      if (ci.calleeName === "pipe") {
        for (const a of ci.args) {
          if (!visitCatchNode(a)) return false;
        }
        return true;
      }
      if (ci.calleeName === "catchTag") {
        catchState.sawCall = true;
        const tagLit = constantValueOf(ci.args[0] ?? null, file.topLevelConsts);
        if (tagLit === null) {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: ci.line,
            symbol: "catchTag",
            message: `Computed Effect.catchTag name at ${file.path}:${String(ci.line)}`,
          });
          params.unchecked.push({
            target,
            reason: `computed catchTag at ${file.path}:${String(ci.line)}`,
          });
          return false;
        }
        const handler = ci.args[1] ?? null;
        const ext = isExternalImportedIdent(handler, file);
        branches.push({
          variant: tagLit,
          line: ci.line,
          isNoopOrGenericError:
            ext === null && isNoopOrGenericErrorExpr(handler),
          resultFingerprint: fingerprintAst(handler, 0),
          isExternalCallback: ext !== null,
          ...(ext === null ? {} : { externalName: ext }),
        });
        return true;
      }
      if (ci.calleeName === "catchTags") {
        catchState.sawCall = true;
        const mapArg = unwrapExpr(ci.args[0] ?? null);
        if (mapArg === null || nodeType(mapArg) !== "ObjectExpression") {
          params.violations.push({
            code: "unfollowable-construct",
            target,
            file: file.path,
            line: ci.line,
            symbol: "catchTags",
            message: `Non-literal Effect.catchTags map at ${file.path}:${String(ci.line)}`,
          });
          return false;
        }
        for (const prop of nodeArray(mapArg, "properties")) {
          if (nodeType(prop) === "SpreadElement") {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: nodeLine(prop),
              message: `Spread in Effect.catchTags at ${file.path}:${String(nodeLine(prop))}`,
            });
            return false;
          }
          const pk = propKeyName(prop);
          if (!pk.ok) {
            params.violations.push({
              code: "unfollowable-construct",
              target,
              file: file.path,
              line: pk.line,
              message: `Unfollowable Effect.catchTags key at ${file.path}:${String(pk.line)}: ${pk.reason}`,
            });
            return false;
          }
          const val = nodeChild(prop, "value");
          const ext = isExternalImportedIdent(val, file);
          branches.push({
            variant: pk.name,
            line: nodeLine(prop),
            isNoopOrGenericError: ext === null && isNoopOrGenericErrorExpr(val),
            resultFingerprint: fingerprintAst(val, 0),
            isExternalCallback: ext !== null,
            ...(ext === null ? {} : { externalName: ext }),
          });
        }
        return true;
      }
      if (
        ci.calleeName === "catchAll" ||
        ci.calleeName === "catchAllDefect" ||
        ci.calleeName === "catchIf"
      ) {
        catchState.sawCall = true;
        catchState.catchAllLine = ci.line;
        catchState.catchAllReason = `Effect.${ci.calleeName} catch-all`;
        return true;
      }
      const callee = unwrapExpr(nodeChild(u, "callee"));
      if (callee !== null && nodeType(callee) === "MemberExpression") {
        if (!visitCatchNode(nodeChild(callee, "object"))) return false;
      }
      for (const a of ci.args) {
        if (!visitCatchNode(a)) return false;
      }
      return true;
    };

    if (rootExpr === null || !visitCatchNode(rootExpr)) {
      if (rootExpr === null) {
        params.violations.push({
          code: "unfollowable-construct",
          target,
          file: file.path,
          symbol: adapter.fn,
          message: `Expected Effect catchTag expression in adapter ${adapter.fn} at ${file.path}`,
        });
      }
      return;
    }
    if (!catchState.sawCall) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        symbol: adapter.fn,
        message: `Expected Effect catchTag/catchTags call in adapter ${adapter.fn} at ${file.path}`,
      });
      return;
    }
    extraction = {
      branches,
      catchAllLine: catchState.catchAllLine,
      catchAllReason: catchState.catchAllReason,
    };
  }

  for (const b of extraction.branches) {
    if (b.isExternalCallback) {
      params.violations.push({
        code: "unfollowable-construct",
        target,
        file: file.path,
        line: b.line,
        symbol: b.externalName ?? b.variant,
        message: `Branch ${b.variant} delegates to external callback ${b.externalName ?? "<external>"} leaving ${file.path}:${String(b.line)}`,
      });
      params.unchecked.push({
        target,
        reason: `external callback for ${b.variant} at ${file.path}:${String(b.line)}`,
      });
    }
  }

  const unionSet = new Set(union.variants);
  const handledMap = new Map<string, HandlerBranch>();
  for (const b of extraction.branches) {
    handledMap.set(b.variant, b);
    if (!unionSet.has(b.variant)) {
      params.violations.push({
        code: "outcome-stale-variant",
        target,
        file: file.path,
        line: b.line,
        symbol: b.variant,
        message: `Adapter ${adapter.id} handles variant ${b.variant} which does not exist in union ${adapter.unionId}`,
      });
    }
    if (b.isNoopOrGenericError) {
      params.violations.push({
        code: "outcome-noop-or-generic-error",
        target,
        file: file.path,
        line: b.line,
        symbol: b.variant,
        message: `Adapter ${adapter.id} branch ${b.variant} does nothing or only throws a generic error at ${file.path}:${String(b.line)}`,
      });
    }
  }

  for (const variant of union.variants) {
    if (!handledMap.has(variant)) {
      params.violations.push({
        code: "outcome-missing-variant",
        target,
        file: file.path,
        symbol: variant,
        message: `Adapter ${adapter.id} does not handle variant ${variant} of union ${adapter.unionId}`,
      });
    }
  }

  if (extraction.catchAllLine !== null) {
    params.violations.push({
      code: "outcome-catch-all",
      target,
      file: file.path,
      line: extraction.catchAllLine,
      message: `Adapter ${adapter.id} contains ${extraction.catchAllReason ?? "catch-all branch"} at ${file.path}:${String(extraction.catchAllLine)}`,
    });
  }

  const validBranches = Arr.filter(
    extraction.branches,
    (b) =>
      unionSet.has(b.variant) &&
      !b.isNoopOrGenericError &&
      !b.isExternalCallback
  );

  if (
    adapter.mustDifferPairs !== undefined &&
    adapter.mustDifferPairs.length > 0
  ) {
    const byVariant = new Map(
      Arr.map(validBranches, (b) => [b.variant, b] as const)
    );
    for (const pair of adapter.mustDifferPairs) {
      const l = byVariant.get(pair.left);
      const r = byVariant.get(pair.right);
      if (
        l !== undefined &&
        r !== undefined &&
        l.resultFingerprint === r.resultFingerprint
      ) {
        params.violations.push({
          code: "outcome-collapsed-result",
          target,
          file: file.path,
          line: r.line,
          symbol: `${pair.left}=${pair.right}`,
          message: `Adapter ${adapter.id} maps distinct variants ${pair.left} and ${pair.right} to the same result`,
        });
      }
    }
  } else if (adapter.distinctResults === true) {
    const byFp = new Map<string, Array<HandlerBranch>>();
    for (const b of validBranches) {
      const g = byFp.get(b.resultFingerprint);
      if (g === undefined) byFp.set(b.resultFingerprint, [b]);
      else g.push(b);
    }
    for (const [, group] of byFp) {
      const names = sortStrings(Arr.dedupe(Arr.map(group, (b) => b.variant)));
      if (names.length > 1) {
        params.violations.push({
          code: "outcome-collapsed-result",
          target,
          file: file.path,
          line: group[0]?.line ?? 1,
          symbol: Arr.join("=")(names),
          message: `Adapter ${adapter.id} collapses variants ${Arr.join(", ")(names)} to the same result`,
        });
      }
    }
  }
};

const evaluateCore = (
  input: ResourceOutcomeInput,
  sources: ReadonlyArray<ResourceOutcomeSource>
): {
  readonly checkedResources: ReadonlyArray<string>;
  readonly checkedFunctions: ReadonlyArray<string>;
  readonly checkedUnions: ReadonlyArray<string>;
  readonly checkedAdapters: ReadonlyArray<string>;
  readonly coveredByErasure: ReadonlyArray<string>;
  readonly retainedResources: ReadonlyArray<RetainedResourceRecord>;
  readonly unchecked: ReadonlyArray<UncheckedItemRecord>;
  readonly totals: ResourceOutcomeTotals;
  readonly violations: ReadonlyArray<ResourceOutcomeFinding>;
} => {
  const violations: Array<ResourceOutcomeFinding> = [];
  const unchecked: Array<UncheckedItemRecord> = [];
  const checkedResources: Array<string> = [];
  const checkedFunctions: Array<string> = [];
  const checkedUnions: Array<string> = [];
  const checkedAdapters: Array<string> = [];
  const coveredByErasure: Array<string> = [];
  const retainedResources: Array<RetainedResourceRecord> = [];

  const parsedFiles = new Map<string, ParsedFile>();
  const sourceMap = new Map<string, string | null>();
  for (const s of sources) sourceMap.set(s.path, s.content);

  const neededPaths = resourceOutcomeSourcePaths(input);
  let checkedSources = 0;
  for (const path of neededPaths) {
    const content = sourceMap.get(path);
    if (content === undefined || content === null) {
      violations.push({
        code: "unresolved-source",
        target: path,
        file: path,
        message: `Required source file ${path} is missing or unreadable`,
      });
      unchecked.push({ target: path, reason: "source missing or unreadable" });
      continue;
    }
    const parsed = parseSourceFile(path, content);
    if (Result.isFailure(parsed)) {
      violations.push({
        code: "unfollowable-construct",
        target: path,
        file: path,
        message: parsed.failure,
      });
      unchecked.push({ target: path, reason: parsed.failure });
      continue;
    }
    parsedFiles.set(path, parsed.success);
    checkedSources += 1;
  }

  const neededSet = new Set(neededPaths);
  for (const s of sources) {
    if (neededSet.has(s.path) || s.content === null) continue;
    const parsed = parseSourceFile(s.path, s.content);
    if (Result.isSuccess(parsed)) {
      parsedFiles.set(s.path, parsed.success);
    }
  }

  let readFnCount = 0;
  let writeFnCount = 0;
  let erasureRoutineCount = 0;

  if (input.resourceRegistry !== undefined) {
    const reg = input.resourceRegistry;
    const schemaFile = parsedFiles.get(reg.resourceSource.path);
    const sourceResourceNames =
      schemaFile !== undefined
        ? extractResourcesFromSource(
            reg.resourceSource,
            schemaFile,
            violations,
            unchecked
          )
        : null;

    const declaredBySourceName = new Map<string, ResourceEntry>();
    const seenIds = new Set<string>();
    const uniqueResources: Array<ResourceEntry> = [];
    const sortedResources = kit.sortBy(reg.resources, (r) => r.id);

    for (const r of sortedResources) {
      if (seenIds.has(r.id)) {
        violations.push({
          code: "duplicate-declaration",
          target: `resource:${r.id}`,
          symbol: r.id,
          message: `Duplicate resource declaration: ${r.id}`,
        });
        continue;
      }
      seenIds.add(r.id);
      uniqueResources.push(r);
      declaredBySourceName.set(r.sourceName ?? r.id, r);
    }

    if (sourceResourceNames !== null) {
      const sourceSet = new Set(sourceResourceNames);
      for (const sname of sourceResourceNames) {
        if (!declaredBySourceName.has(sname)) {
          violations.push({
            code: "resource-unregistered",
            target: `resource:${sname}`,
            file: reg.resourceSource.path,
            symbol: sname,
            message: `Resource ${sname} exists in ${reg.resourceSource.path} but is missing from registry`,
          });
        }
      }
      for (const [sname, r] of declaredBySourceName) {
        if (!sourceSet.has(sname)) {
          violations.push({
            code: "resource-missing-in-source",
            target: `resource:${r.id}`,
            file: reg.resourceSource.path,
            symbol: sname,
            message: `Resource ${r.id} (sourceName ${sname}) is registered but missing from ${reg.resourceSource.path}`,
          });
        }
      }
    }

    for (const r of uniqueResources) {
      checkedResources.push(r.id);
      const resourceNames = new Set([r.id, r.sourceName ?? r.id]);
      const accessMethods = new Set([
        ...DEFAULT_ACCESS_METHODS,
        ...(r.accessCallees ?? []),
      ]);
      const allowedFnsByFile = new Map<string, Set<string>>();
      const addAllowed = (f: string, fn: string) => {
        const s = allowedFnsByFile.get(f);
        if (s === undefined) allowedFnsByFile.set(f, new Set([fn]));
        else s.add(fn);
      };

      for (const fnRef of r.readFunctions) {
        readFnCount += 1;
        addAllowed(fnRef.file, fnRef.fn);
        const key = `${fnRef.file}#${fnRef.fn}`;
        checkedFunctions.push(key);
        const pf = parsedFiles.get(fnRef.file);
        if (pf === undefined) continue;
        const found = findFunctionInFile(pf, fnRef.fn);
        if (found === null) {
          violations.push({
            code: "unfollowable-construct",
            target: `${r.id}:${key}`,
            file: fnRef.file,
            symbol: fnRef.fn,
            message: `Read function ${fnRef.fn} not found in ${fnRef.file}`,
          });
          unchecked.push({
            target: `${r.id}:${key}`,
            reason: "function not found",
          });
          continue;
        }
        analyzeResourceFunction({
          resource: r,
          fnRef,
          file: pf,
          fn: found,
          resourceNames,
          accessMethods,
          violations,
          unchecked,
        });
      }

      for (const fnRef of r.writeFunctions) {
        writeFnCount += 1;
        addAllowed(fnRef.file, fnRef.fn);
        const key = `${fnRef.file}#${fnRef.fn}`;
        checkedFunctions.push(key);
        const pf = parsedFiles.get(fnRef.file);
        if (pf === undefined) continue;
        const found = findFunctionInFile(pf, fnRef.fn);
        if (found === null) {
          violations.push({
            code: "unfollowable-construct",
            target: `${r.id}:${key}`,
            file: fnRef.file,
            symbol: fnRef.fn,
            message: `Write function ${fnRef.fn} not found in ${fnRef.file}`,
          });
          unchecked.push({
            target: `${r.id}:${key}`,
            reason: "function not found",
          });
          continue;
        }
        analyzeResourceFunction({
          resource: r,
          fnRef,
          file: pf,
          fn: found,
          resourceNames,
          accessMethods,
          violations,
          unchecked,
        });
      }

      if (r.erasure.kind === "retained") {
        retainedResources.push({ resourceId: r.id, reason: r.erasure.reason });
      } else {
        erasureRoutineCount += 1;
        addAllowed(r.erasure.file, r.erasure.fn);
        const key = `${r.erasure.file}#${r.erasure.fn}`;
        checkedFunctions.push(key);
        const pf = parsedFiles.get(r.erasure.file);
        if (pf === undefined) continue;
        const found = findFunctionInFile(pf, r.erasure.fn);
        if (found === null) {
          violations.push({
            code: "resource-erasure-missing",
            target: `${r.id}:erasure:${key}`,
            file: r.erasure.file,
            symbol: r.erasure.fn,
            message: `Erasure routine ${r.erasure.fn} not found in ${r.erasure.file}`,
          });
        } else {
          const ok = checkErasureRoutine({
            resource: r,
            erasure: r.erasure,
            file: pf,
            fn: found,
            resourceNames,
            violations,
            unchecked,
          });
          if (ok) coveredByErasure.push(r.id);
        }
      }

      const scanSet = new Set<string>(reg.scanFiles);
      for (const f of r.readFunctions) scanSet.add(f.file);
      for (const f of r.writeFunctions) scanSet.add(f.file);
      if (r.erasure.kind === "routine") scanSet.add(r.erasure.file);
      for (const scanPath of sortStrings(Arr.fromIterable(scanSet))) {
        const pf = parsedFiles.get(scanPath);
        if (pf === undefined) continue;
        scanBypassAccesses({
          file: pf,
          resource: r,
          resourceNames,
          accessMethods,
          allowedFns: allowedFnsByFile.get(scanPath) ?? new Set(),
          schemaFile: reg.resourceSource.path,
          violations,
          unchecked,
        });
      }
    }
  }

  if (input.outcomeRegistry !== undefined) {
    const outReg = input.outcomeRegistry;
    const unionMap = new Map<string, ExtractedUnion>();
    const seenUnions = new Set<string>();
    for (const u of kit.sortBy(outReg.unions, (x) => x.id)) {
      if (seenUnions.has(u.id)) {
        violations.push({
          code: "duplicate-declaration",
          target: `union:${u.id}`,
          symbol: u.id,
          message: `Duplicate union declaration: ${u.id}`,
        });
        continue;
      }
      seenUnions.add(u.id);
      checkedUnions.push(u.id);
      const pf = parsedFiles.get(u.file);
      if (pf === undefined) continue;
      const extracted = extractUnionVariants(
        u,
        pf,
        parsedFiles,
        violations,
        unchecked
      );
      if (extracted !== null) unionMap.set(u.id, extracted);
    }

    const seenAdapters = new Set<string>();
    for (const a of kit.sortBy(outReg.adapters, (x) => x.id)) {
      if (seenAdapters.has(a.id)) {
        violations.push({
          code: "duplicate-declaration",
          target: `adapter:${a.id}`,
          symbol: a.id,
          message: `Duplicate adapter declaration: ${a.id}`,
        });
        continue;
      }
      seenAdapters.add(a.id);
      checkedAdapters.push(a.id);
      const union = unionMap.get(a.unionId);
      if (union === undefined) {
        if (!seenUnions.has(a.unionId)) {
          violations.push({
            code: "unfollowable-construct",
            target: `adapter:${a.id}`,
            symbol: a.unionId,
            message: `Adapter ${a.id} references unknown union ${a.unionId}`,
          });
        }
        continue;
      }
      const pf = parsedFiles.get(a.file);
      if (pf === undefined) continue;
      const fn =
        findFunctionInFile(pf, a.fn) ??
        (a.style === "object-map"
          ? (() => {
              const obj = findExportedValueNode(pf, a.fn);
              if (obj !== null && nodeType(obj) === "ObjectExpression") {
                return {
                  name: a.fn,
                  node: obj,
                  body: obj,
                  params: [] as ReadonlyArray<AstNode>,
                  isGenerator: false,
                  isAsync: false,
                };
              }
              return null;
            })()
          : null);
      if (fn === null) {
        violations.push({
          code: "unfollowable-construct",
          target: `adapter:${a.id}`,
          file: a.file,
          symbol: a.fn,
          message: `Adapter function ${a.fn} not found in ${a.file}`,
        });
        unchecked.push({
          target: `adapter:${a.id}`,
          reason: `function ${a.fn} not found in ${a.file}`,
        });
        continue;
      }
      analyzeAdapter({
        adapter: a,
        union,
        file: pf,
        fn,
        violations,
        unchecked,
      });
    }
  }

  return {
    checkedResources,
    checkedFunctions,
    checkedUnions,
    checkedAdapters,
    coveredByErasure,
    retainedResources,
    unchecked,
    totals: {
      resources: Arr.dedupe(checkedResources).length,
      readFunctions: readFnCount,
      writeFunctions: writeFnCount,
      erasureRoutines: erasureRoutineCount,
      coveredByErasure: Arr.dedupe(coveredByErasure).length,
      retainedResources: retainedResources.length,
      unions: Arr.dedupe(checkedUnions).length,
      adapters: Arr.dedupe(checkedAdapters).length,
      controls: 0,
      checkedSources,
      unchecked: unchecked.length,
    },
    violations,
  };
};

const activeRulesFor = (
  input: ResourceOutcomeInput
): ReadonlyArray<ResourceOutcomeViolationCode> => {
  if (input.requiredRules !== undefined) {
    return Arr.sort(Arr.dedupe(input.requiredRules), Order.String);
  }
  const rules: Array<ResourceOutcomeViolationCode> = [];
  if (
    input.resourceRegistry !== undefined &&
    input.resourceRegistry.resources.length > 0
  ) {
    for (const r of RESOURCE_RULES) rules.push(r);
  }
  if (
    input.outcomeRegistry !== undefined &&
    input.outcomeRegistry.adapters.length > 0
  ) {
    for (const r of OUTCOME_RULES) rules.push(r);
  }
  return Arr.sort(Arr.dedupe(rules), Order.String);
};

const countOccurrences = (haystack: string, needle: string): number => {
  if (needle.length === 0) return 0;
  let count = 0;
  let offset = 0;
  while (offset <= haystack.length) {
    const idx = Str.indexOf(needle)(Str.slice(offset)(haystack));
    if (Option.isNone(idx)) break;
    count += 1;
    offset += idx.value + needle.length;
  }
  return count;
};

const verifyControls = (
  input: ResourceOutcomeInput,
  sources: ReadonlyArray<ResourceOutcomeSource>,
  baseCodes: ReadonlySet<string>,
  violations: Array<ResourceOutcomeFinding>
): ReadonlyArray<string> => {
  const checkedControls: Array<string> = [];
  const seenIds = new Set<string>();
  const seenMutations = new Set<string>();
  const coveredRules = new Set<string>();
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );

  for (const ctrl of kit.sortBy(input.controls, (c) => c.id)) {
    checkedControls.push(ctrl.id);
    if (seenIds.has(ctrl.id)) {
      violations.push({
        code: "control-duplicate",
        target: `control:${ctrl.id}`,
        symbol: ctrl.id,
        message: `Duplicate planted control id: ${ctrl.id}`,
      });
      continue;
    }
    seenIds.add(ctrl.id);

    const mutKey = canonicalJson([
      ctrl.expectedCode,
      ctrl.file,
      ctrl.find,
      ctrl.replace,
    ]);
    if (seenMutations.has(mutKey)) {
      violations.push({
        code: "control-duplicate",
        target: `control:${ctrl.id}`,
        symbol: ctrl.id,
        message: `Duplicate planted control mutation for ${ctrl.expectedCode}`,
      });
      continue;
    }
    seenMutations.add(mutKey);
    coveredRules.add(ctrl.expectedCode);

    if (ctrl.find === ctrl.replace) {
      violations.push({
        code: "control-noop",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.id,
        message: `Planted control ${ctrl.id} is a no-op (find equals replace)`,
      });
      continue;
    }

    const content = sourceMap.get(ctrl.file);
    if (content === undefined || content === null) {
      violations.push({
        code: "control-noop",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.id,
        message: `Planted control ${ctrl.id} target file ${ctrl.file} is missing or unreadable`,
      });
      continue;
    }

    const hits = countOccurrences(content, ctrl.find);
    if (hits !== 1) {
      violations.push({
        code: "control-noop",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.id,
        message: `Planted control ${ctrl.id} matched ${String(hits)} times in ${ctrl.file} (expected exactly 1)`,
      });
      continue;
    }

    const mutatedContent = Str.replace(ctrl.find, ctrl.replace)(content);
    if (mutatedContent === content) {
      violations.push({
        code: "control-noop",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.id,
        message: `Planted control ${ctrl.id} left ${ctrl.file} unchanged`,
      });
      continue;
    }

    const mutatedSources = Arr.map(sources, (s) =>
      s.path === ctrl.file ? { path: s.path, content: mutatedContent } : s
    );
    const mutResult = evaluateCore(input, mutatedSources);
    const mutCodes = sortStrings(
      Arr.dedupe(Arr.map(mutResult.violations, (v) => v.code))
    );
    const newCodes = Arr.filter(mutCodes, (c) => !baseCodes.has(c));

    if (newCodes.length === 0) {
      violations.push({
        code: "control-unnoticed",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.expectedCode,
        message: `Planted control ${ctrl.id} for ${ctrl.expectedCode} was not noticed`,
      });
      continue;
    }

    if (newCodes.length !== 1 || newCodes[0] !== ctrl.expectedCode) {
      violations.push({
        code: "control-wrong-rule",
        target: `control:${ctrl.id}`,
        file: ctrl.file,
        symbol: ctrl.expectedCode,
        message: `Planted control ${ctrl.id} expected [${ctrl.expectedCode}] but triggered [${Arr.join(", ")(newCodes)}]`,
      });
    }
  }

  for (const rule of activeRulesFor(input)) {
    if (!coveredRules.has(rule)) {
      violations.push({
        code: "control-missing",
        target: `rule:${rule}`,
        symbol: rule,
        message: `Missing planted control for active rule ${rule}`,
      });
    }
  }

  return checkedControls;
};

const evaluateDecoded = (
  input: ResourceOutcomeInput,
  sources: ReadonlyArray<ResourceOutcomeSource>
): ResourceOutcomeVerdict => {
  if (sources.length > MAX_RESOURCE_OUTCOME_SOURCES) {
    return refuseWithSeamId(
      `Source count must not exceed ${String(MAX_RESOURCE_OUTCOME_SOURCES)}`,
      input.seamId
    );
  }
  if (!kit.uniqueBy(sources, (s) => s.path)) {
    return refuseWithSeamId("Source paths must be unique", input.seamId);
  }
  if (
    Arr.some(
      sources,
      (s) =>
        !isNonBlankWellFormed(s.path) ||
        (s.content !== null &&
          (!s.content.isWellFormed() ||
            s.content.length > MAX_RESOURCE_OUTCOME_SOURCE_CHARS))
    )
  ) {
    return refuseWithSeamId(
      "Source paths and contents must be well-formed UTF-16 within size cap",
      input.seamId
    );
  }

  const hasResources =
    input.resourceRegistry !== undefined &&
    input.resourceRegistry.resources.length > 0;
  const hasOutcomes =
    input.outcomeRegistry !== undefined &&
    (input.outcomeRegistry.unions.length > 0 ||
      input.outcomeRegistry.adapters.length > 0);

  if (!hasResources && !hasOutcomes) {
    return buildVerdict({
      seamId: input.seamId,
      inputDigest: computeResourceOutcomeInputDigest(input),
      sourcesDigest: computeResourceOutcomeSourcesDigest(sources),
      checkedResources: [],
      checkedFunctions: [],
      checkedUnions: [],
      checkedAdapters: [],
      checkedControls: [],
      coveredByErasure: [],
      retainedResources: [],
      unchecked: [],
      totals: EMPTY_TOTALS,
      violations: [
        {
          code: "empty-declaration",
          target: "<declaration>",
          message:
            "Declaration must include at least one resource or outcome union and adapter",
        },
      ],
    });
  }

  const core = evaluateCore(input, sources);
  const violations: Array<ResourceOutcomeFinding> = [...core.violations];
  const baseCodes = new Set<string>(Arr.map(core.violations, (v) => v.code));

  if (
    core.totals.resources === 0 &&
    core.totals.unions === 0 &&
    core.totals.adapters === 0
  ) {
    violations.push({
      code: "empty-declaration",
      target: "<declaration>",
      message: "Zero resources, unions, and adapters were checked",
    });
  }

  const checkedControls = verifyControls(input, sources, baseCodes, violations);

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeResourceOutcomeInputDigest(input),
    sourcesDigest: computeResourceOutcomeSourcesDigest(sources),
    checkedResources: core.checkedResources,
    checkedFunctions: core.checkedFunctions,
    checkedUnions: core.checkedUnions,
    checkedAdapters: core.checkedAdapters,
    checkedControls,
    coveredByErasure: core.coveredByErasure,
    retainedResources: core.retainedResources,
    unchecked: core.unchecked,
    totals: {
      ...core.totals,
      controls: Arr.dedupe(checkedControls).length,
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

export const evaluateResourceOutcomeSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<ResourceOutcomeSource>;
}): ResourceOutcomeVerdict => {
  const decoded = decodeResourceOutcomeInput(input.input);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(
      `Invalid resource-outcome input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  }
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateResourceOutcomeSeamJsonWithSources = (input: {
  readonly json: string;
  readonly sources: ReadonlyArray<ResourceOutcomeSource>;
}): ResourceOutcomeVerdict => {
  const parsed = parseStrictJson(input.json);
  if (Result.isFailure(parsed)) {
    return refuseResourceOutcomeSeam(parsed.failure.message);
  }
  return evaluateResourceOutcomeSeamWithSources({
    input: parsed.success,
    sources: input.sources,
  });
};
