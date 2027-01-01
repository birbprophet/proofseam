import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
} from "./text.ts";

export const ENV_BINDING_SCHEMA_VERSION = "env-binding-seam/1" as const;

export const MAX_ENV_BINDING_NAME_LENGTH = 128;
export const MAX_ENV_BINDING_SYMBOL_LENGTH = 256;
export const MAX_ENV_BINDING_EVIDENCE_LENGTH = 512;
export const MAX_ENV_BINDINGS_PER_LAYER = 512;
export const MAX_ENV_WRAPPERS = 64;
export const MAX_ENV_BINDING_SOURCE_CHARS = 512_000;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const boundedNonBlank = (max: number, label: string) =>
  NB.check(
    S.makeFilter(
      (s: string) =>
        s.length <= max ||
        `${label} length must not exceed ${String(max)} characters`
    )
  );

export const EnvBindingNameText = boundedNonBlank(
  MAX_ENV_BINDING_NAME_LENGTH,
  "binding name"
);
export type EnvBindingNameText = typeof EnvBindingNameText.Type;

export const EnvBindingSymbol = boundedNonBlank(
  MAX_ENV_BINDING_SYMBOL_LENGTH,
  "symbol"
);
export type EnvBindingSymbol = typeof EnvBindingSymbol.Type;

export const EnvBindingEvidenceText = boundedNonBlank(
  MAX_ENV_BINDING_EVIDENCE_LENGTH,
  "evidence"
);
export type EnvBindingEvidenceText = typeof EnvBindingEvidenceText.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const EnvBindingRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type EnvBindingRepoPath = typeof EnvBindingRepoPath.Type;

export const EnvBindingKind = Lit(["env", "secret"]);
export type EnvBindingKind = typeof EnvBindingKind.Type;

export const EnvBindingNecessity = Lit(["required", "optional"]);
export type EnvBindingNecessity = typeof EnvBindingNecessity.Type;

export const EnvUnsetBehavior = Lit([
  "default-off",
  "default-on",
  "fail-closed",
  "ambiguous",
  "unset",
]);
export type EnvUnsetBehavior = typeof EnvUnsetBehavior.Type;

export const EnvIacSource = Lit([
  "literal",
  "secret-ref",
  "passthrough",
  "var-ref",
  "unset",
]);
export type EnvIacSource = typeof EnvIacSource.Type;

export const EnvWrapperAction = Lit([
  "forward",
  "pass",
  "strip",
  "unset",
  "omit",
]);
export type EnvWrapperAction = typeof EnvWrapperAction.Type;

export const EnvWrapperMode = Lit(["passthrough", "allowlist", "denylist"]);
export type EnvWrapperMode = typeof EnvWrapperMode.Type;

export const EnvSecretGrantStatus = Lit(["granted", "denied"]);
export type EnvSecretGrantStatus = typeof EnvSecretGrantStatus.Type;

export const EnvBindingLayer = Lit([
  "input",
  "worker-runtime",
  "stack-iac",
  "deploy-wrapper",
  "secret-grant",
  "source",
]);
export type EnvBindingLayer = typeof EnvBindingLayer.Type;

export const WorkerRuntimeBinding = St({
  name: EnvBindingNameText,
  kind: EnvBindingKind,
  necessity: EnvBindingNecessity,
  defaultOffRequired: Opt(S.Boolean),
  defaultOffWhenUnset: Opt(S.Boolean),
  unsetBehavior: Opt(EnvUnsetBehavior),
  defaultExpression: Opt(EnvBindingEvidenceText),
  symbol: Opt(EnvBindingSymbol),
  sourcePath: Opt(EnvBindingRepoPath),
});
export type WorkerRuntimeBinding = typeof WorkerRuntimeBinding.Type;

export const StackIacBinding = St({
  name: EnvBindingNameText,
  kind: EnvBindingKind,
  source: Opt(EnvIacSource),
  passthrough: Opt(S.Boolean),
  symbol: Opt(EnvBindingSymbol),
  sourcePath: Opt(EnvBindingRepoPath),
});
export type StackIacBinding = typeof StackIacBinding.Type;

export const DeployWrapperBinding = St({
  name: EnvBindingNameText,
  action: EnvWrapperAction,
  kind: Opt(EnvBindingKind),
  reason: Opt(EnvBindingEvidenceText),
});
export type DeployWrapperBinding = typeof DeployWrapperBinding.Type;

export const DeployWrapperScript = St({
  wrapperId: EnvBindingNameText,
  mode: EnvWrapperMode,
  scrubsEnv: Opt(S.Boolean),
  allowlist: Opt(A(EnvBindingNameText)),
  denylist: Opt(A(EnvBindingNameText)),
  unsetNames: Opt(A(EnvBindingNameText)),
  bindings: A(DeployWrapperBinding),
  sourcePath: Opt(EnvBindingRepoPath),
});
export type DeployWrapperScript = typeof DeployWrapperScript.Type;

export const SecretGrantEntry = St({
  name: EnvBindingNameText,
  status: EnvSecretGrantStatus,
  scope: Opt(EnvBindingEvidenceText),
  symbol: Opt(EnvBindingSymbol),
  sourcePath: Opt(EnvBindingRepoPath),
});
export type SecretGrantEntry = typeof SecretGrantEntry.Type;

export const EnvBindingInput = St({
  schemaVersion: L(ENV_BINDING_SCHEMA_VERSION),
  seamId: NB,
  runtimeBindings: A(WorkerRuntimeBinding),
  stackBindings: A(StackIacBinding),
  deployWrappers: A(DeployWrapperScript),
  secretGrants: A(SecretGrantEntry),
});
export type EnvBindingInput = typeof EnvBindingInput.Type;

export interface EnvBindingSource {
  readonly path: string;
  readonly content: string | null;
}

export const EnvBindingViolationCode = Lit([
  "invalid-input",
  "empty-runtime-bindings",
  "empty-stack-bindings",
  "empty-deploy-wrappers",
  "invalid-binding-name",
  "duplicate-binding",
  "duplicate-wrapper",
  "case-collision",
  "missing-in-worker-runtime",
  "missing-in-stack-iac",
  "missing-in-deploy-wrapper",
  "wrapper-silent-strip",
  "kind-mismatch",
  "missing-secret-grant",
  "secret-grant-denied",
  "orphan-secret-grant",
  "non-secret-granted-as-secret",
  "default-off-missing",
  "default-off-violated",
  "ambiguous-unset-behavior",
  "truthy-default-expression",
  "unresolved-source",
  "unwired-symbol",
]);
export type EnvBindingViolationCode = typeof EnvBindingViolationCode.Type;

export const EnvBindingFinding = St({
  code: EnvBindingViolationCode,
  layer: EnvBindingLayer,
  binding: NB,
  wrapperId: Opt(NB),
  expectedKind: Opt(EnvBindingKind),
  observedKind: Opt(EnvBindingKind),
  message: NB,
});
export type EnvBindingFinding = typeof EnvBindingFinding.Type;

export const EnvBindingTotals = St({
  runtimeBindings: StrictNat,
  stackBindings: StrictNat,
  deployWrappers: StrictNat,
  secretGrants: StrictNat,
  checkedBindings: StrictNat,
  defaultOffChecked: StrictNat,
  defaultOffSatisfied: StrictNat,
});
export type EnvBindingTotals = typeof EnvBindingTotals.Type;

export const EnvBindingVerdict = St({
  schemaVersion: L(ENV_BINDING_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedBindings: A(NB),
  checkedWrappers: A(NB),
  totals: EnvBindingTotals,
  violations: A(EnvBindingFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type EnvBindingVerdict = typeof EnvBindingVerdict.Type;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const BINDING_NAME_RE = /^[A-Za-z_][A-Za-z0-9_]*$/u;

const findForbiddenObjectKey = (value: unknown, depth = 0): string | null => {
  if (depth > 64) return null;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = findForbiddenObjectKey(item, depth + 1);
      if (hit !== null) return hit;
    }
    return null;
  }
  if (!isPlainRecord(value)) return null;
  for (const key of Rec.keys(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = findForbiddenObjectKey(value[key], depth + 1);
    if (hit !== null) return hit;
  }
  return null;
};

const rawDecodeEnvBindingInput = decodeStrict(EnvBindingInput);

const checkWrapperListLimits = (
  wrappers: ReadonlyArray<DeployWrapperScript>
): Result.Result<void, string> => {
  for (const w of wrappers) {
    if (w.bindings.length > MAX_ENV_BINDINGS_PER_LAYER)
      return Result.fail(
        `deployWrapper ${w.wrapperId} bindings exceed max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    if ((w.allowlist?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER)
      return Result.fail(
        `deployWrapper ${w.wrapperId} allowlist exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    if ((w.denylist?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER)
      return Result.fail(
        `deployWrapper ${w.wrapperId} denylist exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    if ((w.unsetNames?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER)
      return Result.fail(
        `deployWrapper ${w.wrapperId} unsetNames exceed max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
  }
  return Result.succeed(undefined);
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalRuntimeBinding = (b: WorkerRuntimeBinding) => ({
  name: b.name,
  kind: b.kind,
  necessity: b.necessity,
  ...(b.defaultOffRequired === undefined
    ? {}
    : { defaultOffRequired: b.defaultOffRequired }),
  ...(b.defaultOffWhenUnset === undefined
    ? {}
    : { defaultOffWhenUnset: b.defaultOffWhenUnset }),
  ...(b.unsetBehavior === undefined ? {} : { unsetBehavior: b.unsetBehavior }),
  ...(b.defaultExpression === undefined
    ? {}
    : { defaultExpression: b.defaultExpression }),
  ...(b.symbol === undefined ? {} : { symbol: b.symbol }),
  ...(b.sourcePath === undefined ? {} : { sourcePath: b.sourcePath }),
});

const canonicalStackBinding = (b: StackIacBinding) => ({
  name: b.name,
  kind: b.kind,
  ...(b.source === undefined ? {} : { source: b.source }),
  ...(b.passthrough === undefined ? {} : { passthrough: b.passthrough }),
  ...(b.symbol === undefined ? {} : { symbol: b.symbol }),
  ...(b.sourcePath === undefined ? {} : { sourcePath: b.sourcePath }),
});

const canonicalWrapperBinding = (b: DeployWrapperBinding) => ({
  name: b.name,
  action: b.action,
  ...(b.kind === undefined ? {} : { kind: b.kind }),
  ...(b.reason === undefined ? {} : { reason: b.reason }),
});

const canonicalWrapper = (w: DeployWrapperScript) => ({
  wrapperId: w.wrapperId,
  mode: w.mode,
  ...(w.scrubsEnv === undefined ? {} : { scrubsEnv: w.scrubsEnv }),
  ...(w.allowlist === undefined ? {} : { allowlist: sortStrings(w.allowlist) }),
  ...(w.denylist === undefined ? {} : { denylist: sortStrings(w.denylist) }),
  ...(w.unsetNames === undefined
    ? {}
    : { unsetNames: sortStrings(w.unsetNames) }),
  bindings: kit.sortBy(Arr.map(w.bindings, canonicalWrapperBinding), (b) =>
    canonicalJson([b.name, canonicalJson(b)])
  ),
  ...(w.sourcePath === undefined ? {} : { sourcePath: w.sourcePath }),
});

const canonicalSecretGrant = (g: SecretGrantEntry) => ({
  name: g.name,
  status: g.status,
  ...(g.scope === undefined ? {} : { scope: g.scope }),
  ...(g.symbol === undefined ? {} : { symbol: g.symbol }),
  ...(g.sourcePath === undefined ? {} : { sourcePath: g.sourcePath }),
});

export const computeEnvBindingInputDigest = (input: EnvBindingInput): H =>
  digestOf("env-binding-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      runtimeBindings: kit.sortBy(
        Arr.map(input.runtimeBindings, canonicalRuntimeBinding),
        (b) => canonicalJson([b.name, canonicalJson(b)])
      ),
      stackBindings: kit.sortBy(
        Arr.map(input.stackBindings, canonicalStackBinding),
        (b) => canonicalJson([b.name, canonicalJson(b)])
      ),
      deployWrappers: kit.sortBy(
        Arr.map(input.deployWrappers, canonicalWrapper),
        (w) => canonicalJson([w.wrapperId, canonicalJson(w)])
      ),
      secretGrants: kit.sortBy(
        Arr.map(input.secretGrants, canonicalSecretGrant),
        (g) => canonicalJson([g.name, canonicalJson(g)])
      ),
    }),
  ]);

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("env-binding-malformed-utf16/1", units);
};

export const computeEnvBindingSourcesDigest = (
  sources: ReadonlyArray<EnvBindingSource>
): H =>
  digestOf(
    "env-binding-sources/1",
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

export const envBindingSourcePaths = (
  input: EnvBindingInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe([
      ...Arr.flatMap(input.runtimeBindings, (b) =>
        b.sourcePath === undefined ? [] : [b.sourcePath]
      ),
      ...Arr.flatMap(input.stackBindings, (b) =>
        b.sourcePath === undefined ? [] : [b.sourcePath]
      ),
      ...Arr.flatMap(input.deployWrappers, (w) =>
        w.sourcePath === undefined ? [] : [w.sourcePath]
      ),
      ...Arr.flatMap(input.secretGrants, (g) =>
        g.sourcePath === undefined ? [] : [g.sourcePath]
      ),
    ])
  );

const EMPTY_TOTALS: EnvBindingTotals = {
  runtimeBindings: 0,
  stackBindings: 0,
  deployWrappers: 0,
  secretGrants: 0,
  checkedBindings: 0,
  defaultOffChecked: 0,
  defaultOffSatisfied: 0,
};

const findingSortKey = (f: EnvBindingFinding): string =>
  canonicalJson([
    f.code,
    f.layer,
    f.binding,
    f.wrapperId ?? "",
    f.expectedKind ?? "",
    f.observedKind ?? "",
    f.message,
  ]);

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const ENV_REF_SRC = "(?:process\\.)?env\\.([A-Za-z_][A-Za-z0-9_]*)";
const ENABLE_LITERAL_SRC =
  "(?:true|1|\"(?:true|1|on|yes|enabled)\"|'(?:true|1|on|yes|enabled)')";
const FALSY_LITERAL_SRC = "(?:false|0|\"\"|'')";
const DEFAULT_OFF_FALLBACK_SRC =
  "(?:false|0|\"\"|''|\"false\"|'false'|\"0\"|'0')";

const SAFE_FALSY_LITERAL_RE = new RegExp(`^${FALSY_LITERAL_SRC}$`, "u");
const SAFE_STRICT_EQ_ENABLE_RE = new RegExp(
  `^${ENV_REF_SRC}[ \\t]*===[ \\t]*${ENABLE_LITERAL_SRC}$`,
  "u"
);
const SAFE_FALLBACK_STRICT_EQ_RE = new RegExp(
  `^\\([ \\t]*${ENV_REF_SRC}[ \\t]*(?:\\?\\?|\\|\\|)[ \\t]*${DEFAULT_OFF_FALLBACK_SRC}[ \\t]*\\)[ \\t]*===[ \\t]*${ENABLE_LITERAL_SRC}$`,
  "u"
);
const SAFE_FALSY_FALLBACK_RE = new RegExp(
  `^${ENV_REF_SRC}[ \\t]*(?:\\?\\?|\\|\\|)[ \\t]*${FALSY_LITERAL_SRC}$`,
  "u"
);

const isShellPath = (filePath: string): boolean =>
  Str.endsWith(".sh")(filePath) ||
  Str.endsWith(".bash")(filePath) ||
  Str.endsWith(".zsh")(filePath);

const escapeRegex = (s: string): string =>
  Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")(s);

const containsStandaloneSymbol = (
  stripped: string,
  symbol: string
): boolean => {
  const re = new RegExp(
    `(?<![A-Za-z0-9_$])${escapeRegex(symbol)}(?![A-Za-z0-9_$])`,
    "u"
  );
  return re.test(stripped);
};

export const envSchemaOps = {
  FORBIDDEN_KEYS,
  BINDING_NAME_RE,
  findForbiddenObjectKey,
  rawDecodeEnvBindingInput,
  checkWrapperListLimits,
  sortStrings,
  canonicalRuntimeBinding,
  canonicalStackBinding,
  canonicalWrapperBinding,
  canonicalWrapper,
  canonicalSecretGrant,
  digestSourceContent,
  EMPTY_TOTALS,
  findingSortKey,
  extractSeamId,
  SAFE_FALSY_LITERAL_RE,
  SAFE_STRICT_EQ_ENABLE_RE,
  SAFE_FALLBACK_STRICT_EQ_RE,
  SAFE_FALSY_FALLBACK_RE,
  isShellPath,
  containsStandaloneSymbol,
};
