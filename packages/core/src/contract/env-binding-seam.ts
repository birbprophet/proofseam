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
import { parseStrictJson } from "./strict-json.ts";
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

const isValidBindingName = (name: string): boolean =>
  name === Str.trim(name) &&
  BINDING_NAME_RE.test(name) &&
  !FORBIDDEN_KEYS.has(name);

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

export const decodeEnvBindingInput = (
  raw: unknown
): Result.Result<EnvBindingInput, string> => {
  const forbidden = findForbiddenObjectKey(raw);
  if (forbidden !== null) {
    return Result.fail(`Forbidden prototype-pollution key: ${forbidden}`);
  }
  const decoded = rawDecodeEnvBindingInput(raw);
  if (Result.isFailure(decoded)) {
    return Result.fail(`Invalid env-binding input: ${decoded.failure.message}`);
  }
  const input = decoded.success;
  if (input.runtimeBindings.length > MAX_ENV_BINDINGS_PER_LAYER) {
    return Result.fail(
      `runtimeBindings exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
    );
  }
  if (input.stackBindings.length > MAX_ENV_BINDINGS_PER_LAYER) {
    return Result.fail(
      `stackBindings exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
    );
  }
  if (input.secretGrants.length > MAX_ENV_BINDINGS_PER_LAYER) {
    return Result.fail(
      `secretGrants exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
    );
  }
  if (input.deployWrappers.length > MAX_ENV_WRAPPERS) {
    return Result.fail(
      `deployWrappers exceeds max ${String(MAX_ENV_WRAPPERS)}`
    );
  }
  for (const w of input.deployWrappers) {
    if (w.bindings.length > MAX_ENV_BINDINGS_PER_LAYER) {
      return Result.fail(
        `deployWrapper ${w.wrapperId} bindings exceed max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    }
    if ((w.allowlist?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER) {
      return Result.fail(
        `deployWrapper ${w.wrapperId} allowlist exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    }
    if ((w.denylist?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER) {
      return Result.fail(
        `deployWrapper ${w.wrapperId} denylist exceeds max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    }
    if ((w.unsetNames?.length ?? 0) > MAX_ENV_BINDINGS_PER_LAYER) {
      return Result.fail(
        `deployWrapper ${w.wrapperId} unsetNames exceed max ${String(MAX_ENV_BINDINGS_PER_LAYER)}`
      );
    }
  }
  return Result.succeed(input);
};

export const decodeEnvBindingInputJson = (
  raw: string
): Result.Result<EnvBindingInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return decodeEnvBindingInput(parsed.success);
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

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedBindings: ReadonlyArray<string>;
  readonly checkedWrappers: ReadonlyArray<string>;
  readonly totals: EnvBindingTotals;
  readonly violations: ReadonlyArray<EnvBindingFinding>;
}): EnvBindingVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedBindings = sortStrings(Arr.dedupe(body.checkedBindings));
  const checkedWrappers = sortStrings(Arr.dedupe(body.checkedWrappers));
  const violations = kit.sortBy(body.violations, findingSortKey);
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: ENV_BINDING_SCHEMA_VERSION,
    seamId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedBindings,
    checkedWrappers,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("env-binding-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (message: string, seamId: string): EnvBindingVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedBindings: [],
    checkedWrappers: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        layer: "input",
        binding: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Env binding input was refused",
      },
    ],
  });

export const refuseEnvBindingSeam = (message: string): EnvBindingVerdict =>
  refuseWithSeamId(message, "<input>");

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

const matchesBindingRef = (
  match: RegExpExecArray | null,
  bindingName: string | undefined
): boolean => {
  if (match === null) return false;
  if (bindingName === undefined) return true;
  return match[1] === bindingName;
};

const isTruthyDefaultExpressionFor = (
  expr: string,
  bindingName: string | undefined
): boolean => {
  const trimmed = Str.trim(expr);
  if (trimmed === "") return true;
  if (SAFE_FALSY_LITERAL_RE.test(trimmed)) return false;
  if (matchesBindingRef(SAFE_STRICT_EQ_ENABLE_RE.exec(trimmed), bindingName)) {
    return false;
  }
  if (
    matchesBindingRef(SAFE_FALLBACK_STRICT_EQ_RE.exec(trimmed), bindingName)
  ) {
    return false;
  }
  if (matchesBindingRef(SAFE_FALSY_FALLBACK_RE.exec(trimmed), bindingName)) {
    return false;
  }
  return true;
};

export const isTruthyDefaultExpression = (expr: string): boolean =>
  isTruthyDefaultExpressionFor(expr, undefined);

const isShellPath = (filePath: string): boolean =>
  Str.endsWith(".sh")(filePath) ||
  Str.endsWith(".bash")(filePath) ||
  Str.endsWith(".zsh")(filePath);

const stripSourceCommentsAndStrings = (
  content: string,
  filePath: string
): string => {
  const out: Array<string> = [];
  const n = content.length;
  const shell = isShellPath(filePath);
  let i = 0;
  while (i < n) {
    const ch = content[i];
    const next = content[i + 1];
    if (shell && ch === "#") {
      while (i < n && content[i] !== "\n") {
        out.push(" ");
        i += 1;
      }
      continue;
    }
    if (!shell && ch === "/" && next === "/") {
      while (i < n && content[i] !== "\n") {
        out.push(" ");
        i += 1;
      }
      continue;
    }
    if (!shell && ch === "/" && next === "*") {
      out.push(" ", " ");
      i += 2;
      while (i < n && !(content[i] === "*" && content[i + 1] === "/")) {
        out.push(content[i] === "\n" ? "\n" : " ");
        i += 1;
      }
      if (i + 1 < n) {
        out.push(" ", " ");
        i += 2;
      }
      continue;
    }
    if (ch === '"' || ch === "'" || (!shell && ch === "`")) {
      const quote = ch;
      out.push(" ");
      i += 1;
      while (i < n) {
        const cur = content[i];
        if (cur === "\\" && i + 1 < n) {
          out.push(" ", content[i + 1] === "\n" ? "\n" : " ");
          i += 2;
          continue;
        }
        out.push(cur === "\n" ? "\n" : " ");
        i += 1;
        if (cur === quote) break;
      }
      continue;
    }
    out.push(ch ?? "");
    i += 1;
  }
  return Arr.join(out, "");
};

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

const SHELL_GLOB_RE = /[*?[\]]/u;
const EVAL_STRIP_KEYWORD_RE =
  /(?<![A-Za-z0-9_$])(?:unset|env)(?![A-Za-z0-9_$])/u;
const MAX_SHELL_SCAN_QUEUE = 256;

interface ShellToken {
  readonly value: string;
  readonly quoted: boolean;
  readonly dynamic: boolean;
  readonly assignment: boolean;
}

interface ShellStripScan {
  readonly strippedNames: ReadonlySet<string>;
  readonly unresolvedReasons: ReadonlyArray<string>;
}

const isShellSeparator = (ch: string): boolean =>
  ch === "\n" ||
  ch === ";" ||
  ch === "&" ||
  ch === "|" ||
  ch === "(" ||
  ch === ")" ||
  ch === "{" ||
  ch === "}";

const isShellSpace = (ch: string): boolean =>
  ch === " " || ch === "\t" || ch === "\r";

const skipLineContinuation = (content: string, idx: number): number => {
  if (content[idx] !== "\\") return idx;
  if (content[idx + 1] === "\n") return idx + 2;
  if (content[idx + 1] === "\r" && content[idx + 2] === "\n") return idx + 3;
  return idx;
};

const extractCommandSubstitution = (
  content: string,
  startIdx: number
): { readonly body: string; readonly endIdx: number } => {
  let depth = 1;
  let i = startIdx;
  const n = content.length;
  while (i < n && depth > 0) {
    const cont = skipLineContinuation(content, i);
    if (cont !== i) {
      i = cont;
      continue;
    }
    const ch = content[i];
    if (ch === "'") {
      i += 1;
      while (i < n && content[i] !== "'") i += 1;
      if (i < n) i += 1;
      continue;
    }
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "$" && content[i + 1] === "(") {
      depth += 1;
      i += 2;
      continue;
    }
    if (ch === ")") {
      depth -= 1;
      if (depth === 0) {
        return { body: Str.slice(startIdx, i)(content), endIdx: i + 1 };
      }
      i += 1;
      continue;
    }
    i += 1;
  }
  return { body: Str.slice(startIdx)(content), endIdx: n };
};

const extractBacktickSubstitution = (
  content: string,
  startIdx: number
): { readonly body: string; readonly endIdx: number } => {
  let i = startIdx;
  const n = content.length;
  while (i < n) {
    const ch = content[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "`") {
      return { body: Str.slice(startIdx, i)(content), endIdx: i + 1 };
    }
    i += 1;
  }
  return { body: Str.slice(startIdx)(content), endIdx: n };
};

const tokenizeShellCommands = (
  content: string
): {
  readonly commands: ReadonlyArray<ReadonlyArray<ShellToken>>;
  readonly nestedBodies: ReadonlyArray<string>;
} => {
  const commands: Array<Array<ShellToken>> = [];
  const nestedBodies: Array<string> = [];
  let current: Array<ShellToken> = [];
  const flushCommand = (): void => {
    if (current.length > 0) {
      commands.push(current);
      current = [];
    }
  };
  const n = content.length;
  let i = 0;
  while (i < n) {
    const cont = skipLineContinuation(content, i);
    if (cont !== i) {
      i = cont;
      continue;
    }
    const ch = content[i] ?? "";
    if (isShellSpace(ch)) {
      i += 1;
      continue;
    }
    if (ch === "#") {
      while (i < n && content[i] !== "\n") i += 1;
      continue;
    }
    if (isShellSeparator(ch)) {
      flushCommand();
      i += 1;
      continue;
    }
    let value = "";
    let quoted = false;
    let dynamic = false;
    let assignment = false;
    let sawQuoteBeforeEq = false;
    let wordStarted = false;
    while (i < n) {
      const innerCont = skipLineContinuation(content, i);
      if (innerCont !== i) {
        i = innerCont;
        continue;
      }
      const cur = content[i] ?? "";
      if (isShellSpace(cur) || isShellSeparator(cur)) break;
      if (cur === "#" && !wordStarted) break;
      if (cur === "'") {
        if (!assignment) sawQuoteBeforeEq = true;
        quoted = true;
        wordStarted = true;
        i += 1;
        while (i < n && content[i] !== "'") {
          value += content[i] ?? "";
          i += 1;
        }
        if (i < n) i += 1;
        continue;
      }
      if (cur === '"') {
        if (!assignment) sawQuoteBeforeEq = true;
        quoted = true;
        wordStarted = true;
        i += 1;
        while (i < n) {
          const dqCont = skipLineContinuation(content, i);
          if (dqCont !== i) {
            i = dqCont;
            continue;
          }
          const dc = content[i] ?? "";
          if (dc === '"') {
            i += 1;
            break;
          }
          if (dc === "\\" && i + 1 < n) {
            const next = content[i + 1] ?? "";
            if (next === '"' || next === "\\" || next === "$" || next === "`") {
              value += next;
              i += 2;
              continue;
            }
          }
          if (dc === "$" && content[i + 1] === "(") {
            dynamic = true;
            const sub = extractCommandSubstitution(content, i + 2);
            nestedBodies.push(sub.body);
            value += Str.slice(i, sub.endIdx)(content);
            i = sub.endIdx;
            continue;
          }
          if (dc === "`") {
            dynamic = true;
            const sub = extractBacktickSubstitution(content, i + 1);
            nestedBodies.push(sub.body);
            value += Str.slice(i, sub.endIdx)(content);
            i = sub.endIdx;
            continue;
          }
          if (dc === "$") {
            dynamic = true;
          }
          value += dc;
          i += 1;
        }
        continue;
      }
      if (cur === "\\" && i + 1 < n) {
        if (!assignment) sawQuoteBeforeEq = true;
        wordStarted = true;
        value += content[i + 1] ?? "";
        i += 2;
        continue;
      }
      if (cur === "$" && content[i + 1] === "(") {
        wordStarted = true;
        dynamic = true;
        const sub = extractCommandSubstitution(content, i + 2);
        nestedBodies.push(sub.body);
        value += Str.slice(i, sub.endIdx)(content);
        i = sub.endIdx;
        continue;
      }
      if (cur === "`") {
        wordStarted = true;
        dynamic = true;
        const sub = extractBacktickSubstitution(content, i + 1);
        nestedBodies.push(sub.body);
        value += Str.slice(i, sub.endIdx)(content);
        i = sub.endIdx;
        continue;
      }
      if (cur === "$") {
        dynamic = true;
      }
      if (cur === "=" && !assignment && !sawQuoteBeforeEq && wordStarted) {
        if (/^[A-Za-z_][A-Za-z0-9_]*$/u.test(value)) {
          assignment = true;
        }
      }
      wordStarted = true;
      value += cur;
      i += 1;
    }
    if (wordStarted) {
      current.push({ value, quoted, dynamic, assignment });
    }
  }
  flushCommand();
  return { commands, nestedBodies };
};

const isEnvCommandName = (name: string): boolean =>
  name === "env" || name === "/usr/bin/env" || name === "/bin/env";

const SHELL_CONTROL_KEYWORDS = new Set<string>([
  "if",
  "then",
  "elif",
  "else",
  "do",
  "while",
  "until",
  "!",
  "time",
]);

const envOperandAssignmentName = (value: string): string | null => {
  const eq = Option.getOrElse(Str.indexOf("=")(value), () => -1);
  if (eq <= 0) return null;
  const name = Str.slice(0, eq)(value);
  return BINDING_NAME_RE.test(name) ? name : null;
};

const scanShellEnvStrips = (
  content: string,
  declaredNames: ReadonlyArray<string>
): ShellStripScan => {
  const strippedNames = new Set<string>();
  const unresolvedReasons: Array<string> = [];
  const queue: Array<string> = [content];
  let processed = 0;

  while (queue.length > 0) {
    processed += 1;
    if (processed > MAX_SHELL_SCAN_QUEUE) {
      unresolvedReasons.push(
        "shell command nesting exceeded scanner queue limit"
      );
      break;
    }
    const text = queue.shift();
    if (text === undefined) continue;
    const { commands, nestedBodies } = tokenizeShellCommands(text);
    for (const body of nestedBodies) {
      queue.push(body);
    }

    for (const cmd of commands) {
      let idx = 0;
      let pendingIgnoreEnv = false;

      while (idx < cmd.length) {
        const head = cmd[idx];
        if (head === undefined) break;

        if (pendingIgnoreEnv && !isEnvCommandName(head.value)) {
          if (declaredNames.length === 0) {
            unresolvedReasons.push("exec -c with no declared bindings");
          }
          for (const name of declaredNames) {
            strippedNames.add(name);
          }
          pendingIgnoreEnv = false;
        }

        if (head.assignment) {
          idx += 1;
          continue;
        }

        if (!head.quoted && head.value === "time") {
          idx += 1;
          while (idx < cmd.length) {
            const flag = cmd[idx];
            if (flag === undefined) break;
            if (flag.value === "--") {
              idx += 1;
              break;
            }
            if (flag.value === "-p") {
              idx += 1;
              continue;
            }
            break;
          }
          continue;
        }

        if (!head.quoted && SHELL_CONTROL_KEYWORDS.has(head.value)) {
          idx += 1;
          continue;
        }

        if (head.value === "command" || head.value === "builtin") {
          idx += 1;
          while (idx < cmd.length) {
            const flag = cmd[idx];
            if (flag === undefined) break;
            if (flag.value === "--") {
              idx += 1;
              break;
            }
            if (/^-[A-Za-z]+$/u.test(flag.value)) {
              idx += 1;
              continue;
            }
            break;
          }
          continue;
        }

        if (head.value === "exec") {
          idx += 1;
          while (idx < cmd.length) {
            const flag = cmd[idx];
            if (flag === undefined) break;
            if (flag.value === "--") {
              idx += 1;
              break;
            }
            if (flag.value === "-a") {
              idx += 2;
              continue;
            }
            if (/^-[A-Za-z]+$/u.test(flag.value)) {
              const aIdx = Option.getOrElse(
                Str.indexOf("a")(flag.value),
                () => -1
              );
              const flagsBeforeArg =
                aIdx >= 0
                  ? Str.slice(1, aIdx)(flag.value)
                  : Str.slice(1)(flag.value);
              if (Str.includes("c")(flagsBeforeArg)) {
                pendingIgnoreEnv = true;
              }
              if (aIdx >= 0 && aIdx === flag.value.length - 1) {
                idx += 2;
                continue;
              }
              idx += 1;
              continue;
            }
            break;
          }
          continue;
        }

        if (head.value === "unset") {
          idx += 1;
          let stopFlags = false;
          let sawFunc = false;
          let sawVar = false;
          while (idx < cmd.length) {
            const arg = cmd[idx];
            if (arg === undefined) break;
            if (!stopFlags && arg.value === "--") {
              stopFlags = true;
              idx += 1;
              continue;
            }
            if (!stopFlags && /^-[vf]+$/u.test(arg.value)) {
              if (Str.includes("f")(arg.value)) sawFunc = true;
              if (Str.includes("v")(arg.value)) sawVar = true;
              idx += 1;
              continue;
            }
            if (!stopFlags && Str.startsWith("-")(arg.value)) {
              unresolvedReasons.push(`unresolved unset option: ${arg.value}`);
              idx += 1;
              continue;
            }
            if (arg.dynamic && !stopFlags) {
              unresolvedReasons.push(`dynamic unset target: ${arg.value}`);
              idx += 1;
              continue;
            }
            if (sawFunc && !sawVar) {
              idx += 1;
              continue;
            }
            if (arg.dynamic || (!arg.quoted && SHELL_GLOB_RE.test(arg.value))) {
              unresolvedReasons.push(`dynamic unset target: ${arg.value}`);
            } else if (BINDING_NAME_RE.test(arg.value)) {
              strippedNames.add(arg.value);
            }
            idx += 1;
          }
          break;
        }

        if (isEnvCommandName(head.value)) {
          idx += 1;
          let stopFlags = false;
          let ignoreEnv = pendingIgnoreEnv;
          pendingIgnoreEnv = false;
          const envUnsets = new Set<string>();
          const reSupplied = new Set<string>();
          while (idx < cmd.length) {
            const arg = cmd[idx];
            if (arg === undefined) break;
            if (!stopFlags && arg.value === "--") {
              stopFlags = true;
              idx += 1;
              continue;
            }
            if (
              !stopFlags &&
              (arg.value === "-i" ||
                arg.value === "--ignore-environment" ||
                arg.value === "-")
            ) {
              ignoreEnv = true;
              idx += 1;
              continue;
            }
            if (!stopFlags && (arg.value === "-u" || arg.value === "--unset")) {
              idx += 1;
              const target = cmd[idx];
              if (target === undefined) {
                unresolvedReasons.push("env -u missing operand");
                break;
              }
              if (target.dynamic || !BINDING_NAME_RE.test(target.value)) {
                unresolvedReasons.push(
                  `unresolved env -u target: ${target.value}`
                );
              } else {
                envUnsets.add(target.value);
              }
              idx += 1;
              continue;
            }
            if (!stopFlags && Str.startsWith("--unset=")(arg.value)) {
              const target = Str.slice(8)(arg.value);
              if (arg.dynamic || !BINDING_NAME_RE.test(target)) {
                unresolvedReasons.push(
                  `unresolved env --unset target: ${arg.value}`
                );
              } else {
                envUnsets.add(target);
              }
              idx += 1;
              continue;
            }
            if (
              !stopFlags &&
              Str.startsWith("-u")(arg.value) &&
              arg.value.length > 2
            ) {
              const target = Str.slice(2)(arg.value);
              if (arg.dynamic || !BINDING_NAME_RE.test(target)) {
                unresolvedReasons.push(
                  `unresolved env -u target: ${arg.value}`
                );
              } else {
                envUnsets.add(target);
              }
              idx += 1;
              continue;
            }
            if (
              !stopFlags &&
              (arg.value === "-S" ||
                Str.startsWith("--split-string")(arg.value))
            ) {
              unresolvedReasons.push(
                `unresolved env split-string flag: ${arg.value}`
              );
              idx += 1;
              continue;
            }
            if (!stopFlags && (arg.value === "-C" || arg.value === "--chdir")) {
              idx += 2;
              continue;
            }
            if (!stopFlags && /^-[A-Za-z]+$/u.test(arg.value)) {
              if (Str.includes("i")(arg.value)) ignoreEnv = true;
              if (Str.includes("u")(arg.value)) {
                idx += 1;
                const target = cmd[idx];
                if (target === undefined) {
                  unresolvedReasons.push("env -u missing operand");
                  break;
                }
                if (target.dynamic || !BINDING_NAME_RE.test(target.value)) {
                  unresolvedReasons.push(
                    `unresolved env -u target: ${target.value}`
                  );
                } else {
                  envUnsets.add(target.value);
                }
              }
              idx += 1;
              continue;
            }
            if (
              !stopFlags &&
              Str.startsWith("-")(arg.value) &&
              arg.value.length > 1
            ) {
              if (arg.dynamic) {
                unresolvedReasons.push(`dynamic env option: ${arg.value}`);
              }
              idx += 1;
              continue;
            }
            const assigned = envOperandAssignmentName(arg.value);
            if (assigned !== null) {
              reSupplied.add(assigned);
              idx += 1;
              continue;
            }
            break;
          }
          for (const name of envUnsets) {
            strippedNames.add(name);
          }
          if (ignoreEnv) {
            if (declaredNames.length === 0) {
              unresolvedReasons.push("env -i with no declared bindings");
            }
            for (const name of declaredNames) {
              if (!reSupplied.has(name)) {
                strippedNames.add(name);
              }
            }
          }
          if (idx < cmd.length) {
            continue;
          }
          break;
        }

        if (head.value === "eval") {
          const rest = cmd.slice(idx + 1);
          const joined = Arr.join(
            Arr.map(rest, (t) => t.value),
            " "
          );
          if (
            Arr.some(rest, (t) => t.dynamic) ||
            EVAL_STRIP_KEYWORD_RE.test(joined)
          ) {
            unresolvedReasons.push(`unresolved eval stripping: ${joined}`);
          }
          break;
        }

        break;
      }

      if (pendingIgnoreEnv) {
        if (declaredNames.length === 0) {
          unresolvedReasons.push("exec -c with no declared bindings");
        }
        for (const name of declaredNames) {
          strippedNames.add(name);
        }
      }
    }
  }

  return { strippedNames, unresolvedReasons };
};

const registerCaseAndName = (input: {
  readonly layer: EnvBindingLayer;
  readonly name: string;
  readonly wrapperId?: string | undefined;
  readonly lowerOwners: Map<string, string>;
  readonly violations: Array<EnvBindingFinding>;
}): boolean => {
  const { layer, name, wrapperId, lowerOwners, violations } = input;
  const wrapperField = wrapperId === undefined ? {} : { wrapperId };
  if (!isValidBindingName(name)) {
    violations.push({
      code: "invalid-binding-name",
      layer,
      binding: name,
      ...wrapperField,
      message: `Binding name ${canonicalJson(name)} is invalid in ${layer}`,
    });
    return false;
  }
  const lower = Str.toLowerCase(name);
  const existing = lowerOwners.get(lower);
  if (existing !== undefined && existing !== name) {
    violations.push({
      code: "case-collision",
      layer,
      binding: name,
      ...wrapperField,
      message: `Binding name ${name} collides case-insensitively with ${existing}`,
    });
    return false;
  }
  if (existing === undefined) {
    lowerOwners.set(lower, name);
  }
  return true;
};

const checkDefaultOff = (
  binding: WorkerRuntimeBinding,
  violations: Array<EnvBindingFinding>
): { readonly checked: boolean; readonly satisfied: boolean } => {
  const optional = binding.necessity === "optional";
  const requiresDefaultOff =
    optional ||
    binding.defaultOffRequired === true ||
    binding.unsetBehavior === "default-off";
  let ok = true;

  if (
    binding.unsetBehavior === "ambiguous" ||
    binding.unsetBehavior === "unset"
  ) {
    ok = false;
    violations.push({
      code: "ambiguous-unset-behavior",
      layer: "worker-runtime",
      binding: binding.name,
      expectedKind: binding.kind,
      message: `Binding ${binding.name} has ambiguous or unset behavior (${binding.unsetBehavior})`,
    });
  }

  if (binding.unsetBehavior === "default-on") {
    ok = false;
    violations.push({
      code: "default-off-violated",
      layer: "worker-runtime",
      binding: binding.name,
      expectedKind: binding.kind,
      message: `Binding ${binding.name} defaults ON when unset`,
    });
  }

  if (binding.defaultOffWhenUnset === false) {
    ok = false;
    violations.push({
      code: "default-off-violated",
      layer: "worker-runtime",
      binding: binding.name,
      expectedKind: binding.kind,
      message: `Binding ${binding.name} declares defaultOffWhenUnset=false`,
    });
  }

  if (
    binding.defaultExpression !== undefined &&
    isTruthyDefaultExpressionFor(binding.defaultExpression, binding.name)
  ) {
    ok = false;
    violations.push({
      code: "truthy-default-expression",
      layer: "worker-runtime",
      binding: binding.name,
      expectedKind: binding.kind,
      message: `Binding ${binding.name} has truthy or unverified default expression: ${binding.defaultExpression}`,
    });
  }

  if (requiresDefaultOff) {
    if (binding.defaultOffWhenUnset === undefined) {
      ok = false;
      violations.push({
        code: "default-off-missing",
        layer: "worker-runtime",
        binding: binding.name,
        expectedKind: binding.kind,
        message: `Binding ${binding.name} must explicitly declare defaultOffWhenUnset=true`,
      });
    }
    if (binding.unsetBehavior === undefined) {
      ok = false;
      violations.push({
        code: "default-off-missing",
        layer: "worker-runtime",
        binding: binding.name,
        expectedKind: binding.kind,
        message: `Binding ${binding.name} must explicitly declare unsetBehavior="default-off"`,
      });
    } else if (
      binding.unsetBehavior !== "default-off" &&
      binding.unsetBehavior !== "ambiguous" &&
      binding.unsetBehavior !== "unset" &&
      binding.unsetBehavior !== "default-on"
    ) {
      ok = false;
      violations.push({
        code: "default-off-violated",
        layer: "worker-runtime",
        binding: binding.name,
        expectedKind: binding.kind,
        message: `Binding ${binding.name} must use unsetBehavior="default-off" instead of ${binding.unsetBehavior}`,
      });
    }
    if (binding.defaultExpression === undefined) {
      ok = false;
      violations.push({
        code: "default-off-missing",
        layer: "worker-runtime",
        binding: binding.name,
        expectedKind: binding.kind,
        message: `Binding ${binding.name} must explicitly declare a proven default-off defaultExpression`,
      });
    }
  } else if (binding.unsetBehavior === undefined) {
    ok = false;
    violations.push({
      code: "default-off-missing",
      layer: "worker-runtime",
      binding: binding.name,
      expectedKind: binding.kind,
      message: `Required binding ${binding.name} must explicitly declare unsetBehavior ("fail-closed" or "default-off")`,
    });
  }

  return { checked: true, satisfied: ok };
};

const checkWrapperNameList = (input: {
  readonly wrapperId: string;
  readonly listName: "allowlist" | "denylist" | "unsetNames";
  readonly names: ReadonlyArray<string> | undefined;
  readonly lowerOwners: Map<string, string>;
  readonly allWrapperNames: Set<string>;
  readonly violations: Array<EnvBindingFinding>;
}): ReadonlySet<string> => {
  const seen = new Set<string>();
  if (input.names === undefined) return seen;
  for (const name of input.names) {
    const valid = registerCaseAndName({
      layer: "deploy-wrapper",
      name,
      wrapperId: input.wrapperId,
      lowerOwners: input.lowerOwners,
      violations: input.violations,
    });
    if (!valid) continue;
    if (seen.has(name)) {
      input.violations.push({
        code: "duplicate-binding",
        layer: "deploy-wrapper",
        binding: name,
        wrapperId: input.wrapperId,
        message: `Duplicate binding ${name} in wrapper ${input.wrapperId} ${input.listName}`,
      });
      continue;
    }
    seen.add(name);
    input.allWrapperNames.add(name);
  }
  return seen;
};

const verifySources = (
  input: EnvBindingInput,
  sources: ReadonlyArray<EnvBindingSource>,
  violations: Array<EnvBindingFinding>
): void => {
  const sortedSources = kit.sortBy(sources, (s) =>
    canonicalJson([
      s.path,
      s.content === null ? null : digestSourceContent(s.content),
    ])
  );
  const sourceMap = new Map<string, string | null>();
  for (const s of sortedSources) {
    if (!sourceMap.has(s.path)) {
      sourceMap.set(s.path, s.content);
    } else if (sourceMap.get(s.path) !== s.content) {
      violations.push({
        code: "unresolved-source",
        layer: "source",
        binding: s.path,
        message: `Conflicting source entries supplied for ${s.path}`,
      });
      sourceMap.set(s.path, null);
    }
  }

  const getRawValid = (filePath: string): string | null => {
    const content = sourceMap.get(filePath);
    if (content === undefined || content === null) return null;
    if (!content.isWellFormed() || Str.includes("\0")(content)) return null;
    if (content.length > MAX_ENV_BINDING_SOURCE_CHARS) return null;
    return content;
  };

  const strippedCache = new Map<string, string>();
  const getStripped = (filePath: string): string | null => {
    const content = getRawValid(filePath);
    if (content === null) return null;
    const cached = strippedCache.get(filePath);
    if (cached !== undefined) return cached;
    const stripped = stripSourceCommentsAndStrings(content, filePath);
    strippedCache.set(filePath, stripped);
    return stripped;
  };

  const checkSymbol = (
    layer: EnvBindingLayer,
    binding: string,
    filePath: string | undefined,
    symbol: string | undefined,
    wrapperId?: string
  ): void => {
    if (filePath === undefined) return;
    const wrapperField = wrapperId === undefined ? {} : { wrapperId };
    const stripped = getStripped(filePath);
    if (stripped === null) {
      violations.push({
        code: "unresolved-source",
        layer,
        binding,
        ...wrapperField,
        message: `Source file ${filePath} is missing, unreadable, invalid UTF-8, or oversized`,
      });
      return;
    }
    if (symbol !== undefined && !containsStandaloneSymbol(stripped, symbol)) {
      violations.push({
        code: "unwired-symbol",
        layer,
        binding,
        ...wrapperField,
        message: `Symbol ${symbol} was not found in active code of ${filePath}`,
      });
    }
  };

  for (const b of input.runtimeBindings) {
    checkSymbol("worker-runtime", b.name, b.sourcePath, b.symbol);
  }
  for (const b of input.stackBindings) {
    checkSymbol("stack-iac", b.name, b.sourcePath, b.symbol);
  }
  for (const g of input.secretGrants) {
    checkSymbol("secret-grant", g.name, g.sourcePath, g.symbol);
  }

  const declaredNames = sortStrings(
    Arr.dedupe([
      ...Arr.map(input.runtimeBindings, (b) => b.name),
      ...Arr.map(input.stackBindings, (b) => b.name),
    ])
  );
  for (const w of input.deployWrappers) {
    if (w.sourcePath === undefined) continue;
    const rawContent = getRawValid(w.sourcePath);
    if (rawContent === null) {
      violations.push({
        code: "unresolved-source",
        layer: "deploy-wrapper",
        binding: w.wrapperId,
        wrapperId: w.wrapperId,
        message: `Wrapper source file ${w.sourcePath} is missing, unreadable, invalid UTF-8, or oversized`,
      });
      continue;
    }
    if (isShellPath(w.sourcePath)) {
      const scan = scanShellEnvStrips(rawContent, declaredNames);
      for (const name of declaredNames) {
        if (scan.strippedNames.has(name)) {
          violations.push({
            code: "wrapper-silent-strip",
            layer: "deploy-wrapper",
            binding: name,
            wrapperId: w.wrapperId,
            message: `Wrapper script ${w.sourcePath} strips or unsets binding ${name}`,
          });
        }
      }
      for (const reason of sortStrings(Arr.dedupe(scan.unresolvedReasons))) {
        violations.push({
          code: "wrapper-silent-strip",
          layer: "deploy-wrapper",
          binding: w.wrapperId,
          wrapperId: w.wrapperId,
          message: `Wrapper script ${w.sourcePath} contains unresolved env stripping: ${reason}`,
        });
      }
    }
  }
};

const evaluateDecoded = (
  input: EnvBindingInput,
  sources?: ReadonlyArray<EnvBindingSource>
): EnvBindingVerdict => {
  const violations: Array<EnvBindingFinding> = [];
  const lowerOwners = new Map<string, string>();

  if (input.runtimeBindings.length === 0) {
    violations.push({
      code: "empty-runtime-bindings",
      layer: "worker-runtime",
      binding: "<layer>",
      message: "runtimeBindings must not be empty",
    });
  }
  if (input.stackBindings.length === 0) {
    violations.push({
      code: "empty-stack-bindings",
      layer: "stack-iac",
      binding: "<layer>",
      message: "stackBindings must not be empty",
    });
  }
  if (input.deployWrappers.length === 0) {
    violations.push({
      code: "empty-deploy-wrappers",
      layer: "deploy-wrapper",
      binding: "<layer>",
      message: "deployWrappers must not be empty",
    });
  }

  const sortedRuntime = kit.sortBy(input.runtimeBindings, (b) =>
    canonicalJson([b.name, canonicalJson(canonicalRuntimeBinding(b))])
  );
  const runtimeMap = new Map<string, WorkerRuntimeBinding>();
  const runtimeSatisfied = new Map<string, boolean>();
  for (const b of sortedRuntime) {
    const valid = registerCaseAndName({
      layer: "worker-runtime",
      name: b.name,
      lowerOwners,
      violations,
    });
    if (!valid) continue;
    const defaultOff = checkDefaultOff(b, violations);
    if (runtimeMap.has(b.name)) {
      violations.push({
        code: "duplicate-binding",
        layer: "worker-runtime",
        binding: b.name,
        message: `Duplicate binding ${b.name} in worker-runtime`,
      });
      runtimeSatisfied.set(
        b.name,
        (runtimeSatisfied.get(b.name) ?? false) && defaultOff.satisfied
      );
      continue;
    }
    runtimeMap.set(b.name, b);
    runtimeSatisfied.set(b.name, defaultOff.satisfied);
  }
  const defaultOffChecked = runtimeMap.size;
  let defaultOffSatisfied = 0;
  for (const ok of runtimeSatisfied.values()) {
    if (ok) defaultOffSatisfied += 1;
  }

  const sortedStack = kit.sortBy(input.stackBindings, (b) =>
    canonicalJson([b.name, canonicalJson(canonicalStackBinding(b))])
  );
  const stackMap = new Map<string, StackIacBinding>();
  for (const b of sortedStack) {
    const valid = registerCaseAndName({
      layer: "stack-iac",
      name: b.name,
      lowerOwners,
      violations,
    });
    if (!valid) continue;
    if (b.source === "unset") {
      violations.push({
        code: "missing-in-stack-iac",
        layer: "stack-iac",
        binding: b.name,
        expectedKind: b.kind,
        message: `Binding ${b.name} is declared with source="unset" in stack-iac`,
      });
    }
    if (stackMap.has(b.name)) {
      violations.push({
        code: "duplicate-binding",
        layer: "stack-iac",
        binding: b.name,
        message: `Duplicate binding ${b.name} in stack-iac`,
      });
      continue;
    }
    stackMap.set(b.name, b);
  }

  const sortedGrants = kit.sortBy(input.secretGrants, (g) =>
    canonicalJson([g.name, canonicalJson(canonicalSecretGrant(g))])
  );
  const secretGrantMap = new Map<string, SecretGrantEntry>();
  for (const g of sortedGrants) {
    const valid = registerCaseAndName({
      layer: "secret-grant",
      name: g.name,
      lowerOwners,
      violations,
    });
    if (!valid) continue;
    if (secretGrantMap.has(g.name)) {
      violations.push({
        code: "duplicate-binding",
        layer: "secret-grant",
        binding: g.name,
        message: `Duplicate secret grant ${g.name} in secret-grant`,
      });
      continue;
    }
    secretGrantMap.set(g.name, g);
  }

  const sortedWrappers = kit.sortBy(input.deployWrappers, (w) =>
    canonicalJson([w.wrapperId, canonicalJson(canonicalWrapper(w))])
  );
  const wrapperMap = new Map<
    string,
    {
      readonly record: DeployWrapperScript;
      readonly bindings: ReadonlyMap<string, DeployWrapperBinding>;
      readonly allowlist: ReadonlySet<string>;
      readonly denylist: ReadonlySet<string>;
      readonly unsetNames: ReadonlySet<string>;
    }
  >();
  const allWrapperNames = new Set<string>();
  for (const w of sortedWrappers) {
    if (wrapperMap.has(w.wrapperId)) {
      violations.push({
        code: "duplicate-wrapper",
        layer: "deploy-wrapper",
        binding: w.wrapperId,
        wrapperId: w.wrapperId,
        message: `Duplicate deploy wrapper ${w.wrapperId}`,
      });
      continue;
    }
    const sortedWrapperBindings = kit.sortBy(w.bindings, (wb) =>
      canonicalJson([wb.name, canonicalJson(canonicalWrapperBinding(wb))])
    );
    const bindings = new Map<string, DeployWrapperBinding>();
    for (const wb of sortedWrapperBindings) {
      const valid = registerCaseAndName({
        layer: "deploy-wrapper",
        name: wb.name,
        wrapperId: w.wrapperId,
        lowerOwners,
        violations,
      });
      if (!valid) continue;
      if (bindings.has(wb.name)) {
        violations.push({
          code: "duplicate-binding",
          layer: "deploy-wrapper",
          binding: wb.name,
          wrapperId: w.wrapperId,
          message: `Duplicate binding ${wb.name} in deploy wrapper ${w.wrapperId}`,
        });
        continue;
      }
      bindings.set(wb.name, wb);
      allWrapperNames.add(wb.name);
    }
    const allowlist = checkWrapperNameList({
      wrapperId: w.wrapperId,
      listName: "allowlist",
      names: w.allowlist === undefined ? undefined : sortStrings(w.allowlist),
      lowerOwners,
      allWrapperNames,
      violations,
    });
    const denylist = checkWrapperNameList({
      wrapperId: w.wrapperId,
      listName: "denylist",
      names: w.denylist === undefined ? undefined : sortStrings(w.denylist),
      lowerOwners,
      allWrapperNames,
      violations,
    });
    const unsetNames = checkWrapperNameList({
      wrapperId: w.wrapperId,
      listName: "unsetNames",
      names: w.unsetNames === undefined ? undefined : sortStrings(w.unsetNames),
      lowerOwners,
      allWrapperNames,
      violations,
    });
    wrapperMap.set(w.wrapperId, {
      record: w,
      bindings,
      allowlist,
      denylist,
      unsetNames,
    });
  }

  const allBindings = sortStrings(
    Arr.dedupe([
      ...runtimeMap.keys(),
      ...stackMap.keys(),
      ...secretGrantMap.keys(),
      ...allWrapperNames,
    ])
  );

  for (const name of allBindings) {
    const rt = runtimeMap.get(name);
    const st = stackMap.get(name);
    const sg = secretGrantMap.get(name);

    if (rt === undefined && st !== undefined) {
      violations.push({
        code: "missing-in-worker-runtime",
        layer: "worker-runtime",
        binding: name,
        expectedKind: st.kind,
        message: `Binding ${name} is declared in stack-iac but missing from worker-runtime`,
      });
    }
    if (st === undefined && rt !== undefined) {
      violations.push({
        code: "missing-in-stack-iac",
        layer: "stack-iac",
        binding: name,
        expectedKind: rt.kind,
        message: `Binding ${name} is declared in worker-runtime but missing from stack-iac`,
      });
    }
    if (rt === undefined && st === undefined) {
      if (sg !== undefined) {
        violations.push({
          code: "orphan-secret-grant",
          layer: "secret-grant",
          binding: name,
          expectedKind: "secret",
          message: `Secret grant ${name} has no corresponding runtime or stack-iac binding`,
        });
      }
      if (allWrapperNames.has(name)) {
        violations.push({
          code: "missing-in-worker-runtime",
          layer: "worker-runtime",
          binding: name,
          message: `Binding ${name} is referenced in a deploy wrapper but missing from worker-runtime`,
        });
        violations.push({
          code: "missing-in-stack-iac",
          layer: "stack-iac",
          binding: name,
          message: `Binding ${name} is referenced in a deploy wrapper but missing from stack-iac`,
        });
      }
      continue;
    }

    const expectedKind: EnvBindingKind = rt?.kind ?? st?.kind ?? "env";
    if (rt !== undefined && st !== undefined && rt.kind !== st.kind) {
      violations.push({
        code: "kind-mismatch",
        layer: "stack-iac",
        binding: name,
        expectedKind: rt.kind,
        observedKind: st.kind,
        message: `Binding ${name} kind mismatch: worker-runtime declares ${rt.kind} but stack-iac declares ${st.kind}`,
      });
    }

    const isSecret = rt?.kind === "secret" || st?.kind === "secret";
    if (isSecret) {
      if (sg === undefined) {
        violations.push({
          code: "missing-secret-grant",
          layer: "secret-grant",
          binding: name,
          expectedKind: "secret",
          message: `Secret binding ${name} is missing from secret-grant policy`,
        });
      } else if (sg.status === "denied") {
        violations.push({
          code: "secret-grant-denied",
          layer: "secret-grant",
          binding: name,
          expectedKind: "secret",
          message: `Secret binding ${name} is denied in secret-grant policy`,
        });
      }
    } else if (sg !== undefined) {
      violations.push({
        code: "non-secret-granted-as-secret",
        layer: "secret-grant",
        binding: name,
        expectedKind: "env",
        observedKind: "secret",
        message: `Non-secret env binding ${name} is granted as a secret in secret-grant policy`,
      });
    }

    for (const w of wrapperMap.values()) {
      const wb = w.bindings.get(name);
      if (wb?.kind !== undefined && wb.kind !== expectedKind) {
        violations.push({
          code: "kind-mismatch",
          layer: "deploy-wrapper",
          binding: name,
          wrapperId: w.record.wrapperId,
          expectedKind,
          observedKind: wb.kind,
          message: `Binding ${name} kind mismatch in wrapper ${w.record.wrapperId}: expected ${expectedKind} but got ${wb.kind}`,
        });
      }

      const strippedByUnset = w.unsetNames.has(name);
      const strippedByDenylist = w.denylist.has(name);
      const strippedByAction = wb?.action === "strip" || wb?.action === "unset";
      const omittedByAction = wb?.action === "omit";
      const allowedExplicitly =
        w.allowlist.has(name) && !strippedByDenylist && !strippedByUnset;
      const passedExplicitly =
        wb?.action === "forward" || wb?.action === "pass";

      if (strippedByUnset || strippedByDenylist || strippedByAction) {
        violations.push({
          code: "wrapper-silent-strip",
          layer: "deploy-wrapper",
          binding: name,
          wrapperId: w.record.wrapperId,
          expectedKind,
          message: `Deploy wrapper ${w.record.wrapperId} strips or unsets binding ${name}`,
        });
        continue;
      }

      if (w.record.mode === "allowlist" && !allowedExplicitly) {
        violations.push({
          code: "wrapper-silent-strip",
          layer: "deploy-wrapper",
          binding: name,
          wrapperId: w.record.wrapperId,
          expectedKind,
          message: `Deploy wrapper ${w.record.wrapperId} uses allowlist mode and omits binding ${name}`,
        });
        continue;
      }

      if (
        w.record.scrubsEnv === true &&
        !allowedExplicitly &&
        !passedExplicitly
      ) {
        violations.push({
          code: "wrapper-silent-strip",
          layer: "deploy-wrapper",
          binding: name,
          wrapperId: w.record.wrapperId,
          expectedKind,
          message: `Deploy wrapper ${w.record.wrapperId} scrubs env without forwarding binding ${name}`,
        });
        continue;
      }

      if (omittedByAction || (wb === undefined && !allowedExplicitly)) {
        violations.push({
          code: "missing-in-deploy-wrapper",
          layer: "deploy-wrapper",
          binding: name,
          wrapperId: w.record.wrapperId,
          expectedKind,
          message: `Binding ${name} is omitted in deploy wrapper ${w.record.wrapperId}`,
        });
      }
    }
  }

  if (sources !== undefined) {
    verifySources(input, sources, violations);
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeEnvBindingInputDigest(input),
    sourcesDigest:
      sources === undefined ? null : computeEnvBindingSourcesDigest(sources),
    checkedBindings: allBindings,
    checkedWrappers: Arr.fromIterable(wrapperMap.keys()),
    totals: {
      runtimeBindings: runtimeMap.size,
      stackBindings: stackMap.size,
      deployWrappers: wrapperMap.size,
      secretGrants: secretGrantMap.size,
      checkedBindings: allBindings.length,
      defaultOffChecked,
      defaultOffSatisfied,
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

export const evaluateEnvBindingSeam = (raw: unknown): EnvBindingVerdict => {
  const decoded = decodeEnvBindingInput(raw);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(decoded.failure, extractSeamId(raw));
  }
  return evaluateDecoded(decoded.success);
};

export const evaluateEnvBindingSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<EnvBindingSource>;
}): EnvBindingVerdict => {
  const decoded = decodeEnvBindingInput(input.input);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(decoded.failure, extractSeamId(input.input));
  }
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateEnvBindingSeamJson = (raw: string): EnvBindingVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return refuseEnvBindingSeam(parsed.failure.message);
  }
  return evaluateEnvBindingSeam(parsed.success);
};
