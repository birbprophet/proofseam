import { Buffer } from "node:buffer";
import { randomBytes } from "node:crypto";
import { lstatSync, readFileSync, realpathSync } from "node:fs";
import * as P from "node:path";
import { pathToFileURL } from "node:url";

import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { decodeStrictUtf8 } from "../strict-utf8.ts";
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
  Nat,
  Pos,
  sha256Digest,
} from "./text.ts";

const encodeJsonUnknown = S.encodeSync(S.fromJsonString(S.Unknown));
const jsonStringify = (value: unknown): string => encodeJsonUnknown(value);
const toCanonicalJson = (value: unknown): string => {
  const encoded = jsonStringify(value);
  const parsed = parseStrictJson(encoded);
  return Result.isSuccess(parsed) ? canonicalJson(parsed.success) : encoded;
};
const hasOwnKey = (
  obj: Readonly<Record<string, unknown>>,
  key: string
): boolean => Rec.has(obj, key);
const strIndexOf = (s: string, sub: string): number =>
  Option.getOrElse(Str.indexOf(sub)(s), () => -1);

export const CAPABILITY_ISOLATION_SCHEMA_VERSION =
  "capability-isolation-seam/1" as const;

export const CAPABILITY_ISOLATION_TRUST_NOTICE =
  "This check detects accidental capability use and is not a security sandbox for hostile code. Always run modules under the existing process limits (staged bwrap execution, sanitized environment, output cap, and hard timeout) together with Node permission flags." as const;

export const CAPABILITY_ISOLATION_LIMITATIONS: ReadonlyArray<string> = [
  "Not a security sandbox for hostile code: user code in the same V8 isolate may inspect stacks, probe property existence via `in` or `Object.getOwnPropertyNames(globalThis)` without invoking getters, or target Node/V8 internals.",
  "Node `--permission` requires `--allow-fs-read=<rootDir>` so the module loader can load the graph under test; blocking reads inside `<rootDir>` relies on preload module and builtin hooks rather than the OS permission flag.",
  "Static analysis cannot resolve computed member keys (for example `globalThis[expr]`), `Reflect.get(globalThis, expr)`, or `eval`/`new Function` (code generation from strings is disabled at runtime via `--disallow-code-generation-from-strings`); unknown dynamic `import(expr)` targets fail closed as `dynamic-import-unknown`.",
  "Runtime execution calls only declared `exports` with their supplied `args`; uncalled code paths are checked only by the static layer.",
  "Internal `process.env` reads from `node:internal/util/colors` (for example `console.log` color checks) and `node:internal/modules/esm/loader` (`WATCH_REPORT_DEPENDENCIES` during `import()`) are bypassed by the `environment` trap; other callers remain trapped.",
  "Preload wrappers for `process.getBuiltinModule` and `Module._load` run before user code, and host OS, Node binary, and `bwrap` remain in the trusted computing base.",
  "Package conditional `exports` are resolved using Node runtime conditions (`node`, `import` or `require`, `module`, `default`); non-Node-only branches such as `browser` are skipped and recorded in `uncheckedItems`.",
  'Node 26 native TypeScript stripping turns inline `import { type X } from "node:fs"` into `import { } from "node:fs"`, which still executes as a runtime module import unless written as `import type { X } from "node:fs"`; the runtime probe catches this even though static analysis follows TypeScript type-only semantics.',
  "Symlinks escaping `<rootDir>`, unreadable or invalid UTF-8 files, unparseable syntax, exceeded graph/size limits, and incomplete or malformed runtime probe records fail closed.",
];

export const ALL_CAPABILITIES = [
  "dom",
  "webgl",
  "network",
  "filesystem",
  "child-process",
  "environment",
  "clock",
  "random",
  "timers",
] as const;

export const MAX_CAPABILITY_ENTRIES = 64;
export const MAX_CAPABILITY_EXPORTS_PER_ENTRY = 64;
export const MAX_CAPABILITY_CONTROLS = 128;
export const MAX_CAPABILITY_GRAPH_NODES = 1024;
export const MAX_CAPABILITY_GRAPH_DEPTH = 64;
export const MAX_CAPABILITY_SOURCE_CHARS = 512_000;
export const MAX_CAPABILITY_PATH_LENGTH = 512;
export const MAX_CAPABILITY_EVENTS = 256;
export const DEFAULT_CAPABILITY_TIMEOUT_MS = 10_000;
export const DEFAULT_CAPABILITY_SETTLE_MS = 60;
export const MAX_CAPABILITY_TIMEOUT_MS = 60_000;
export const MAX_CAPABILITY_SETTLE_MS = 2_000;

const DYNAMIC_IMPORT_UNKNOWN_RULE = "static:dynamic-import-unknown" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const StrictPos = Pos.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const CapabilityRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_CAPABILITY_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type CapabilityRepoPath = typeof CapabilityRepoPath.Type;

const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
export const CapabilityExportName = NB.check(
  S.makeFilter(
    (s: string) =>
      (s === Str.trim(s) && IDENT_RE.test(s) && !FORBIDDEN_KEYS.has(s)) ||
      "export name must be a valid non-reserved identifier"
  )
);
export type CapabilityExportName = typeof CapabilityExportName.Type;

const CONTROL_ID_RE = /^[A-Za-z0-9][A-Za-z0-9_:.-]*$/u;
export const CapabilityControlId = NB.check(
  S.makeFilter(
    (s: string) =>
      (s === Str.trim(s) && s.length <= 128 && CONTROL_ID_RE.test(s)) ||
      "control id must be a bounded identifier"
  )
);
export type CapabilityControlId = typeof CapabilityControlId.Type;

export const CapabilityKind = Lit(ALL_CAPABILITIES);
export type CapabilityKind = typeof CapabilityKind.Type;

export const CapabilityRuleId = Lit([
  "block:dom",
  "block:webgl",
  "block:network",
  "block:filesystem",
  "block:child-process",
  "block:environment",
  "block:clock",
  "block:random",
  "block:timers",
  "static:dynamic-import-unknown",
]);
export type CapabilityRuleId = typeof CapabilityRuleId.Type;

export const ruleForCapability = (cap: CapabilityKind): CapabilityRuleId =>
  `block:${cap}` as CapabilityRuleId;

export const CapabilityControlLayer = Lit(["static", "runtime", "both"]);
export type CapabilityControlLayer = typeof CapabilityControlLayer.Type;

export const CapabilityFindingLayer = Lit([
  "declaration",
  "static",
  "runtime",
  "control",
]);
export type CapabilityFindingLayer = typeof CapabilityFindingLayer.Type;

export const CapabilityProbePhase = Lit(["load", "call", "later"]);
export type CapabilityProbePhase = typeof CapabilityProbePhase.Type;

export const CapabilityExportCall = St({
  name: CapabilityExportName,
  args: A(S.Unknown),
  awaitPromise: Opt(S.Boolean),
});
export type CapabilityExportCall = typeof CapabilityExportCall.Type;

export const CapabilityEntryModule = St({
  path: CapabilityRepoPath,
  exports: A(CapabilityExportCall),
});
export type CapabilityEntryModule = typeof CapabilityEntryModule.Type;

export const CapabilityPlantedControl = St({
  id: CapabilityControlId,
  rule: CapabilityRuleId,
  entryPath: CapabilityRepoPath,
  exports: A(CapabilityExportCall),
  expectedLayer: CapabilityControlLayer,
  description: Opt(NB),
});
export type CapabilityPlantedControl = typeof CapabilityPlantedControl.Type;

export const CapabilityIsolationDeclaration = St({
  schemaVersion: L(CAPABILITY_ISOLATION_SCHEMA_VERSION),
  seamId: NB,
  forbiddenCapabilities: A(CapabilityKind),
  entries: A(CapabilityEntryModule),
  controls: A(CapabilityPlantedControl),
  timeoutMs: Opt(StrictPos),
  settleMs: Opt(StrictNat),
  maxGraphNodes: Opt(StrictPos),
  maxGraphDepth: Opt(StrictPos),
});
export type CapabilityIsolationDeclaration =
  typeof CapabilityIsolationDeclaration.Type;

export interface CapabilityIsolationSource {
  readonly path: string;
  readonly content: string | null;
}

export const CapabilityIsolationViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "empty-entries",
  "empty-exports",
  "empty-forbidden-capabilities",
  "duplicate-entry",
  "duplicate-export",
  "duplicate-capability",
  "unreadable-source",
  "unparseable-source",
  "unresolved-module",
  "symlink-escape",
  "graph-limit-exceeded",
  "dynamic-import-unknown",
  "capability-static-use",
  "capability-runtime-use",
  "probe-runner-missing",
  "probe-failed",
  "probe-timeout",
  "probe-incomplete",
  "probe-malformed",
  "probe-export-error",
  "probe-uncaught-error",
  "missing-control",
  "duplicate-control",
  "noop-control",
  "unnoticed-control",
  "control-wrong-rule",
]);
export type CapabilityIsolationViolationCode =
  typeof CapabilityIsolationViolationCode.Type;

export const CapabilityIsolationFinding = St({
  code: CapabilityIsolationViolationCode,
  layer: CapabilityFindingLayer,
  entryPath: NB,
  rule: Opt(CapabilityRuleId),
  capability: Opt(CapabilityKind),
  controlId: Opt(NB),
  importPath: Opt(A(NB)),
  line: Opt(StrictNat),
  phase: Opt(CapabilityProbePhase),
  detail: Opt(NB),
  message: NB,
});
export type CapabilityIsolationFinding = typeof CapabilityIsolationFinding.Type;

export const CapabilityIsolationUncheckedItem = St({
  scope: NB,
  reason: NB,
});
export type CapabilityIsolationUncheckedItem =
  typeof CapabilityIsolationUncheckedItem.Type;

export const CapabilityIsolationTotals = St({
  entries: StrictNat,
  exportsDeclared: StrictNat,
  exportsCalled: StrictNat,
  modulesScanned: StrictNat,
  importsFollowed: StrictNat,
  packagesResolved: StrictNat,
  dynamicImportsChecked: StrictNat,
  conditionalBranchesSkipped: StrictNat,
  runtimeProbesRun: StrictNat,
  runtimeEventsRecorded: StrictNat,
  controlsDeclared: StrictNat,
  controlsVerified: StrictNat,
  rulesRequired: StrictNat,
  rulesCovered: StrictNat,
});
export type CapabilityIsolationTotals = typeof CapabilityIsolationTotals.Type;

export const CapabilityIsolationVerdict = St({
  schemaVersion: L(CAPABILITY_ISOLATION_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  trustNotice: NB,
  limitations: A(NB),
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedEntries: A(NB),
  checkedModules: A(NB),
  checkedControls: A(NB),
  checkedRules: A(CapabilityRuleId),
  uncheckedItems: A(CapabilityIsolationUncheckedItem),
  totals: CapabilityIsolationTotals,
  violations: A(CapabilityIsolationFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CapabilityIsolationVerdict = typeof CapabilityIsolationVerdict.Type;

export interface CapabilityProcInput {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly envMode?: "sanitized" | "inherit";
  readonly input?: string;
  readonly timeoutMs?: number;
  readonly stallTimeoutMs?: number;
  readonly maxTimeoutMs?: number;
  readonly identity?: "pinned" | "fresh";
}

export interface CapabilityProcResult {
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut?: boolean | undefined;
  readonly timeoutKind?: "none" | "stalled" | "hard_ceiling" | undefined;
}

export type CapabilityProcRunner = (
  input: CapabilityProcInput
) => Promise<CapabilityProcResult>;

export interface CapabilityProbeHit {
  readonly capability: CapabilityKind;
  readonly way: string;
  readonly detail: string;
  readonly phase: "load" | "call" | "later";
}

export interface CapabilityProbeEvaluation {
  readonly entryPath: string;
  readonly ok: boolean;
  readonly callsCompleted: number;
  readonly eventsRecorded: number;
  readonly hits: ReadonlyArray<CapabilityProbeHit>;
  readonly findings: ReadonlyArray<CapabilityIsolationFinding>;
}

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const hasForbiddenKey = (value: unknown, depth = 0): string | null => {
  if (depth > 64) return null;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKey(item, depth + 1);
      if (hit !== null) return hit;
    }
    return null;
  }
  if (!isPlainRecord(value)) return null;
  for (const key of Rec.keys(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKey(value[key], depth + 1);
    if (hit !== null) return hit;
  }
  return null;
};

const rawDecodeDeclaration = decodeStrict(CapabilityIsolationDeclaration);

export const decodeCapabilityIsolationDeclaration = (
  raw: unknown
): Result.Result<CapabilityIsolationDeclaration, string> => {
  const forbidden = hasForbiddenKey(raw);
  if (forbidden !== null) {
    return Result.fail(`Forbidden prototype-pollution key: ${forbidden}`);
  }
  const decoded = rawDecodeDeclaration(raw);
  if (Result.isFailure(decoded)) {
    return Result.fail(
      `Invalid capability-isolation declaration: ${decoded.failure.message}`
    );
  }
  const decl = decoded.success;
  if (decl.entries.length > MAX_CAPABILITY_ENTRIES) {
    return Result.fail(`entries exceeds max ${String(MAX_CAPABILITY_ENTRIES)}`);
  }
  if (decl.controls.length > MAX_CAPABILITY_CONTROLS) {
    return Result.fail(
      `controls exceeds max ${String(MAX_CAPABILITY_CONTROLS)}`
    );
  }
  for (const entry of decl.entries) {
    if (entry.exports.length > MAX_CAPABILITY_EXPORTS_PER_ENTRY) {
      return Result.fail(
        `exports for ${entry.path} exceeds max ${String(MAX_CAPABILITY_EXPORTS_PER_ENTRY)}`
      );
    }
  }
  for (const ctrl of decl.controls) {
    if (ctrl.exports.length > MAX_CAPABILITY_EXPORTS_PER_ENTRY) {
      return Result.fail(
        `exports for control ${ctrl.id} exceeds max ${String(MAX_CAPABILITY_EXPORTS_PER_ENTRY)}`
      );
    }
  }
  if (
    decl.timeoutMs !== undefined &&
    decl.timeoutMs > MAX_CAPABILITY_TIMEOUT_MS
  ) {
    return Result.fail(
      `timeoutMs exceeds max ${String(MAX_CAPABILITY_TIMEOUT_MS)}`
    );
  }
  if (decl.settleMs !== undefined && decl.settleMs > MAX_CAPABILITY_SETTLE_MS) {
    return Result.fail(
      `settleMs exceeds max ${String(MAX_CAPABILITY_SETTLE_MS)}`
    );
  }
  if (
    decl.maxGraphNodes !== undefined &&
    decl.maxGraphNodes > MAX_CAPABILITY_GRAPH_NODES
  ) {
    return Result.fail(
      `maxGraphNodes exceeds max ${String(MAX_CAPABILITY_GRAPH_NODES)}`
    );
  }
  if (
    decl.maxGraphDepth !== undefined &&
    decl.maxGraphDepth > MAX_CAPABILITY_GRAPH_DEPTH
  ) {
    return Result.fail(
      `maxGraphDepth exceeds max ${String(MAX_CAPABILITY_GRAPH_DEPTH)}`
    );
  }
  return Result.succeed(decl);
};

export const decodeCapabilityIsolationDeclarationJson = (
  raw: string
): Result.Result<CapabilityIsolationDeclaration, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return Result.fail(parsed.failure.message);
  }
  return decodeCapabilityIsolationDeclaration(parsed.success);
};

export const computeCapabilityDeclarationDigest = (
  decl: CapabilityIsolationDeclaration
): H =>
  digestOf("capability-isolation-input/1", [
    toCanonicalJson({
      schemaVersion: decl.schemaVersion,
      seamId: decl.seamId,
      forbiddenCapabilities: sortStrings(decl.forbiddenCapabilities),
      entries: Arr.map(decl.entries, (e) => ({
        path: e.path,
        exports: Arr.map(e.exports, (x) => ({
          name: x.name,
          args: x.args,
          awaitPromise: x.awaitPromise ?? true,
        })),
      })),
      controls: Arr.map(decl.controls, (c) => ({
        id: c.id,
        rule: c.rule,
        entryPath: c.entryPath,
        exports: Arr.map(c.exports, (x) => ({
          name: x.name,
          args: x.args,
          awaitPromise: x.awaitPromise ?? true,
        })),
        expectedLayer: c.expectedLayer,
        description: c.description ?? null,
      })),
      timeoutMs: decl.timeoutMs ?? DEFAULT_CAPABILITY_TIMEOUT_MS,
      settleMs: decl.settleMs ?? DEFAULT_CAPABILITY_SETTLE_MS,
      maxGraphNodes: decl.maxGraphNodes ?? MAX_CAPABILITY_GRAPH_NODES,
      maxGraphDepth: decl.maxGraphDepth ?? MAX_CAPABILITY_GRAPH_DEPTH,
    }),
  ]);

export const computeCapabilitySourcesDigest = (
  sources: ReadonlyArray<CapabilityIsolationSource>
): H => {
  const sorted = Arr.sort(
    sources,
    Order.mapInput(Order.String, (s: CapabilityIsolationSource) => s.path)
  );
  return digestOf("capability-isolation-sources/1", [
    toCanonicalJson(
      Arr.map(sorted, (s) => ({
        path: s.path,
        digest: s.content === null ? null : sha256Digest(s.content),
      }))
    ),
  ]);
};

const emptyTotals = (): CapabilityIsolationTotals => ({
  entries: 0,
  exportsDeclared: 0,
  exportsCalled: 0,
  modulesScanned: 0,
  importsFollowed: 0,
  packagesResolved: 0,
  dynamicImportsChecked: 0,
  conditionalBranchesSkipped: 0,
  runtimeProbesRun: 0,
  runtimeEventsRecorded: 0,
  controlsDeclared: 0,
  controlsVerified: 0,
  rulesRequired: 0,
  rulesCovered: 0,
});

const buildVerdict = (args: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedEntries: ReadonlyArray<string>;
  readonly checkedModules: ReadonlyArray<string>;
  readonly checkedControls: ReadonlyArray<string>;
  readonly checkedRules: ReadonlyArray<CapabilityRuleId>;
  readonly uncheckedItems: ReadonlyArray<CapabilityIsolationUncheckedItem>;
  readonly totals: CapabilityIsolationTotals;
  readonly violations: ReadonlyArray<CapabilityIsolationFinding>;
}): CapabilityIsolationVerdict => {
  const accepted = args.violations.length === 0;
  const body = {
    schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
    seamId: args.seamId,
    accepted,
    trustNotice: CAPABILITY_ISOLATION_TRUST_NOTICE,
    limitations: CAPABILITY_ISOLATION_LIMITATIONS,
    inputDigest: args.inputDigest,
    sourcesDigest: args.sourcesDigest,
    checkedEntries: sortStrings(Arr.dedupe(args.checkedEntries)),
    checkedModules: sortStrings(Arr.dedupe(args.checkedModules)),
    checkedControls: sortStrings(Arr.dedupe(args.checkedControls)),
    checkedRules: Arr.sort(Arr.dedupe(args.checkedRules), Order.String),
    uncheckedItems: args.uncheckedItems,
    totals: args.totals,
    violations: args.violations,
  };
  const verdictDigest = digestOf("capability-isolation-verdict/1", [
    toCanonicalJson(body),
  ]);
  return { ...body, verdictDigest };
};

const refuseWithSeamId = (
  message: string,
  seamId = "<input>"
): CapabilityIsolationVerdict =>
  buildVerdict({
    seamId: isNonBlankWellFormed(seamId) ? seamId : "<input>",
    inputDigest: null,
    sourcesDigest: null,
    checkedEntries: [],
    checkedModules: [],
    checkedControls: [],
    checkedRules: [],
    uncheckedItems: [],
    totals: emptyTotals(),
    violations: [
      {
        code: "invalid-input",
        layer: "declaration",
        entryPath: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Invalid capability-isolation input",
      },
    ],
  });

export const refuseCapabilityIsolationSeam = (
  message: string
): CapabilityIsolationVerdict => refuseWithSeamId(message, "<input>");

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const BUILTIN_CAPABILITIES: ReadonlyArray<readonly [string, CapabilityKind]> = [
  ["http", "network"],
  ["https", "network"],
  ["http2", "network"],
  ["net", "network"],
  ["tls", "network"],
  ["dgram", "network"],
  ["dns", "network"],
  ["dns/promises", "network"],
  ["fs", "filesystem"],
  ["fs/promises", "filesystem"],
  ["child_process", "child-process"],
  ["worker_threads", "child-process"],
  ["cluster", "child-process"],
  ["os", "environment"],
  ["perf_hooks", "clock"],
  ["crypto", "random"],
  ["timers", "timers"],
  ["timers/promises", "timers"],
];

const BUILTIN_CAPABILITY_MAP = new Map<string, CapabilityKind>(
  BUILTIN_CAPABILITIES
);

const normalizeBuiltin = (spec: string): string =>
  Str.startsWith("node:")(spec) ? Str.slice(5)(spec) : spec;

const builtinCapabilityOf = (spec: string): CapabilityKind | undefined =>
  BUILTIN_CAPABILITY_MAP.get(normalizeBuiltin(spec));

const DOM_GLOBALS = new Set<string>([
  "document",
  "window",
  "navigator",
  "location",
  "history",
  "localStorage",
  "sessionStorage",
  "indexedDB",
  "HTMLElement",
  "Element",
  "Node",
  "DOMParser",
  "MutationObserver",
  "ResizeObserver",
  "IntersectionObserver",
  "requestAnimationFrame",
  "cancelAnimationFrame",
  "getComputedStyle",
  "matchMedia",
  "customElements",
  "ShadowRoot",
  "CSSStyleSheet",
]);

const WEBGL_GLOBALS = new Set<string>([
  "WebGLRenderingContext",
  "WebGL2RenderingContext",
  "WebGLBuffer",
  "WebGLProgram",
  "WebGLShader",
  "WebGLTexture",
  "WebGLFramebuffer",
  "WebGLRenderbuffer",
  "WebGLUniformLocation",
  "WebGLVertexArrayObject",
  "OffscreenCanvas",
  "GPU",
  "GPUAdapter",
  "GPUDevice",
  "createImageBitmap",
]);

const NETWORK_GLOBALS = new Set<string>([
  "fetch",
  "XMLHttpRequest",
  "WebSocket",
  "EventSource",
  "Request",
  "Response",
  "Headers",
]);

const CHILD_PROCESS_GLOBALS = new Set<string>(["Worker", "SharedWorker"]);

const TIMERS_GLOBALS = new Set<string>([
  "setTimeout",
  "clearTimeout",
  "setInterval",
  "clearInterval",
  "setImmediate",
  "clearImmediate",
]);

const GLOBAL_CAPABILITY_MAP = new Map<string, CapabilityKind>();
for (const name of DOM_GLOBALS) GLOBAL_CAPABILITY_MAP.set(name, "dom");
for (const name of WEBGL_GLOBALS) GLOBAL_CAPABILITY_MAP.set(name, "webgl");
for (const name of NETWORK_GLOBALS) GLOBAL_CAPABILITY_MAP.set(name, "network");
for (const name of CHILD_PROCESS_GLOBALS) {
  GLOBAL_CAPABILITY_MAP.set(name, "child-process");
}
for (const name of TIMERS_GLOBALS) GLOBAL_CAPABILITY_MAP.set(name, "timers");

const PROCESS_ENV_PROPS = new Set<string>([
  "env",
  "argv",
  "cwd",
  "chdir",
  "platform",
  "arch",
  "versions",
  "version",
  "pid",
  "ppid",
  "uid",
  "gid",
  "geteuid",
  "getegid",
  "config",
  "release",
  "execArgv",
  "execPath",
  "title",
  "mainModule",
]);

const PROCESS_CLOCK_PROPS = new Set<string>(["hrtime", "uptime", "cpuUsage"]);

const PERFORMANCE_CLOCK_PROPS = new Set<string>([
  "now",
  "timeOrigin",
  "mark",
  "measure",
  "getEntries",
  "getEntriesByName",
  "getEntriesByType",
]);

const CRYPTO_RANDOM_PROPS = new Set<string>([
  "randomUUID",
  "getRandomValues",
  "randomBytes",
  "randomInt",
  "randomFill",
  "randomFillSync",
  "generateKey",
  "generateKeyPair",
  "generateKeyPairSync",
  "generatePrime",
  "generatePrimeSync",
]);

const WEBGL_CONTEXT_NAMES = new Set<string>([
  "webgl",
  "webgl2",
  "experimental-webgl",
  "webgpu",
]);

const GLOBAL_ROOT_ALIASES = new Set<string>(["globalThis", "self", "global"]);

type AstNode = Record<string, unknown>;

const isAstNode = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const astType = (v: unknown): string =>
  isAstNode(v) && typeof v["type"] === "string" ? v["type"] : "";

const astLine = (v: unknown): number => {
  if (!isAstNode(v)) return 1;
  const loc = v["loc"];
  if (!isAstNode(loc)) return 1;
  const start = loc["start"];
  if (!isAstNode(start)) return 1;
  const line = start["line"];
  return typeof line === "number" && Number.isInteger(line) && line >= 1
    ? line
    : 1;
};

const WRAPPER_TYPES = new Set<string>([
  "ParenthesizedExpression",
  "ChainExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  "TSTypeAssertion",
  "TSInstantiationExpression",
]);

const unwrapNode = (v: unknown): AstNode | null => {
  let cur = v;
  for (let i = 0; i < 32; i += 1) {
    if (!isAstNode(cur)) return null;
    if (!WRAPPER_TYPES.has(astType(cur))) return cur;
    cur = cur["expression"];
  }
  return null;
};

const staticStringValue = (v: unknown): string | null => {
  const node = unwrapNode(v);
  if (node === null) return null;
  const t = astType(node);
  if (t === "StringLiteral" && typeof node["value"] === "string") {
    return node["value"];
  }
  if (t === "TemplateLiteral") {
    const exprs = node["expressions"];
    const quasis = node["quasis"];
    if (Arr.isArray(exprs) && exprs.length === 0 && Arr.isArray(quasis)) {
      const first = quasis[0];
      if (isAstNode(first) && isAstNode(first["value"])) {
        const cooked = first["value"]["cooked"];
        return typeof cooked === "string" ? cooked : null;
      }
    }
  }
  return null;
};

const memberPropName = (node: AstNode): string | null => {
  const computed = node["computed"] === true;
  const prop = node["property"];
  if (!computed) {
    const unwrapped = unwrapNode(prop);
    if (
      unwrapped !== null &&
      astType(unwrapped) === "Identifier" &&
      typeof unwrapped["name"] === "string"
    ) {
      return unwrapped["name"];
    }
  }
  return staticStringValue(prop);
};

const memberChainOf = (v: unknown): ReadonlyArray<string> | null => {
  const node = unwrapNode(v);
  if (node === null) return null;
  const t = astType(node);
  if (t === "Identifier" && typeof node["name"] === "string") {
    return [node["name"]];
  }
  if (t === "MemberExpression" || t === "OptionalMemberExpression") {
    const objChain = memberChainOf(node["object"]);
    const prop = memberPropName(node);
    if (objChain === null || prop === null) return null;
    return [...objChain, prop];
  }
  return null;
};

const SKIP_TYPE_KEYS = new Set<string>([
  "typeAnnotation",
  "typeParameters",
  "typeArguments",
  "superTypeParameters",
  "superTypeArguments",
  "implements",
  "returnType",
  "loc",
  "start",
  "end",
  "extra",
  "leadingComments",
  "trailingComments",
  "innerComments",
  "comments",
  "tokens",
]);

const SKIP_NODE_TYPES = new Set<string>([
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSEnumMember",
  "TSDeclareFunction",
  "TSDeclareMethod",
  "TSModuleDeclaration",
  "TSImportType",
  "TSTypeReference",
  "TSTypeQuery",
  "TSTypeAnnotation",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypeLiteral",
  "TSFunctionType",
  "TSConstructorType",
  "TSUnionType",
  "TSIntersectionType",
  "TSConditionalType",
  "TSMappedType",
  "TSIndexedAccessType",
  "TSArrayType",
  "TSTupleType",
  "TSParenthesizedType",
]);

interface ScannedImportEdge {
  readonly specifier: string;
  readonly kind: "import" | "require" | "dynamic-import";
  readonly line: number;
}

interface ScannedCapabilityHit {
  readonly capability: CapabilityKind;
  readonly detail: string;
  readonly line: number;
}

interface ScannedDynamicUnknown {
  readonly detail: string;
  readonly line: number;
}

interface ModuleScanResult {
  readonly parseError: string | null;
  readonly imports: ReadonlyArray<ScannedImportEdge>;
  readonly capabilityHits: ReadonlyArray<ScannedCapabilityHit>;
  readonly unknownDynamicImports: ReadonlyArray<ScannedDynamicUnknown>;
  readonly dynamicImportsChecked: number;
}

const parserOptionsFor = (filePath: string): ParserOptions => {
  const lower = Str.toLowerCase(filePath);
  const plugins: Array<ParserPlugin> = ["decorators-legacy"];
  const isTs = /\.(?:ts|tsx|mts|cts)$/u.test(lower);
  const isJsx = /\.(?:tsx|jsx)$/u.test(lower);
  if (isTs) plugins.push("typescript");
  if (isJsx) plugins.push("jsx");
  return {
    sourceType: "unambiguous",
    errorRecovery: false,
    allowReturnOutsideFunction: true,
    allowAwaitOutsideFunction: true,
    allowUndeclaredExports: true,
    plugins,
  };
};

const chainStartsWith = (
  chain: ReadonlyArray<string>,
  prefix: ReadonlyArray<string>
): boolean =>
  prefix.length <= chain.length &&
  Arr.every(prefix, (part, idx) => chain[idx] === part);

const resolveAliasChain = (
  chain: ReadonlyArray<string>,
  aliases: ReadonlyMap<string, ReadonlyArray<string>>
): ReadonlyArray<string> => {
  let cur = chain;
  for (let i = 0; i < 8; i += 1) {
    const head = cur[0];
    if (head === undefined) break;
    if (GLOBAL_ROOT_ALIASES.has(head) && cur.length > 1) {
      cur = cur.slice(1);
      continue;
    }
    const mapped = aliases.get(head);
    if (mapped === undefined) break;
    if (mapped.length === 0) {
      cur = cur.slice(1);
      continue;
    }
    if (mapped[0] === head && mapped.length === 1) break;
    cur = [...mapped, ...cur.slice(1)];
  }
  return cur;
};

const classifyResolvedChain = (
  chain: ReadonlyArray<string>
): CapabilityKind | undefined => {
  const [head, second] = chain;
  if (head === undefined) return undefined;
  const globalHit = GLOBAL_CAPABILITY_MAP.get(head);
  if (globalHit !== undefined) return globalHit;
  if (head === "Date" && second === "now") return "clock";
  if (head === "Math" && second === "random") return "random";
  if (head === "performance" && second !== undefined) {
    if (PERFORMANCE_CLOCK_PROPS.has(second)) return "clock";
  }
  if (head === "process" && second !== undefined) {
    if (PROCESS_ENV_PROPS.has(second)) return "environment";
    if (PROCESS_CLOCK_PROPS.has(second)) return "clock";
    if (second === "dlopen") return "child-process";
  }
  if (head === "crypto" && second !== undefined) {
    if (CRYPTO_RANDOM_PROPS.has(second)) return "random";
  }
  if (head === "Temporal" && second === "Now") return "clock";
  if (head === "navigator" && second === "sendBeacon") return "network";
  return undefined;
};

const recordPatternDestructure = (
  pattern: unknown,
  resolvedSource: ReadonlyArray<string>,
  line: number,
  aliases: Map<string, ReadonlyArray<string>>,
  capabilityHits: Array<ScannedCapabilityHit>,
  loaderNames: Set<string>,
  shadowed: Set<string>
): void => {
  const p = unwrapNode(pattern);
  if (p === null) return;
  const t = astType(p);
  if (t === "Identifier" && typeof p["name"] === "string") {
    const name = p["name"];
    if (resolvedSource.length > 0) {
      const cap = classifyResolvedChain(resolvedSource);
      if (cap !== undefined) {
        capabilityHits.push({
          capability: cap,
          detail: Arr.join(resolvedSource, "."),
          line,
        });
      }
      if (
        chainStartsWith(resolvedSource, ["require"]) ||
        chainStartsWith(resolvedSource, ["module", "createRequire"]) ||
        chainStartsWith(resolvedSource, ["process", "getBuiltinModule"]) ||
        chainStartsWith(resolvedSource, ["Module", "_load"])
      ) {
        loaderNames.add(name);
      }
      aliases.set(name, resolvedSource);
    } else {
      shadowed.add(name);
    }
    return;
  }
  if (t === "ObjectPattern" && Arr.isArray(p["properties"])) {
    for (const prop of p["properties"]) {
      if (!isAstNode(prop)) continue;
      if (astType(prop) === "RestElement") {
        const cap = classifyResolvedChain(resolvedSource);
        if (cap !== undefined) {
          capabilityHits.push({
            capability: cap,
            detail: Arr.join(resolvedSource, "."),
            line,
          });
        }
        continue;
      }
      let key: string | null = null;
      if (prop["computed"] === true) {
        key = staticStringValue(prop["key"]);
      } else if (
        astType(prop["key"]) === "Identifier" &&
        isAstNode(prop["key"]) &&
        typeof prop["key"]["name"] === "string"
      ) {
        key = prop["key"]["name"];
      } else {
        key = staticStringValue(prop["key"]);
      }
      if (key === null) continue;
      const nextSource =
        resolvedSource.length === 0 ? [key] : [...resolvedSource, key];
      const cap = classifyResolvedChain(nextSource);
      if (cap !== undefined) {
        capabilityHits.push({
          capability: cap,
          detail: Arr.join(nextSource, "."),
          line,
        });
      }
      recordPatternDestructure(
        prop["value"],
        nextSource,
        line,
        aliases,
        capabilityHits,
        loaderNames,
        shadowed
      );
    }
  }
};

const collectLocalNames = (pattern: unknown, out: Set<string>): void => {
  const p = unwrapNode(pattern);
  if (p === null) return;
  const t = astType(p);
  if (t === "Identifier" && typeof p["name"] === "string") {
    out.add(p["name"]);
    return;
  }
  if (t === "AssignmentPattern") {
    collectLocalNames(p["left"], out);
    return;
  }
  if (t === "RestElement") {
    collectLocalNames(p["argument"], out);
    return;
  }
  if (t === "ArrayPattern" && Arr.isArray(p["elements"])) {
    for (const el of p["elements"]) collectLocalNames(el, out);
    return;
  }
  if (t === "ObjectPattern" && Arr.isArray(p["properties"])) {
    for (const prop of p["properties"]) {
      if (!isAstNode(prop)) continue;
      if (astType(prop) === "RestElement")
        collectLocalNames(prop["argument"], out);
      else collectLocalNames(prop["value"], out);
    }
  }
};

const scanModuleSource = (
  filePath: string,
  content: string
): ModuleScanResult => {
  const imports: Array<ScannedImportEdge> = [];
  const capabilityHits: Array<ScannedCapabilityHit> = [];
  const unknownDynamicImports: Array<ScannedDynamicUnknown> = [];
  let dynamicImportsChecked = 0;

  if (Str.endsWith(".json")(Str.toLowerCase(filePath))) {
    const parsed = parseStrictJson(content);
    if (Result.isFailure(parsed)) {
      return {
        parseError: `Invalid JSON: ${parsed.failure.message}`,
        imports,
        capabilityHits,
        unknownDynamicImports,
        dynamicImportsChecked,
      };
    }
    return {
      parseError: null,
      imports,
      capabilityHits,
      unknownDynamicImports,
      dynamicImportsChecked,
    };
  }

  let ast: AstNode;
  try {
    const parsedAst: unknown = parse(content, parserOptionsFor(filePath));
    if (!isAstNode(parsedAst)) {
      return {
        parseError: "Parser returned non-object AST",
        imports,
        capabilityHits,
        unknownDynamicImports,
        dynamicImportsChecked,
      };
    }
    ast = parsedAst;
  } catch (err) {
    return {
      parseError: err instanceof Error ? err.message : String(err),
      imports,
      capabilityHits,
      unknownDynamicImports,
      dynamicImportsChecked,
    };
  }

  const aliases = new Map<string, ReadonlyArray<string>>();
  const loaderNames = new Set<string>(["require"]);
  const createRequireFactories = new Set<string>();
  const builtinModulesByLocal = new Map<string, string>();
  const shadowed = new Set<string>();

  const recordBuiltinIfCapability = (spec: string, line: number): void => {
    const cap = builtinCapabilityOf(spec);
    if (cap !== undefined) {
      capabilityHits.push({ capability: cap, detail: spec, line });
    }
  };

  const inspectImportDeclaration = (node: AstNode): void => {
    if (node["importKind"] === "type") return;
    const spec = staticStringValue(node["source"]);
    if (spec === null) return;
    const specifiers = Arr.isArray(node["specifiers"])
      ? node["specifiers"]
      : [];
    const valueSpecifiers = Arr.filter(specifiers, (s) => {
      if (!isAstNode(s)) return false;
      if (astType(s) === "ImportSpecifier" && s["importKind"] === "type") {
        return false;
      }
      return true;
    });
    if (specifiers.length > 0 && valueSpecifiers.length === 0) return;

    const line = astLine(node);
    imports.push({ specifier: spec, kind: "import", line });
    const norm = normalizeBuiltin(spec);
    recordBuiltinIfCapability(spec, line);

    for (const s of valueSpecifiers) {
      if (!isAstNode(s)) continue;
      const st = astType(s);
      const localNode = s["local"];
      const localName =
        isAstNode(localNode) && typeof localNode["name"] === "string"
          ? localNode["name"]
          : null;
      if (localName === null) continue;
      if (
        st === "ImportDefaultSpecifier" ||
        st === "ImportNamespaceSpecifier"
      ) {
        builtinModulesByLocal.set(localName, norm);
        if (norm === "process") aliases.set(localName, ["process"]);
        if (norm === "module") aliases.set(localName, ["module"]);
        if (norm === "perf_hooks") aliases.set(localName, ["perf_hooks"]);
        if (norm === "crypto") aliases.set(localName, ["crypto"]);
      } else if (st === "ImportSpecifier") {
        const imported = s["imported"];
        const importedName =
          isAstNode(imported) && typeof imported["name"] === "string"
            ? imported["name"]
            : staticStringValue(imported);
        if (importedName === null) continue;
        if (norm === "module" && importedName === "createRequire") {
          createRequireFactories.add(localName);
        }
        if (norm === "module" && importedName === "Module") {
          aliases.set(localName, ["Module"]);
        }
        if (norm === "process" && PROCESS_ENV_PROPS.has(importedName)) {
          capabilityHits.push({
            capability: "environment",
            detail: `node:process.${importedName}`,
            line,
          });
        }
        if (norm === "process" && PROCESS_CLOCK_PROPS.has(importedName)) {
          capabilityHits.push({
            capability: "clock",
            detail: `node:process.${importedName}`,
            line,
          });
        }
        if (norm === "process" && importedName === "getBuiltinModule") {
          loaderNames.add(localName);
        }
        if (norm === "perf_hooks" && importedName === "performance") {
          aliases.set(localName, ["performance"]);
        }
      }
    }
  };

  const inspectExportFrom = (node: AstNode): void => {
    if (node["exportKind"] === "type") return;
    const spec = staticStringValue(node["source"]);
    if (spec === null) return;
    const t = astType(node);
    if (t === "ExportNamedDeclaration" && Arr.isArray(node["specifiers"])) {
      const specs = node["specifiers"];
      if (
        specs.length > 0 &&
        Arr.every(specs, (s) => isAstNode(s) && s["exportKind"] === "type")
      ) {
        return;
      }
    }
    const line = astLine(node);
    imports.push({ specifier: spec, kind: "import", line });
    recordBuiltinIfCapability(spec, line);
  };

  const isLoaderCallee = (callee: unknown): boolean => {
    const unwrapped = unwrapNode(callee);
    if (unwrapped === null) return false;
    const ct = astType(unwrapped);
    if (ct === "Identifier" && typeof unwrapped["name"] === "string") {
      return loaderNames.has(unwrapped["name"]);
    }
    const rawChain = memberChainOf(unwrapped);
    if (rawChain === null) return false;
    const resolved = resolveAliasChain(rawChain, aliases);
    return (
      chainStartsWith(resolved, ["module", "require"]) ||
      chainStartsWith(resolved, ["process", "getBuiltinModule"]) ||
      chainStartsWith(resolved, ["Module", "_load"]) ||
      (rawChain.length === 2 &&
        rawChain[0] === "globalThis" &&
        rawChain[1] === "require")
    );
  };

  const isCreateRequireCall = (node: AstNode): boolean => {
    const t = astType(node);
    if (t !== "CallExpression" && t !== "OptionalCallExpression") return false;
    const callee = unwrapNode(node["callee"]);
    if (callee === null) return false;
    if (
      astType(callee) === "Identifier" &&
      typeof callee["name"] === "string" &&
      createRequireFactories.has(callee["name"])
    ) {
      return true;
    }
    const rawChain = memberChainOf(callee);
    if (rawChain === null) return false;
    const resolved = resolveAliasChain(rawChain, aliases);
    return chainStartsWith(resolved, ["module", "createRequire"]);
  };

  const visit = (
    node: unknown,
    parentType: string,
    inTypeOnly: boolean
  ): void => {
    if (!isAstNode(node)) return;
    const t = astType(node);
    if (t === "" || SKIP_NODE_TYPES.has(t)) return;
    if (node["declare"] === true) return;
    if (inTypeOnly) return;

    if (t === "ImportDeclaration") {
      inspectImportDeclaration(node);
      return;
    }
    if (t === "ExportNamedDeclaration" || t === "ExportAllDeclaration") {
      if (node["source"] !== null && node["source"] !== undefined) {
        inspectExportFrom(node);
        return;
      }
    }
    if (t === "TSImportEqualsDeclaration") {
      if (node["importKind"] === "type") return;
      const ref = node["moduleReference"];
      if (isAstNode(ref) && astType(ref) === "TSExternalModuleReference") {
        const spec = staticStringValue(ref["expression"]);
        if (spec !== null) {
          const line = astLine(node);
          imports.push({ specifier: spec, kind: "require", line });
          recordBuiltinIfCapability(spec, line);
        }
      }
      return;
    }

    if (t === "VariableDeclarator") {
      const id = node["id"];
      const init = node["init"];
      const line = astLine(node);
      if (init !== null && init !== undefined) {
        const unwrappedInit = unwrapNode(init);
        if (unwrappedInit !== null && isCreateRequireCall(unwrappedInit)) {
          const idNode = unwrapNode(id);
          if (
            idNode !== null &&
            astType(idNode) === "Identifier" &&
            typeof idNode["name"] === "string"
          ) {
            loaderNames.add(idNode["name"]);
          }
        }
        const initChain = memberChainOf(init);
        if (initChain !== null) {
          const resolvedInit = resolveAliasChain(initChain, aliases);
          const idNode = unwrapNode(id);
          if (
            idNode !== null &&
            astType(idNode) === "Identifier" &&
            typeof idNode["name"] === "string"
          ) {
            const localName = idNode["name"];
            if (
              chainStartsWith(resolvedInit, ["require"]) ||
              chainStartsWith(resolvedInit, ["process", "getBuiltinModule"]) ||
              chainStartsWith(resolvedInit, ["Module", "_load"])
            ) {
              loaderNames.add(localName);
            }
            if (chainStartsWith(resolvedInit, ["module", "createRequire"])) {
              createRequireFactories.add(localName);
            }
            if (
              resolvedInit.length === 1 &&
              (GLOBAL_ROOT_ALIASES.has(resolvedInit[0] ?? "") ||
                resolvedInit[0] === "window")
            ) {
              aliases.set(localName, []);
            } else if (resolvedInit.length >= 1) {
              const cap = classifyResolvedChain(resolvedInit);
              if (cap !== undefined) {
                capabilityHits.push({
                  capability: cap,
                  detail: Arr.join(resolvedInit, "."),
                  line,
                });
              }
              if (
                resolvedInit[0] === "Date" ||
                resolvedInit[0] === "Math" ||
                resolvedInit[0] === "performance" ||
                resolvedInit[0] === "process" ||
                resolvedInit[0] === "crypto" ||
                resolvedInit[0] === "module" ||
                resolvedInit[0] === "Module" ||
                GLOBAL_ROOT_ALIASES.has(resolvedInit[0] ?? "")
              ) {
                aliases.set(localName, resolvedInit);
              }
            }
          } else if (astType(idNode) === "ObjectPattern") {
            recordPatternDestructure(
              idNode,
              resolvedInit,
              line,
              aliases,
              capabilityHits,
              loaderNames,
              shadowed
            );
          }
        } else {
          const idNode = unwrapNode(id);
          if (
            idNode !== null &&
            astType(idNode) === "Identifier" &&
            typeof idNode["name"] === "string"
          ) {
            shadowed.add(idNode["name"]);
          } else {
            collectLocalNames(idNode, shadowed);
          }
        }
        visit(init, t, false);
      } else {
        collectLocalNames(id, shadowed);
      }
      return;
    }

    if (
      t === "FunctionDeclaration" ||
      t === "FunctionExpression" ||
      t === "ArrowFunctionExpression"
    ) {
      if (isAstNode(node["id"]) && typeof node["id"]["name"] === "string") {
        shadowed.add(node["id"]["name"]);
      }
      if (Arr.isArray(node["params"])) {
        for (const param of node["params"]) {
          if (isAstNode(param) && astType(param) === "AssignmentPattern") {
            visit(param["right"], "AssignmentPattern", false);
            collectLocalNames(param["left"], shadowed);
          } else {
            collectLocalNames(param, shadowed);
          }
        }
      }
      visit(node["body"], t, false);
      return;
    }

    if (t === "ImportExpression") {
      const line = astLine(node);
      dynamicImportsChecked += 1;
      const spec = staticStringValue(node["source"]);
      if (spec === null) {
        unknownDynamicImports.push({
          detail: "import() target is not a static string literal",
          line,
        });
      } else {
        imports.push({ specifier: spec, kind: "dynamic-import", line });
        recordBuiltinIfCapability(spec, line);
      }
      visit(node["source"], t, false);
      if (isAstNode(node["options"])) visit(node["options"], t, false);
      return;
    }

    if (t === "CallExpression" || t === "OptionalCallExpression") {
      const callee = unwrapNode(node["callee"]);
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const line = astLine(node);

      if (callee !== null && astType(callee) === "Import") {
        dynamicImportsChecked += 1;
        const spec = staticStringValue(args[0]);
        if (spec === null) {
          unknownDynamicImports.push({
            detail: "import() target is not a static string literal",
            line,
          });
        } else {
          imports.push({ specifier: spec, kind: "dynamic-import", line });
          recordBuiltinIfCapability(spec, line);
        }
        for (const arg of args) visit(arg, t, false);
        return;
      }

      if (callee !== null && isLoaderCallee(callee)) {
        const spec = staticStringValue(args[0]);
        if (spec === null) {
          unknownDynamicImports.push({
            detail:
              "require/builtin loader target is not a static string literal",
            line,
          });
        } else {
          imports.push({ specifier: spec, kind: "require", line });
          recordBuiltinIfCapability(spec, line);
        }
        for (const arg of args) visit(arg, t, false);
        return;
      }

      if (callee !== null) {
        const ct = astType(callee);
        if (ct === "Identifier" && callee["name"] === "Date") {
          capabilityHits.push({
            capability: "clock",
            detail: "Date()",
            line,
          });
        }
        if (ct === "MemberExpression" || ct === "OptionalMemberExpression") {
          const prop = memberPropName(callee);
          if (prop === "getContext") {
            const ctxArg = staticStringValue(args[0]);
            if (ctxArg !== null && WEBGL_CONTEXT_NAMES.has(ctxArg)) {
              capabilityHits.push({
                capability: "webgl",
                detail: `getContext("${ctxArg}")`,
                line,
              });
            }
          }
        }
      }
    }

    if (t === "NewExpression") {
      const callee = unwrapNode(node["callee"]);
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      if (
        callee !== null &&
        astType(callee) === "Identifier" &&
        callee["name"] === "Date"
      ) {
        const allSpread = Arr.every(
          args,
          (a) => isAstNode(a) && astType(a) === "SpreadElement"
        );
        if (args.length === 0 || allSpread) {
          capabilityHits.push({
            capability: "clock",
            detail: "new Date()",
            line: astLine(node),
          });
        }
      }
    }

    if (t === "MemberExpression" || t === "OptionalMemberExpression") {
      const rawChain = memberChainOf(node);
      if (rawChain !== null) {
        const resolved = resolveAliasChain(rawChain, aliases);
        const cap = classifyResolvedChain(resolved);
        if (cap !== undefined) {
          capabilityHits.push({
            capability: cap,
            detail: Arr.join(resolved, "."),
            line: astLine(node),
          });
          return;
        }
        const first = rawChain[0];
        if (first !== undefined && builtinModulesByLocal.has(first)) {
          const modName = builtinModulesByLocal.get(first);
          const prop = rawChain[1];
          if (modName === "process" && prop !== undefined) {
            if (PROCESS_ENV_PROPS.has(prop)) {
              capabilityHits.push({
                capability: "environment",
                detail: `node:process.${prop}`,
                line: astLine(node),
              });
              return;
            }
            if (PROCESS_CLOCK_PROPS.has(prop)) {
              capabilityHits.push({
                capability: "clock",
                detail: `node:process.${prop}`,
                line: astLine(node),
              });
              return;
            }
          }
        }
      }
    }

    if (t === "Identifier" && typeof node["name"] === "string") {
      const name = node["name"];
      const skipParents = new Set<string>([
        "MemberExpression",
        "OptionalMemberExpression",
        "ObjectProperty",
        "ClassProperty",
        "ClassMethod",
        "ObjectMethod",
        "ImportSpecifier",
        "ImportDefaultSpecifier",
        "ImportNamespaceSpecifier",
        "ExportSpecifier",
        "LabeledStatement",
        "BreakStatement",
        "ContinueStatement",
        "VariableDeclarator",
      ]);
      if (!skipParents.has(parentType) && !shadowed.has(name)) {
        const cap = GLOBAL_CAPABILITY_MAP.get(name);
        if (cap !== undefined) {
          capabilityHits.push({
            capability: cap,
            detail: name,
            line: astLine(node),
          });
        }
      }
      return;
    }

    if (t === "ObjectProperty") {
      if (node["computed"] === true) visit(node["key"], t, false);
      visit(node["value"], t, false);
      return;
    }

    if (t === "BinaryExpression" && node["operator"] === "instanceof") {
      visit(node["left"], t, false);
      return;
    }

    if (t === "AssignmentExpression") {
      const left = unwrapNode(node["left"]);
      const op = node["operator"];
      if (op === "=") {
        if (left !== null && astType(left) === "MemberExpression") {
          const leftChain = memberChainOf(left);
          if (leftChain !== null) {
            const resolved = resolveAliasChain(leftChain, aliases);
            if (classifyResolvedChain(resolved) !== undefined) {
              visit(node["right"], t, false);
              return;
            }
          }
        }
      }
    }

    for (const key of Rec.keys(node)) {
      if (SKIP_TYPE_KEYS.has(key)) continue;
      if (key === "type") continue;
      const val = node[key];
      if (Arr.isArray(val)) {
        for (const item of val) {
          if (isAstNode(item)) visit(item, t, false);
        }
      } else if (isAstNode(val)) {
        if (t === "MemberExpression" || t === "OptionalMemberExpression") {
          if (key === "property" && node["computed"] !== true) continue;
        }
        visit(val, t, false);
      }
    }
  };

  visit(ast["program"] ?? ast, "", false);

  return {
    parseError: null,
    imports,
    capabilityHits,
    unknownDynamicImports,
    dynamicImportsChecked,
  };
};

interface PackageJsonExportsMatch {
  readonly target: string | null;
  readonly skippedConditions: ReadonlyArray<string>;
}

const matchExportTarget = (
  entry: unknown,
  edgeKind: "import" | "require" | "dynamic-import",
  skipped: Array<string>
): string | null => {
  if (typeof entry === "string") return entry;
  if (Arr.isArray(entry)) {
    for (const item of entry) {
      const hit = matchExportTarget(item, edgeKind, skipped);
      if (hit !== null) return hit;
    }
    return null;
  }
  if (!isPlainRecord(entry)) return null;
  const preferredOrder =
    edgeKind === "require"
      ? ["node", "require", "default", "module"]
      : ["node", "import", "module", "default"];
  let chosen: string | null = null;
  for (const cond of preferredOrder) {
    if (Rec.has(entry, cond)) {
      const hit = matchExportTarget(entry[cond], edgeKind, skipped);
      if (hit !== null) {
        chosen = hit;
        break;
      }
    }
  }
  for (const key of Rec.keys(entry)) {
    if (key === "types" || key === "browser") {
      skipped.push(key);
    }
  }
  return chosen;
};

const resolvePackageSubpath = (
  exportsField: unknown,
  subpath: string,
  edgeKind: "import" | "require" | "dynamic-import"
): PackageJsonExportsMatch => {
  const skipped: Array<string> = [];
  if (typeof exportsField === "string") {
    return subpath === "."
      ? { target: exportsField, skippedConditions: skipped }
      : { target: null, skippedConditions: skipped };
  }
  if (!isPlainRecord(exportsField)) {
    return { target: null, skippedConditions: skipped };
  }
  const keys = Rec.keys(exportsField);
  const isSubpathMap = Arr.some(keys, (k) => Str.startsWith(".")(k));
  if (!isSubpathMap) {
    if (subpath !== ".") return { target: null, skippedConditions: skipped };
    return {
      target: matchExportTarget(exportsField, edgeKind, skipped),
      skippedConditions: skipped,
    };
  }
  if (Rec.has(exportsField, subpath)) {
    return {
      target: matchExportTarget(exportsField[subpath], edgeKind, skipped),
      skippedConditions: skipped,
    };
  }
  for (const key of keys) {
    if (!Str.includes("*")(key)) continue;
    const starIdx = strIndexOf(key, "*");
    const prefix = Str.slice(0, starIdx)(key);
    const suffix = Str.slice(starIdx + 1)(key);
    if (
      Str.startsWith(prefix)(subpath) &&
      Str.endsWith(suffix)(subpath) &&
      subpath.length >= prefix.length + suffix.length
    ) {
      const matched = Str.slice(
        prefix.length,
        subpath.length - suffix.length
      )(subpath);
      const rawTarget = matchExportTarget(exportsField[key], edgeKind, skipped);
      if (rawTarget !== null) {
        return {
          target: Str.replace("*", matched)(rawTarget),
          skippedConditions: skipped,
        };
      }
    }
  }
  return { target: null, skippedConditions: skipped };
};

interface FsAdapter {
  readonly existsFile: (relPath: string) => boolean;
  readonly readFile: (relPath: string) => Result.Result<
    string,
    {
      readonly code: "unreadable-source" | "symlink-escape";
      readonly message: string;
    }
  >;
}

const normalizeRel = (p: string): string | null => {
  const norm = P.posix.normalize(Str.replaceAll("\\", "/")(p));
  if (
    norm === "" ||
    norm === "." ||
    Str.startsWith("../")(norm) ||
    P.posix.isAbsolute(norm)
  ) {
    return null;
  }
  return Str.startsWith("./")(norm) ? Str.slice(2)(norm) : norm;
};

const EXT_PROBES = [
  ".ts",
  ".mts",
  ".cts",
  ".tsx",
  ".js",
  ".mjs",
  ".cjs",
  ".jsx",
  ".json",
] as const;

const INDEX_PROBES = [
  "index.ts",
  "index.mts",
  "index.cts",
  "index.js",
  "index.mjs",
  "index.cjs",
] as const;

const resolveWithProbes = (
  baseRel: string,
  fsAdapter: FsAdapter
): string | null => {
  if (fsAdapter.existsFile(baseRel)) return baseRel;
  let tsMapped: string | null = null;
  if (Str.endsWith(".js")(baseRel)) {
    tsMapped = `${Str.slice(0, -3)(baseRel)}.ts`;
  } else if (Str.endsWith(".mjs")(baseRel)) {
    tsMapped = `${Str.slice(0, -4)(baseRel)}.mts`;
  } else if (Str.endsWith(".cjs")(baseRel)) {
    tsMapped = `${Str.slice(0, -4)(baseRel)}.cts`;
  }
  if (tsMapped !== null && fsAdapter.existsFile(tsMapped)) return tsMapped;
  for (const ext of EXT_PROBES) {
    const candidate = `${baseRel}${ext}`;
    if (fsAdapter.existsFile(candidate)) return candidate;
  }
  for (const idx of INDEX_PROBES) {
    const candidate = normalizeRel(`${baseRel}/${idx}`);
    if (candidate !== null && fsAdapter.existsFile(candidate)) return candidate;
  }
  return null;
};

const splitPackageSpecifier = (
  spec: string
): { readonly pkgName: string; readonly subpath: string } => {
  if (Str.startsWith("@")(spec)) {
    const parts = Str.split("/")(spec);
    if (parts.length >= 2) {
      const pkgName = `${parts[0]}/${parts[1]}`;
      const rest = Arr.join(parts.slice(2), "/");
      return { pkgName, subpath: rest === "" ? "." : `./${rest}` };
    }
  }
  const slashIdx = strIndexOf(spec, "/");
  if (slashIdx === -1) return { pkgName: spec, subpath: "." };
  return {
    pkgName: Str.slice(0, slashIdx)(spec),
    subpath: `./${Str.slice(slashIdx + 1)(spec)}`,
  };
};

interface ResolveEdgeOutcome {
  readonly path: string | null;
  readonly isPackage: boolean;
  readonly skippedConditions: ReadonlyArray<string>;
  readonly errorCode?:
    | "unresolved-module"
    | "unreadable-source"
    | "symlink-escape";
  readonly errorMessage?: string;
}

const resolveImportSpecifier = (
  fromRel: string,
  edge: ScannedImportEdge,
  fsAdapter: FsAdapter
): ResolveEdgeOutcome => {
  const spec = edge.specifier;
  if (Str.startsWith("./")(spec) || Str.startsWith("../")(spec)) {
    const fromDir = P.posix.dirname(fromRel);
    const joined = normalizeRel(P.posix.join(fromDir, spec));
    if (joined === null) {
      return {
        path: null,
        isPackage: false,
        skippedConditions: [],
        errorCode: "unresolved-module",
        errorMessage: `Relative import escapes root directory: ${spec}`,
      };
    }
    const direct = resolveWithProbes(joined, fsAdapter);
    if (direct !== null) {
      return { path: direct, isPackage: false, skippedConditions: [] };
    }
    const pkgJsonPath = normalizeRel(`${joined}/package.json`);
    if (pkgJsonPath !== null && fsAdapter.existsFile(pkgJsonPath)) {
      const rawPkg = fsAdapter.readFile(pkgJsonPath);
      if (Result.isFailure(rawPkg)) {
        return {
          path: null,
          isPackage: true,
          skippedConditions: [],
          errorCode: rawPkg.failure.code,
          errorMessage: rawPkg.failure.message,
        };
      }
      const parsedPkg = parseStrictJson(rawPkg.success);
      if (Result.isFailure(parsedPkg) || !isPlainRecord(parsedPkg.success)) {
        return {
          path: null,
          isPackage: true,
          skippedConditions: [],
          errorCode: "unreadable-source",
          errorMessage: `Invalid package.json at ${pkgJsonPath}`,
        };
      }
      const pkg = parsedPkg.success;
      if (hasOwnKey(pkg, "exports")) {
        const matched = resolvePackageSubpath(pkg["exports"], ".", edge.kind);
        if (matched.target !== null) {
          const targetRel = normalizeRel(P.posix.join(joined, matched.target));
          if (targetRel !== null) {
            const resolved = resolveWithProbes(targetRel, fsAdapter);
            if (resolved !== null) {
              return {
                path: resolved,
                isPackage: true,
                skippedConditions: matched.skippedConditions,
              };
            }
          }
        }
      }
      let mainField: string | null = null;
      if (edge.kind === "import" && typeof pkg["module"] === "string") {
        mainField = pkg["module"];
      } else if (typeof pkg["main"] === "string") {
        mainField = pkg["main"];
      }
      if (mainField !== null) {
        const mainRel = normalizeRel(P.posix.join(joined, mainField));
        if (mainRel !== null) {
          const resolved = resolveWithProbes(mainRel, fsAdapter);
          if (resolved !== null) {
            return { path: resolved, isPackage: true, skippedConditions: [] };
          }
        }
      }
    }
    return {
      path: null,
      isPackage: false,
      skippedConditions: [],
      errorCode: "unresolved-module",
      errorMessage: `Cannot resolve relative import "${spec}" from ${fromRel}`,
    };
  }

  if (P.posix.isAbsolute(spec) || Str.startsWith("file:")(spec)) {
    return {
      path: null,
      isPackage: false,
      skippedConditions: [],
      errorCode: "unresolved-module",
      errorMessage: `Absolute or file URL import is not allowed: ${spec}`,
    };
  }

  const { pkgName, subpath } = splitPackageSpecifier(spec);
  let curDir = P.posix.dirname(fromRel);
  for (let depth = 0; depth < 64; depth += 1) {
    const pkgDir = normalizeRel(
      curDir === "."
        ? `node_modules/${pkgName}`
        : `${curDir}/node_modules/${pkgName}`
    );
    if (pkgDir !== null) {
      const pkgJsonPath = `${pkgDir}/package.json`;
      if (fsAdapter.existsFile(pkgJsonPath)) {
        const rawPkg = fsAdapter.readFile(pkgJsonPath);
        if (Result.isFailure(rawPkg)) {
          return {
            path: null,
            isPackage: true,
            skippedConditions: [],
            errorCode: rawPkg.failure.code,
            errorMessage: rawPkg.failure.message,
          };
        }
        const parsedPkg = parseStrictJson(rawPkg.success);
        if (Result.isFailure(parsedPkg) || !isPlainRecord(parsedPkg.success)) {
          return {
            path: null,
            isPackage: true,
            skippedConditions: [],
            errorCode: "unreadable-source",
            errorMessage: `Invalid package.json at ${pkgJsonPath}`,
          };
        }
        const pkg = parsedPkg.success;
        if (hasOwnKey(pkg, "exports")) {
          const matched = resolvePackageSubpath(
            pkg["exports"],
            subpath,
            edge.kind
          );
          if (matched.target === null) {
            return {
              path: null,
              isPackage: true,
              skippedConditions: matched.skippedConditions,
              errorCode: "unresolved-module",
              errorMessage: `Package "${pkgName}" exports do not resolve subpath "${subpath}"`,
            };
          }
          const targetRel = normalizeRel(P.posix.join(pkgDir, matched.target));
          if (targetRel === null) {
            return {
              path: null,
              isPackage: true,
              skippedConditions: matched.skippedConditions,
              errorCode: "unresolved-module",
              errorMessage: `Package "${pkgName}" export target escapes root: ${matched.target}`,
            };
          }
          const resolved = resolveWithProbes(targetRel, fsAdapter);
          if (resolved === null) {
            return {
              path: null,
              isPackage: true,
              skippedConditions: matched.skippedConditions,
              errorCode: "unresolved-module",
              errorMessage: `Package "${pkgName}" export target missing: ${targetRel}`,
            };
          }
          return {
            path: resolved,
            isPackage: true,
            skippedConditions: matched.skippedConditions,
          };
        }
        if (subpath === ".") {
          const candidates = [
            ...(edge.kind === "import" && typeof pkg["module"] === "string"
              ? [pkg["module"]]
              : []),
            ...(typeof pkg["main"] === "string" ? [pkg["main"]] : []),
          ];
          for (const c of candidates) {
            const cRel = normalizeRel(P.posix.join(pkgDir, c));
            if (cRel !== null) {
              const resolved = resolveWithProbes(cRel, fsAdapter);
              if (resolved !== null) {
                return {
                  path: resolved,
                  isPackage: true,
                  skippedConditions: [],
                };
              }
            }
          }
          const fallback = resolveWithProbes(pkgDir, fsAdapter);
          if (fallback !== null) {
            return { path: fallback, isPackage: true, skippedConditions: [] };
          }
        } else {
          const subRel = normalizeRel(P.posix.join(pkgDir, subpath));
          if (subRel !== null) {
            const resolved = resolveWithProbes(subRel, fsAdapter);
            if (resolved !== null) {
              return { path: resolved, isPackage: true, skippedConditions: [] };
            }
          }
        }
        return {
          path: null,
          isPackage: true,
          skippedConditions: [],
          errorCode: "unresolved-module",
          errorMessage: `Cannot resolve "${spec}" inside package "${pkgName}"`,
        };
      }
    }
    if (curDir === "." || curDir === "") break;
    curDir = P.posix.dirname(curDir);
  }

  return {
    path: null,
    isPackage: true,
    skippedConditions: [],
    errorCode: "unresolved-module",
    errorMessage: `Cannot resolve package or module "${spec}" from ${fromRel}`,
  };
};

interface GraphAnalysisOutput {
  readonly modulesScanned: ReadonlyArray<string>;
  readonly importsFollowed: number;
  readonly packagesResolved: number;
  readonly dynamicImportsChecked: number;
  readonly conditionalBranchesSkipped: number;
  readonly uncheckedItems: ReadonlyArray<CapabilityIsolationUncheckedItem>;
  readonly findings: ReadonlyArray<CapabilityIsolationFinding>;
}

const analyzeModuleGraph = (args: {
  readonly entryPath: string;
  readonly forbiddenCapabilities: ReadonlySet<CapabilityKind>;
  readonly fsAdapter: FsAdapter;
  readonly maxGraphNodes: number;
  readonly maxGraphDepth: number;
  readonly layer: "static" | "control";
  readonly controlId?: string;
}): GraphAnalysisOutput => {
  const scanned = new Set<string>();
  const scanCache = new Map<string, ModuleScanResult>();
  const uncheckedItems: Array<CapabilityIsolationUncheckedItem> = [];
  const findings: Array<CapabilityIsolationFinding> = [];
  let importsFollowed = 0;
  let packagesResolved = 0;
  let dynamicImportsChecked = 0;
  let conditionalBranchesSkipped = 0;

  const baseControl =
    args.controlId === undefined ? {} : { controlId: args.controlId };

  const dfs = (currentRel: string, stack: ReadonlyArray<string>): void => {
    if (stack.length > args.maxGraphDepth) {
      findings.push({
        code: "graph-limit-exceeded",
        layer: args.layer,
        entryPath: args.entryPath,
        ...baseControl,
        importPath: [...stack],
        message: `Import graph exceeded max depth ${String(args.maxGraphDepth)} at ${currentRel}`,
      });
      return;
    }
    if (scanned.has(currentRel)) return;
    if (scanned.size >= args.maxGraphNodes) {
      findings.push({
        code: "graph-limit-exceeded",
        layer: args.layer,
        entryPath: args.entryPath,
        ...baseControl,
        importPath: [...stack],
        message: `Import graph exceeded max nodes ${String(args.maxGraphNodes)} at ${currentRel}`,
      });
      return;
    }
    scanned.add(currentRel);

    const readRes = args.fsAdapter.readFile(currentRel);
    if (Result.isFailure(readRes)) {
      findings.push({
        code: readRes.failure.code,
        layer: args.layer,
        entryPath: args.entryPath,
        ...baseControl,
        importPath: [...stack],
        message: readRes.failure.message,
      });
      return;
    }
    if (readRes.success.length > MAX_CAPABILITY_SOURCE_CHARS) {
      findings.push({
        code: "graph-limit-exceeded",
        layer: args.layer,
        entryPath: args.entryPath,
        ...baseControl,
        importPath: [...stack],
        message: `Source ${currentRel} exceeds max ${String(MAX_CAPABILITY_SOURCE_CHARS)} characters`,
      });
      return;
    }

    const scan =
      scanCache.get(currentRel) ??
      scanModuleSource(currentRel, readRes.success);
    scanCache.set(currentRel, scan);
    dynamicImportsChecked += scan.dynamicImportsChecked;

    if (scan.parseError !== null) {
      findings.push({
        code: "unparseable-source",
        layer: args.layer,
        entryPath: args.entryPath,
        ...baseControl,
        importPath: [...stack],
        detail: scan.parseError,
        message: `Failed to parse ${currentRel}: ${scan.parseError}`,
      });
      return;
    }

    for (const unk of scan.unknownDynamicImports) {
      findings.push({
        code: "dynamic-import-unknown",
        layer: args.layer,
        entryPath: args.entryPath,
        rule: DYNAMIC_IMPORT_UNKNOWN_RULE,
        ...baseControl,
        importPath: [...stack],
        line: unk.line,
        detail: unk.detail,
        message: `Unknown dynamic import in ${currentRel} (line ${String(unk.line)}): ${unk.detail}`,
      });
    }

    for (const hit of scan.capabilityHits) {
      if (!args.forbiddenCapabilities.has(hit.capability)) continue;
      findings.push({
        code: "capability-static-use",
        layer: args.layer,
        entryPath: args.entryPath,
        rule: ruleForCapability(hit.capability),
        capability: hit.capability,
        ...baseControl,
        importPath: [...stack],
        line: hit.line,
        detail: hit.detail,
        message: `Forbidden capability "${hit.capability}" used via ${hit.detail} at ${Arr.join(stack, " -> ")}:${String(hit.line)}`,
      });
    }

    for (const edge of scan.imports) {
      const builtinCap = builtinCapabilityOf(edge.specifier);
      if (builtinCap !== undefined || Str.startsWith("node:")(edge.specifier)) {
        continue;
      }
      const resolved = resolveImportSpecifier(currentRel, edge, args.fsAdapter);
      if (resolved.skippedConditions.length > 0) {
        const deduped = Arr.dedupe(resolved.skippedConditions);
        conditionalBranchesSkipped += deduped.length;
        uncheckedItems.push({
          scope: `${currentRel}:${edge.specifier}`,
          reason: `Skipped non-Node conditional export branches: ${Arr.join(deduped, ", ")}`,
        });
      }
      if (resolved.path === null) {
        findings.push({
          code: resolved.errorCode ?? "unresolved-module",
          layer: args.layer,
          entryPath: args.entryPath,
          ...baseControl,
          importPath: [...stack, edge.specifier],
          line: edge.line,
          message: resolved.errorMessage ?? `Cannot resolve ${edge.specifier}`,
        });
        continue;
      }
      importsFollowed += 1;
      if (resolved.isPackage) packagesResolved += 1;
      if (Arr.contains(stack, resolved.path)) continue;
      dfs(resolved.path, [...stack, resolved.path]);
    }
  };

  dfs(args.entryPath, [args.entryPath]);

  return {
    modulesScanned: Arr.fromIterable(scanned),
    importsFollowed,
    packagesResolved,
    dynamicImportsChecked,
    conditionalBranchesSkipped,
    uncheckedItems,
    findings,
  };
};

const createDiskFsAdapter = (
  rootDir: string
): Result.Result<
  { readonly rootReal: string; readonly adapter: FsAdapter },
  string
> => {
  let rootReal: string;
  try {
    const abs = P.resolve(rootDir);
    rootReal = realpathSync.native(abs);
    if (!lstatSync(rootReal).isDirectory()) {
      return Result.fail(`Root path is not a directory: ${rootDir}`);
    }
  } catch (err) {
    return Result.fail(
      `Root directory cannot be resolved: ${err instanceof Error ? err.message : String(err)}`
    );
  }

  const checkConfined = (
    relPath: string
  ): Result.Result<
    string,
    {
      readonly code: "unreadable-source" | "symlink-escape";
      readonly message: string;
    }
  > => {
    const norm = normalizeRel(relPath);
    if (norm === null) {
      return Result.fail({
        code: "symlink-escape",
        message: `Path escapes root directory: ${relPath}`,
      });
    }
    const candidate = P.resolve(rootReal, norm);
    const relCheck = P.relative(rootReal, candidate);
    if (
      relCheck === ".." ||
      Str.startsWith(`..${P.sep}`)(relCheck) ||
      P.isAbsolute(relCheck)
    ) {
      return Result.fail({
        code: "symlink-escape",
        message: `Path escapes root directory: ${relPath}`,
      });
    }
    let cur = rootReal;
    for (const seg of Str.split("/")(norm)) {
      cur = P.join(cur, seg);
      const st = lstatSync(cur, { throwIfNoEntry: false });
      if (st === undefined) {
        return Result.fail({
          code: "unreadable-source",
          message: `Missing file or directory: ${relPath}`,
        });
      }
      if (st.isSymbolicLink()) {
        return Result.fail({
          code: "symlink-escape",
          message: `Symlink is not allowed in checked graph: ${relPath}`,
        });
      }
    }
    const finalReal = realpathSync.native(candidate);
    const realRel = P.relative(rootReal, finalReal);
    if (
      realRel === ".." ||
      Str.startsWith(`..${P.sep}`)(realRel) ||
      P.isAbsolute(realRel)
    ) {
      return Result.fail({
        code: "symlink-escape",
        message: `Resolved path escapes root directory: ${relPath}`,
      });
    }
    if (!lstatSync(finalReal).isFile()) {
      return Result.fail({
        code: "unreadable-source",
        message: `Path is not a regular file: ${relPath}`,
      });
    }
    return Result.succeed(finalReal);
  };

  const adapter: FsAdapter = {
    existsFile: (relPath) => {
      const norm = normalizeRel(relPath);
      if (norm === null) return false;
      const candidate = P.resolve(rootReal, norm);
      const st = lstatSync(candidate, { throwIfNoEntry: false });
      return st !== undefined && (st.isFile() || st.isSymbolicLink());
    },
    readFile: (relPath) => {
      const confined = checkConfined(relPath);
      if (Result.isFailure(confined)) return confined;
      try {
        const bytes = readFileSync(confined.success);
        return Result.succeed(decodeStrictUtf8(bytes));
      } catch (err) {
        return Result.fail({
          code: "unreadable-source",
          message: `Cannot read ${relPath}: ${err instanceof Error ? err.message : String(err)}`,
        });
      }
    },
  };

  return Result.succeed({ rootReal, adapter });
};

const createMemoryFsAdapter = (
  sources: ReadonlyArray<CapabilityIsolationSource>
): FsAdapter => {
  const byPath = new Map<string, string | null>();
  for (const s of sources) {
    const norm = normalizeRel(s.path) ?? s.path;
    byPath.set(norm, s.content);
  }
  return {
    existsFile: (relPath) => {
      const norm = normalizeRel(relPath) ?? relPath;
      return byPath.has(norm);
    },
    readFile: (relPath) => {
      const norm = normalizeRel(relPath) ?? relPath;
      if (!byPath.has(norm)) {
        return Result.fail({
          code: "unreadable-source",
          message: `Missing source: ${relPath}`,
        });
      }
      const content = byPath.get(norm);
      if (content === null || content === undefined) {
        return Result.fail({
          code: "unreadable-source",
          message: `Unreadable source: ${relPath}`,
        });
      }
      return Result.succeed(content);
    },
  };
};

export const buildCapabilityProbeHarness = (): string => {
  const builtins = jsonStringify(BUILTIN_CAPABILITIES);
  const domGlobals = jsonStringify(Arr.fromIterable(DOM_GLOBALS));
  const webglGlobals = jsonStringify(Arr.fromIterable(WEBGL_GLOBALS));
  const networkGlobals = jsonStringify(Arr.fromIterable(NETWORK_GLOBALS));
  const childGlobals = jsonStringify(Arr.fromIterable(CHILD_PROCESS_GLOBALS));
  const timerGlobals = jsonStringify(Arr.fromIterable(TIMERS_GLOBALS));
  const processEnvProps = jsonStringify(Arr.fromIterable(PROCESS_ENV_PROPS));
  const processClockProps = jsonStringify(
    Arr.fromIterable(PROCESS_CLOCK_PROPS)
  );
  const perfClockProps = jsonStringify(
    Arr.fromIterable(PERFORMANCE_CLOCK_PROPS)
  );
  const cryptoRandomProps = jsonStringify(
    Arr.fromIterable(CRYPTO_RANDOM_PROPS)
  );

  return `
import fs from "node:fs";
import mod from "node:module";

const origWriteSync = fs.writeSync.bind(fs);
const origStdin = process.stdin;
const origExit = process.exit.bind(process);
const origOn = process.on.bind(process);
const origJsonStringify = JSON.stringify;
const origJsonParse = JSON.parse;
const origDefineProperty = Object.defineProperty;
const origGetOwnPropertyDescriptor = Object.getOwnPropertyDescriptor;
const origKeys = Object.keys;
const origReflectGet = Reflect.get;
const origReflectApply = Reflect.apply;
const origReflectConstruct = Reflect.construct;
const origSetTimeout = globalThis.setTimeout.bind(globalThis);
const origPromise = Promise;
const origError = Error;
const origRegisterHooks = mod.registerHooks.bind(mod);
const origModuleObj = mod.Module;
const origDate = globalThis.Date;
const origDateNow = origDate.now.bind(origDate);
const origGetBuiltin = typeof process.getBuiltinModule === "function" ? process.getBuiltinModule.bind(process) : null;
const origModuleLoad = typeof origModuleObj?._load === "function" ? origModuleObj._load.bind(origModuleObj) : null;
const origEnv = process.env;
const origProcess = process;
const origMath = globalThis.Math;
const origPerf = globalThis.performance;
const origCrypto = globalThis.crypto;
const origConsole = globalThis.console;

const BUILTINS = new Map(${builtins});
const DOM_GLOBALS = ${domGlobals};
const WEBGL_GLOBALS = ${webglGlobals};
const NETWORK_GLOBALS = ${networkGlobals};
const CHILD_GLOBALS = ${childGlobals};
const TIMER_GLOBALS = ${timerGlobals};
const PROCESS_ENV_PROPS = ${processEnvProps};
const PROCESS_CLOCK_PROPS = ${processClockProps};
const PERF_CLOCK_PROPS = ${perfClockProps};
const CRYPTO_RANDOM_PROPS = ${cryptoRandomProps};

const readConfig = async () => {
  const chunks = [];
  for await (const chunk of origStdin) {
    chunks.push(typeof chunk === "string" ? Buffer.from(chunk) : chunk);
  }
  return origJsonParse(new TextDecoder("utf-8", { fatal: true }).decode(Buffer.concat(chunks)));
};

const run = async () => {
  const cfg = await readConfig();
  const nonce = cfg.nonce;
  const sentinel = "__PROOFSEAM_CAP_PROBE__:" + nonce + ":";
  const forbidden = new Set(cfg.forbiddenCapabilities);
  const maxEvents = cfg.maxEvents;
  let seq = 0;
  let hitCount = 0;
  let overflow = false;
  let recording = false;
  let armed = false;
  let phase = "load";

  const emit = (payload) => {
    if (seq >= maxEvents) {
      overflow = true;
      return;
    }
    const line = sentinel + origJsonStringify({ ...payload, nonce, seq }) + "\\n";
    seq += 1;
    origWriteSync(1, line);
  };

  const makeBlockedError = (capability, way, detail) => {
    const err = new origError("Capability blocked: " + capability + " (" + way + ": " + detail + ")");
    err.name = "CapabilityBlockedError";
    err.capability = capability;
    return err;
  };

  const isColorsInternal = () => {
    const stack = new origError().stack || "";
    if (stack.includes("node:internal/util/colors")) return true;
    const lines = stack.split("\\n");
    const f2 = lines[2] || "";
    const f3 = lines[3] || "";
    return (
      f2.includes("node:internal/modules/esm/loader") ||
      f3.includes("node:internal/modules/esm/loader")
    );
  };

  const isNodeInternalProcessRead = () => {
    const stack = new origError().stack || "";
    const lines = stack.split("\\n").slice(3, 6);
    if (lines.length === 0) return false;
    const first = lines[0] || "";
    return first.includes("node:internal/") && !first.includes("file://");
  };

  const record = (capability, way, detail) => {
    if (!armed || !forbidden.has(capability) || recording) return;
    recording = true;
    try {
      hitCount += 1;
      emit({ kind: "hit", capability, way, detail: String(detail), phase });
    } finally {
      recording = false;
    }
  };

  const normBuiltin = (spec) => (typeof spec === "string" && spec.startsWith("node:") ? spec.slice(5) : spec);

  const checkBuiltin = (spec, way) => {
    if (!armed || typeof spec !== "string") return;
    const cap = BUILTINS.get(normBuiltin(spec));
    if (cap !== undefined && forbidden.has(cap)) {
      record(cap, way, spec);
      throw makeBlockedError(cap, way, spec);
    }
  };

  const installThrowingGetter = (target, prop, capability, label, guardColors) => {
    const desc = origGetOwnPropertyDescriptor(target, prop);
    if (desc && desc.configurable === false) return;
    const origVal = desc ? desc.value : undefined;
    origDefineProperty(target, prop, {
      configurable: false,
      enumerable: desc ? desc.enumerable : false,
      get() {
        if (!armed || (guardColors && isNodeInternalProcessRead())) return origVal;
        record(capability, "global-get", label);
        throw makeBlockedError(capability, "global-get", label);
      },
      set() {
        if (!armed) return;
        record(capability, "global-set", label);
        throw makeBlockedError(capability, "global-set", label);
      },
    });
  };

  const installStubbedMethodGetter = (target, prop, capability, label) => {
    const desc = origGetOwnPropertyDescriptor(target, prop);
    if (desc && desc.configurable === false) return;
    const origVal = desc ? desc.value : undefined;
    const stub = function () {
      record(capability, "call", label + "()");
      throw makeBlockedError(capability, "call", label + "()");
    };
    origDefineProperty(target, prop, {
      configurable: false,
      enumerable: desc ? desc.enumerable : false,
      get() {
        if (!armed) return origVal;
        record(capability, "global-get", label);
        return stub;
      },
      set() {
        if (!armed) return;
        record(capability, "global-set", label);
        throw makeBlockedError(capability, "global-set", label);
      },
    });
  };

  for (const key of origKeys(origEnv)) {
    delete origEnv[key];
  }

  if (forbidden.has("environment")) {
    const envProxy = new Proxy(
      {},
      {
        get(_, prop) {
          if (isColorsInternal()) return undefined;
          record("environment", "env-get", "process.env." + String(prop));
          throw makeBlockedError("environment", "env-get", "process.env." + String(prop));
        },
        has(_, prop) {
          if (isColorsInternal()) return false;
          record("environment", "env-has", "process.env." + String(prop));
          throw makeBlockedError("environment", "env-has", "process.env." + String(prop));
        },
        ownKeys() {
          if (isColorsInternal()) return [];
          record("environment", "env-keys", "Object.keys(process.env)");
          throw makeBlockedError("environment", "env-keys", "process.env");
        },
        getOwnPropertyDescriptor(_, prop) {
          if (isColorsInternal()) return undefined;
          record("environment", "env-desc", "process.env." + String(prop));
          throw makeBlockedError("environment", "env-desc", "process.env." + String(prop));
        },
      }
    );
    origDefineProperty(origProcess, "env", {
      configurable: false,
      enumerable: true,
      get() {
        if (isColorsInternal()) return origEnv;
        record("environment", "global-get", "process.env");
        return envProxy;
      },
    });
    for (const prop of PROCESS_ENV_PROPS) {
      if (prop === "env") continue;
      installThrowingGetter(origProcess, prop, "environment", "process." + prop, true);
    }
  }

  if (forbidden.has("dom")) {
    for (const name of DOM_GLOBALS) {
      installThrowingGetter(globalThis, name, "dom", name, false);
    }
  }
  if (forbidden.has("webgl")) {
    for (const name of WEBGL_GLOBALS) {
      installThrowingGetter(globalThis, name, "webgl", name, false);
    }
  }
  if (forbidden.has("network")) {
    for (const name of NETWORK_GLOBALS) {
      installThrowingGetter(globalThis, name, "network", name, false);
    }
  }
  if (forbidden.has("child-process")) {
    for (const name of CHILD_GLOBALS) {
      installThrowingGetter(globalThis, name, "child-process", name, false);
    }
  }
  if (forbidden.has("timers")) {
    for (const name of TIMER_GLOBALS) {
      installThrowingGetter(globalThis, name, "timers", name, false);
    }
  }
  if (forbidden.has("random")) {
    installStubbedMethodGetter(origMath, "random", "random", "Math.random");
    if (origCrypto && typeof origCrypto === "object") {
      const cryptoProxy = new Proxy(origCrypto, {
        get(target, prop) {
          const name = String(prop);
          if (CRYPTO_RANDOM_PROPS.includes(name) || name === "subtle") {
            record("random", "global-get", "crypto." + name);
            return function () {
              record("random", "call", "crypto." + name + "()");
              throw makeBlockedError("random", "call", "crypto." + name + "()");
            };
          }
          return origReflectGet(target, prop, target);
        },
      });
      origDefineProperty(globalThis, "crypto", {
        configurable: false,
        enumerable: true,
        get() {
          return cryptoProxy;
        },
      });
    }
  }
  if (forbidden.has("clock")) {
    const dateNowStub = function () {
      record("clock", "call", "Date.now()");
      throw makeBlockedError("clock", "call", "Date.now()");
    };
    const wrappedDate = new Proxy(origDate, {
      construct(target, argList, newTarget) {
        if (argList.length === 0) {
          record("clock", "date-now-ctor", "new Date()");
          throw makeBlockedError("clock", "date-now-ctor", "new Date()");
        }
        return origReflectConstruct(target, argList, newTarget);
      },
      apply() {
        record("clock", "date-call", "Date()");
        throw makeBlockedError("clock", "date-call", "Date()");
      },
      get(target, prop, receiver) {
        if (prop === "now") {
          record("clock", "global-get", "Date.now");
          return dateNowStub;
        }
        return origReflectGet(target, prop, receiver);
      },
    });
    origDefineProperty(globalThis, "Date", {
      configurable: false,
      writable: false,
      enumerable: false,
      value: wrappedDate,
    });
    if (origPerf && typeof origPerf === "object") {
      for (const prop of PERF_CLOCK_PROPS) {
        if (prop === "timeOrigin") {
          installThrowingGetter(origPerf, prop, "clock", "performance.timeOrigin", false);
        } else {
          installStubbedMethodGetter(origPerf, prop, "clock", "performance." + prop);
        }
      }
    }
    for (const prop of PROCESS_CLOCK_PROPS) {
      installThrowingGetter(origProcess, prop, "clock", "process." + prop, true);
    }
    if (globalThis.Temporal && typeof globalThis.Temporal === "object") {
      installThrowingGetter(globalThis.Temporal, "Now", "clock", "Temporal.Now", false);
    }
  }

  if (origGetBuiltin !== null) {
    origDefineProperty(origProcess, "getBuiltinModule", {
      configurable: false,
      writable: false,
      value(id) {
        checkBuiltin(id, "builtin-loader");
        return origGetBuiltin(id);
      },
    });
  }

  if (origModuleLoad !== null && origModuleObj) {
    origDefineProperty(origModuleObj, "_load", {
      configurable: false,
      writable: false,
      value(request, parent, isMain) {
        checkBuiltin(request, "module-load");
        return origModuleLoad(request, parent, isMain);
      },
    });
  }

  origRegisterHooks({
    resolve(specifier, context, nextResolve) {
      checkBuiltin(specifier, "module-import");
      return nextResolve(specifier, context);
    },
  });

  if (typeof mod.syncBuiltinESMExports === "function") {
    mod.syncBuiltinESMExports();
  }

  if (origConsole && typeof origConsole.log === "function") {
    void origDateNow;
  }

  origOn("uncaughtException", (err) => {
    emit({ kind: "uncaught", message: err instanceof origError ? err.message : String(err) });
  });
  origOn("unhandledRejection", (reason) => {
    emit({ kind: "uncaught", message: reason instanceof origError ? reason.message : String(reason) });
  });

  armed = true;
  emit({ kind: "start", entryPath: cfg.entryPath });

  let modNs = null;
  try {
    modNs = await import(cfg.entryUrl);
    emit({ kind: "loaded", exportNames: origKeys(modNs) });
  } catch (err) {
    emit({ kind: "load-error", message: err instanceof origError ? err.message : String(err) });
  }

  let callsCompleted = 0;
  if (modNs !== null) {
    phase = "call";
    for (const call of cfg.exports) {
      const fn = modNs[call.name];
      if (typeof fn !== "function") {
        emit({ kind: "call-error", name: call.name, message: "Export is not a function: " + call.name });
        continue;
      }
      try {
        const ret = origReflectApply(fn, undefined, call.args);
        if (call.awaitPromise !== false && ret && typeof ret.then === "function") {
          await ret;
        }
        callsCompleted += 1;
        emit({ kind: "call-ok", name: call.name });
      } catch (err) {
        emit({ kind: "call-error", name: call.name, message: err instanceof origError ? err.message : String(err) });
      }
    }
  }

  phase = "later";
  for (let i = 0; i < 6; i += 1) {
    await origPromise.resolve();
  }
  await new origPromise((resolve) => {
    origSetTimeout(resolve, cfg.settleMs);
  });
  for (let i = 0; i < 4; i += 1) {
    await origPromise.resolve();
  }

  emit({ kind: "settled" });
  emit({ kind: "end", callsCompleted, hitCount, overflow });
  origExit(0);
};

run().catch((err) => {
  try {
    origWriteSync(2, String(err && err.stack ? err.stack : err) + "\\n");
  } finally {
    origExit(1);
  }
});
`;
};

const HARNESS_RUN_STUB = "void 0;";

export const buildCapabilityProbePlan = (args: {
  readonly nodePath: string;
  readonly rootDir: string;
  readonly entryPath: string;
  readonly forbiddenCapabilities: ReadonlyArray<CapabilityKind>;
  readonly exports: ReadonlyArray<CapabilityExportCall>;
  readonly nonce?: string;
  readonly timeoutMs?: number;
  readonly settleMs?: number;
  readonly maxEvents?: number;
}): {
  readonly procInput: CapabilityProcInput;
  readonly nonce: string;
  readonly sentinel: string;
  readonly expectedExports: ReadonlyArray<string>;
} => {
  const nonce = args.nonce ?? randomBytes(32).toString("hex");
  const sentinel = `__PROOFSEAM_CAP_PROBE__:${nonce}:`;
  const rootReal = realpathSync.native(P.resolve(args.rootDir));
  const entryAbs = P.resolve(rootReal, args.entryPath);
  const entryUrl = pathToFileURL(entryAbs).href;
  const timeoutMs = args.timeoutMs ?? DEFAULT_CAPABILITY_TIMEOUT_MS;
  const settleMs = args.settleMs ?? DEFAULT_CAPABILITY_SETTLE_MS;
  const maxEvents = args.maxEvents ?? MAX_CAPABILITY_EVENTS;
  const harnessB64 = Buffer.from(buildCapabilityProbeHarness()).toString(
    "base64"
  );
  const payload = jsonStringify({
    nonce,
    entryPath: args.entryPath,
    entryUrl,
    forbiddenCapabilities: Arr.dedupe(args.forbiddenCapabilities),
    exports: args.exports,
    settleMs,
    maxEvents,
  });
  return {
    nonce,
    sentinel,
    expectedExports: Arr.map(args.exports, (e) => e.name),
    procInput: {
      cmd: args.nodePath,
      args: [
        "--permission",
        `--allow-fs-read=${rootReal}`,
        "--disallow-code-generation-from-strings",
        `--import=data:text/javascript;base64,${harnessB64}`,
        "-e",
        HARNESS_RUN_STUB,
      ],
      cwd: rootReal,
      envMode: "sanitized",
      env: {},
      input: payload,
      timeoutMs,
      maxTimeoutMs: timeoutMs,
      identity: "pinned",
    },
  };
};

const ProbeEventBase = St({
  nonce: NB,
  seq: StrictNat,
  kind: Lit([
    "start",
    "hit",
    "loaded",
    "load-error",
    "call-ok",
    "call-error",
    "uncaught",
    "settled",
    "end",
  ]),
  entryPath: Opt(NB),
  capability: Opt(CapabilityKind),
  way: Opt(NB),
  detail: Opt(NB),
  phase: Opt(CapabilityProbePhase),
  exportNames: Opt(A(S.String)),
  name: Opt(NB),
  message: Opt(S.String),
  callsCompleted: Opt(StrictNat),
  hitCount: Opt(StrictNat),
  overflow: Opt(S.Boolean),
});

const decodeProbeEvent = decodeStrict(ProbeEventBase);

export const evaluateCapabilityProbeRecord = (args: {
  readonly entryPath: string;
  readonly nonce: string;
  readonly sentinel: string;
  readonly forbiddenCapabilities: ReadonlyArray<CapabilityKind>;
  readonly expectedExports: ReadonlyArray<string>;
  readonly procResult: CapabilityProcResult;
  readonly layer?: "runtime" | "control";
  readonly controlId?: string;
}): CapabilityProbeEvaluation => {
  const layer = args.layer ?? "runtime";
  const baseControl =
    args.controlId === undefined ? {} : { controlId: args.controlId };
  const findings: Array<CapabilityIsolationFinding> = [];
  const hits: Array<CapabilityProbeHit> = [];
  const forbidden = new Set(args.forbiddenCapabilities);

  if (args.procResult.timedOut === true) {
    findings.push({
      code: "probe-timeout",
      layer,
      entryPath: args.entryPath,
      ...baseControl,
      message: `Runtime probe timed out (${args.procResult.timeoutKind ?? "hard_ceiling"}) for ${args.entryPath}`,
    });
    return {
      entryPath: args.entryPath,
      ok: false,
      callsCompleted: 0,
      eventsRecorded: 0,
      hits,
      findings,
    };
  }

  const lines = Str.split("\n")(args.procResult.stdout);
  const events: Array<typeof ProbeEventBase.Type> = [];
  let expectedSeq = 0;

  for (const rawLine of lines) {
    const idx = strIndexOf(rawLine, args.sentinel);
    if (idx === -1) continue;
    const jsonPart = Str.slice(idx + args.sentinel.length)(rawLine);
    const parsed = parseStrictJson(jsonPart);
    if (Result.isFailure(parsed)) {
      findings.push({
        code: "probe-malformed",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        detail: parsed.failure.message,
        message: `Malformed probe event JSON for ${args.entryPath}: ${parsed.failure.message}`,
      });
      continue;
    }
    const decoded = decodeProbeEvent(parsed.success);
    if (Result.isFailure(decoded)) {
      findings.push({
        code: "probe-malformed",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        detail: decoded.failure.message,
        message: `Invalid probe event schema for ${args.entryPath}: ${decoded.failure.message}`,
      });
      continue;
    }
    const ev = decoded.success;
    if (ev.nonce !== args.nonce) {
      findings.push({
        code: "probe-malformed",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        message: `Probe event nonce mismatch for ${args.entryPath}`,
      });
      continue;
    }
    if (ev.seq !== expectedSeq) {
      findings.push({
        code: "probe-malformed",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        message: `Probe event sequence gap for ${args.entryPath}: expected ${String(expectedSeq)} got ${String(ev.seq)}`,
      });
      expectedSeq = ev.seq + 1;
    } else {
      expectedSeq += 1;
    }
    events.push(ev);
  }

  let sawStart = false;
  let sawLoadError = false;
  let sawSettled = false;
  let sawEnd = false;
  let endCalls = 0;
  let endHits = 0;
  let overflow = false;
  const calledNames: Array<string> = [];

  for (const ev of events) {
    if (ev.kind === "start") {
      sawStart = true;
    } else if (ev.kind === "hit") {
      if (
        ev.capability !== undefined &&
        ev.way !== undefined &&
        ev.detail !== undefined &&
        ev.phase !== undefined &&
        forbidden.has(ev.capability)
      ) {
        hits.push({
          capability: ev.capability,
          way: ev.way,
          detail: ev.detail,
          phase: ev.phase,
        });
        findings.push({
          code: "capability-runtime-use",
          layer,
          entryPath: args.entryPath,
          rule: ruleForCapability(ev.capability),
          capability: ev.capability,
          ...baseControl,
          phase: ev.phase,
          detail: `${ev.way}: ${ev.detail}`,
          message: `Runtime capability "${ev.capability}" accessed (${ev.phase}, ${ev.way}: ${ev.detail}) in ${args.entryPath}`,
        });
      } else {
        findings.push({
          code: "probe-malformed",
          layer,
          entryPath: args.entryPath,
          ...baseControl,
          message: `Malformed hit event in ${args.entryPath}`,
        });
      }
    } else if (ev.kind === "load-error") {
      sawLoadError = true;
      findings.push({
        code: "probe-failed",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        detail: isNonBlankWellFormed(ev.message) ? ev.message : "load error",
        message: `Entry module ${args.entryPath} failed to load: ${ev.message ?? "unknown error"}`,
      });
    } else if (ev.kind === "call-ok") {
      if (ev.name !== undefined) calledNames.push(ev.name);
    } else if (ev.kind === "call-error") {
      if (ev.name !== undefined) calledNames.push(ev.name);
      findings.push({
        code: "probe-export-error",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        detail: isNonBlankWellFormed(ev.message) ? ev.message : "call error",
        message: `Export "${ev.name ?? "<unknown>"}" failed in ${args.entryPath}: ${ev.message ?? "unknown error"}`,
      });
    } else if (ev.kind === "uncaught") {
      findings.push({
        code: "probe-uncaught-error",
        layer,
        entryPath: args.entryPath,
        ...baseControl,
        detail: isNonBlankWellFormed(ev.message)
          ? ev.message
          : "uncaught error",
        message: `Uncaught error or rejection in ${args.entryPath}: ${ev.message ?? "unknown error"}`,
      });
    } else if (ev.kind === "settled") {
      sawSettled = true;
    } else if (ev.kind === "end") {
      sawEnd = true;
      endCalls = ev.callsCompleted ?? 0;
      endHits = ev.hitCount ?? 0;
      overflow = ev.overflow === true;
    }
  }

  if (events.length === 0 || !sawStart || !sawSettled || !sawEnd) {
    findings.push({
      code: "probe-incomplete",
      layer,
      entryPath: args.entryPath,
      ...baseControl,
      message: `Runtime probe for ${args.entryPath} exited without complete recorder lifecycle (exit=${String(args.procResult.code)}, start=${String(sawStart)}, settled=${String(sawSettled)}, end=${String(sawEnd)})`,
    });
  } else if (args.procResult.code !== 0) {
    findings.push({
      code: "probe-failed",
      layer,
      entryPath: args.entryPath,
      ...baseControl,
      message: `Runtime probe for ${args.entryPath} exited with non-zero status ${String(args.procResult.code)}: ${Str.trim(args.procResult.stderr)}`,
    });
  } else if (overflow || endHits !== hits.length) {
    findings.push({
      code: "probe-malformed",
      layer,
      entryPath: args.entryPath,
      ...baseControl,
      message: `Runtime probe for ${args.entryPath} lost or overflowed recorded events (expected=${String(endHits)}, observed=${String(hits.length)}, overflow=${String(overflow)})`,
    });
  }

  if (!sawLoadError) {
    for (const expectedName of args.expectedExports) {
      if (!Arr.contains(calledNames, expectedName)) {
        findings.push({
          code: "probe-incomplete",
          layer,
          entryPath: args.entryPath,
          ...baseControl,
          message: `Declared export "${expectedName}" was not executed in ${args.entryPath}`,
        });
      }
    }
  }

  return {
    entryPath: args.entryPath,
    ok: findings.length === 0,
    callsCompleted: endCalls,
    eventsRecorded: events.length,
    hits,
    findings,
  };
};

const requiredRulesFor = (
  decl: CapabilityIsolationDeclaration
): ReadonlyArray<CapabilityRuleId> => [
  ...Arr.map(Arr.dedupe(decl.forbiddenCapabilities), ruleForCapability),
  DYNAMIC_IMPORT_UNKNOWN_RULE,
];

const validateDeclarationShape = (
  decl: CapabilityIsolationDeclaration,
  violations: Array<CapabilityIsolationFinding>
): {
  readonly forbiddenSet: ReadonlySet<CapabilityKind>;
  readonly requiredRules: ReadonlyArray<CapabilityRuleId>;
  readonly totalExports: number;
} => {
  if (
    decl.entries.length === 0 &&
    decl.forbiddenCapabilities.length === 0 &&
    decl.controls.length === 0
  ) {
    violations.push({
      code: "empty-declaration",
      layer: "declaration",
      entryPath: "<declaration>",
      message: "Capability isolation declaration is empty",
    });
  }

  const forbiddenSet = new Set<CapabilityKind>();
  for (const cap of decl.forbiddenCapabilities) {
    if (forbiddenSet.has(cap)) {
      violations.push({
        code: "duplicate-capability",
        layer: "declaration",
        entryPath: "<declaration>",
        capability: cap,
        message: `Duplicate forbidden capability: ${cap}`,
      });
    }
    forbiddenSet.add(cap);
  }
  if (decl.forbiddenCapabilities.length === 0) {
    violations.push({
      code: "empty-forbidden-capabilities",
      layer: "declaration",
      entryPath: "<declaration>",
      message: "forbiddenCapabilities must list at least one capability",
    });
  }

  const seenEntries = new Set<string>();
  let totalExports = 0;
  for (const entry of decl.entries) {
    if (seenEntries.has(entry.path)) {
      violations.push({
        code: "duplicate-entry",
        layer: "declaration",
        entryPath: entry.path,
        message: `Duplicate entry module: ${entry.path}`,
      });
    }
    seenEntries.add(entry.path);
    if (entry.exports.length === 0) {
      violations.push({
        code: "empty-exports",
        layer: "declaration",
        entryPath: entry.path,
        message: `Entry module ${entry.path} declares zero exports to run`,
      });
    }
    const seenExports = new Set<string>();
    for (const ex of entry.exports) {
      if (seenExports.has(ex.name)) {
        violations.push({
          code: "duplicate-export",
          layer: "declaration",
          entryPath: entry.path,
          detail: ex.name,
          message: `Duplicate export "${ex.name}" in entry ${entry.path}`,
        });
      }
      seenExports.add(ex.name);
      totalExports += 1;
    }
  }
  if (decl.entries.length === 0) {
    violations.push({
      code: "empty-entries",
      layer: "declaration",
      entryPath: "<declaration>",
      message: "entries must list at least one entry module",
    });
  }

  const requiredRules = requiredRulesFor(decl);
  return { forbiddenSet, requiredRules, totalExports };
};

const evaluatePlantedControls = (args: {
  readonly decl: CapabilityIsolationDeclaration;
  readonly requiredRules: ReadonlyArray<CapabilityRuleId>;
  readonly fsAdapter: FsAdapter;
  readonly runtimeByControlId: ReadonlyMap<string, CapabilityProbeEvaluation>;
  readonly entryDigests: ReadonlySet<string>;
  readonly violations: Array<CapabilityIsolationFinding>;
}): {
  readonly checkedControls: ReadonlyArray<string>;
  readonly checkedRules: ReadonlyArray<CapabilityRuleId>;
  readonly controlsVerified: number;
  readonly modulesScanned: ReadonlyArray<string>;
  readonly importsFollowed: number;
  readonly packagesResolved: number;
  readonly dynamicImportsChecked: number;
  readonly conditionalBranchesSkipped: number;
  readonly uncheckedItems: ReadonlyArray<CapabilityIsolationUncheckedItem>;
} => {
  const requiredRuleSet = new Set<CapabilityRuleId>(args.requiredRules);
  const seenIds = new Set<string>();
  const seenPairs = new Set<string>();
  const seenDigests = new Map<string, string>();
  const coveredRules = new Set<CapabilityRuleId>();
  const checkedControls: Array<string> = [];
  const modulesScanned: Array<string> = [];
  const uncheckedItems: Array<CapabilityIsolationUncheckedItem> = [];
  let importsFollowed = 0;
  let packagesResolved = 0;
  let dynamicImportsChecked = 0;
  let conditionalBranchesSkipped = 0;
  let controlsVerified = 0;

  const maxGraphNodes = args.decl.maxGraphNodes ?? MAX_CAPABILITY_GRAPH_NODES;
  const maxGraphDepth = args.decl.maxGraphDepth ?? MAX_CAPABILITY_GRAPH_DEPTH;
  const forbiddenSet = new Set(args.decl.forbiddenCapabilities);

  for (const ctrl of args.decl.controls) {
    checkedControls.push(ctrl.id);
    let ctrlOk = true;

    if (seenIds.has(ctrl.id)) {
      args.violations.push({
        code: "duplicate-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Duplicate planted control id: ${ctrl.id}`,
      });
      ctrlOk = false;
    }
    seenIds.add(ctrl.id);

    const pairKey = `${ctrl.rule}\0${ctrl.entryPath}`;
    if (seenPairs.has(pairKey)) {
      args.violations.push({
        code: "duplicate-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Duplicate planted control for rule ${ctrl.rule} at ${ctrl.entryPath}`,
      });
      ctrlOk = false;
    }
    seenPairs.add(pairKey);

    if (!requiredRuleSet.has(ctrl.rule)) {
      args.violations.push({
        code: "control-wrong-rule",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} targets inactive rule ${ctrl.rule}`,
      });
      ctrlOk = false;
    }

    const ctrlBytes = args.fsAdapter.readFile(ctrl.entryPath);
    if (Result.isFailure(ctrlBytes)) {
      args.violations.push({
        code: ctrlBytes.failure.code,
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} source unreadable: ${ctrlBytes.failure.message}`,
      });
      continue;
    }

    const contentDigest = sha256Digest(ctrlBytes.success);
    const prevId = seenDigests.get(contentDigest);
    if (prevId !== undefined) {
      args.violations.push({
        code: "duplicate-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} has identical source content to ${prevId}`,
      });
      ctrlOk = false;
    } else {
      seenDigests.set(contentDigest, ctrl.id);
    }

    if (args.entryDigests.has(contentDigest)) {
      args.violations.push({
        code: "noop-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} matches a clean entry module byte-for-byte`,
      });
      ctrlOk = false;
    }

    const staticOut = analyzeModuleGraph({
      entryPath: ctrl.entryPath,
      forbiddenCapabilities: forbiddenSet,
      fsAdapter: args.fsAdapter,
      maxGraphNodes,
      maxGraphDepth,
      layer: "control",
      controlId: ctrl.id,
    });
    modulesScanned.push(...staticOut.modulesScanned);
    importsFollowed += staticOut.importsFollowed;
    packagesResolved += staticOut.packagesResolved;
    dynamicImportsChecked += staticOut.dynamicImportsChecked;
    conditionalBranchesSkipped += staticOut.conditionalBranchesSkipped;
    uncheckedItems.push(...staticOut.uncheckedItems);

    const staticRulesHit = new Set<CapabilityRuleId>();
    const staticOtherErrors: Array<CapabilityIsolationFinding> = [];
    for (const f of staticOut.findings) {
      if (f.rule !== undefined) staticRulesHit.add(f.rule);
      else staticOtherErrors.push(f);
    }

    const rtEval = args.runtimeByControlId.get(ctrl.id);
    const runtimeRulesHit = new Set<CapabilityRuleId>();
    if (rtEval !== undefined) {
      for (const hit of rtEval.hits) {
        runtimeRulesHit.add(ruleForCapability(hit.capability));
      }
    }

    const needStatic =
      ctrl.expectedLayer === "static" || ctrl.expectedLayer === "both";
    const needRuntime =
      ctrl.expectedLayer === "runtime" || ctrl.expectedLayer === "both";

    const allRulesHit = new Set<CapabilityRuleId>();
    if (needStatic) {
      for (const r of staticRulesHit) allRulesHit.add(r);
    }
    if (needRuntime) {
      for (const r of runtimeRulesHit) allRulesHit.add(r);
    }

    const unexpectedRules = Arr.filter(
      Arr.fromIterable(allRulesHit),
      (r) => r !== ctrl.rule
    );

    if (staticOtherErrors.length > 0 && needStatic) {
      args.violations.push(...staticOtherErrors);
      ctrlOk = false;
    }

    if (needRuntime && rtEval === undefined) {
      args.violations.push({
        code: "unnoticed-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} requires runtime verification but no runtime record was produced`,
      });
      ctrlOk = false;
    }

    if (needRuntime && rtEval !== undefined) {
      for (const rf of rtEval.findings) {
        if (
          rf.code === "probe-timeout" ||
          rf.code === "probe-incomplete" ||
          rf.code === "probe-malformed"
        ) {
          args.violations.push(rf);
          ctrlOk = false;
        }
      }
    }

    const staticMatched = staticRulesHit.has(ctrl.rule);
    const runtimeMatched = runtimeRulesHit.has(ctrl.rule);

    if (allRulesHit.size === 0) {
      args.violations.push({
        code: "noop-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} triggered zero rules (expected ${ctrl.rule})`,
      });
      ctrlOk = false;
    } else if (unexpectedRules.length > 0) {
      args.violations.push({
        code: "control-wrong-rule",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        detail: Arr.join(sortStrings(unexpectedRules), ","),
        message: `Planted control ${ctrl.id} triggered wrong rules (${Arr.join(sortStrings(unexpectedRules), ", ")}) instead of only ${ctrl.rule}`,
      });
      ctrlOk = false;
    } else if (
      (needStatic && !staticMatched) ||
      (needRuntime && !runtimeMatched)
    ) {
      args.violations.push({
        code: "unnoticed-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Planted control ${ctrl.id} was not caught by ${ctrl.rule} on expected layer "${ctrl.expectedLayer}" (static=${String(staticMatched)}, runtime=${String(runtimeMatched)})`,
      });
      ctrlOk = false;
    }

    if (ctrlOk) {
      controlsVerified += 1;
      coveredRules.add(ctrl.rule);
    }
  }

  for (const rule of args.requiredRules) {
    if (!coveredRules.has(rule)) {
      const hasAny = Arr.some(args.decl.controls, (c) => c.rule === rule);
      if (!hasAny) {
        args.violations.push({
          code: "missing-control",
          layer: "control",
          entryPath: "<controls>",
          rule,
          message: `Missing planted control for active rule ${rule}`,
        });
      }
    }
  }

  return {
    checkedControls,
    checkedRules: Arr.fromIterable(coveredRules),
    controlsVerified,
    modulesScanned,
    importsFollowed,
    packagesResolved,
    dynamicImportsChecked,
    conditionalBranchesSkipped,
    uncheckedItems,
  };
};

export const evaluateCapabilityIsolationSeam = (args: {
  readonly declaration: unknown;
  readonly sources: ReadonlyArray<CapabilityIsolationSource>;
  readonly runtimeRecords?: ReadonlyArray<CapabilityProbeEvaluation>;
  readonly controlRuntimeRecords?: ReadonlyMap<
    string,
    CapabilityProbeEvaluation
  >;
}): CapabilityIsolationVerdict => {
  const seamId = extractSeamId(args.declaration);
  const decoded = decodeCapabilityIsolationDeclaration(args.declaration);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(decoded.failure, seamId);
  }
  const decl = decoded.success;
  const inputDigest = computeCapabilityDeclarationDigest(decl);
  const sourcesDigest = computeCapabilitySourcesDigest(args.sources);
  const violations: Array<CapabilityIsolationFinding> = [];
  const { forbiddenSet, requiredRules, totalExports } =
    validateDeclarationShape(decl, violations);

  const fsAdapter = createMemoryFsAdapter(args.sources);
  const maxGraphNodes = decl.maxGraphNodes ?? MAX_CAPABILITY_GRAPH_NODES;
  const maxGraphDepth = decl.maxGraphDepth ?? MAX_CAPABILITY_GRAPH_DEPTH;

  const checkedEntries: Array<string> = [];
  const checkedModules: Array<string> = [];
  const uncheckedItems: Array<CapabilityIsolationUncheckedItem> = [];
  const entryDigests = new Set<string>();
  let importsFollowed = 0;
  let packagesResolved = 0;
  let dynamicImportsChecked = 0;
  let conditionalBranchesSkipped = 0;

  for (const entry of decl.entries) {
    checkedEntries.push(entry.path);
    const entryBytes = fsAdapter.readFile(entry.path);
    if (Result.isSuccess(entryBytes)) {
      entryDigests.add(sha256Digest(entryBytes.success));
    }
    const out = analyzeModuleGraph({
      entryPath: entry.path,
      forbiddenCapabilities: forbiddenSet,
      fsAdapter,
      maxGraphNodes,
      maxGraphDepth,
      layer: "static",
    });
    checkedModules.push(...out.modulesScanned);
    importsFollowed += out.importsFollowed;
    packagesResolved += out.packagesResolved;
    dynamicImportsChecked += out.dynamicImportsChecked;
    conditionalBranchesSkipped += out.conditionalBranchesSkipped;
    uncheckedItems.push(...out.uncheckedItems);
    violations.push(...out.findings);
  }

  let exportsCalled = 0;
  let runtimeProbesRun = 0;
  let runtimeEventsRecorded = 0;
  if (args.runtimeRecords !== undefined) {
    const byEntry = new Map(
      Arr.map(args.runtimeRecords, (r) => [r.entryPath, r] as const)
    );
    for (const entry of decl.entries) {
      const rec = byEntry.get(entry.path);
      if (rec === undefined) {
        violations.push({
          code: "probe-incomplete",
          layer: "runtime",
          entryPath: entry.path,
          message: `Missing runtime probe record for entry ${entry.path}`,
        });
        continue;
      }
      runtimeProbesRun += 1;
      exportsCalled += rec.callsCompleted;
      runtimeEventsRecorded += rec.eventsRecorded;
      violations.push(...rec.findings);
    }
  } else {
    uncheckedItems.push({
      scope: "runtime",
      reason:
        "No runtime probe records supplied; only static import-graph analysis ran.",
    });
  }

  const controlOut = evaluatePlantedControls({
    decl,
    requiredRules,
    fsAdapter,
    runtimeByControlId: args.controlRuntimeRecords ?? new Map(),
    entryDigests,
    violations,
  });
  checkedModules.push(...controlOut.modulesScanned);
  importsFollowed += controlOut.importsFollowed;
  packagesResolved += controlOut.packagesResolved;
  dynamicImportsChecked += controlOut.dynamicImportsChecked;
  conditionalBranchesSkipped += controlOut.conditionalBranchesSkipped;
  uncheckedItems.push(...controlOut.uncheckedItems);

  return buildVerdict({
    seamId: decl.seamId,
    inputDigest,
    sourcesDigest,
    checkedEntries,
    checkedModules,
    checkedControls: controlOut.checkedControls,
    checkedRules: controlOut.checkedRules,
    uncheckedItems,
    totals: {
      entries: decl.entries.length,
      exportsDeclared: totalExports,
      exportsCalled,
      modulesScanned: new Set(checkedModules).size,
      importsFollowed,
      packagesResolved,
      dynamicImportsChecked,
      conditionalBranchesSkipped,
      runtimeProbesRun,
      runtimeEventsRecorded,
      controlsDeclared: decl.controls.length,
      controlsVerified: controlOut.controlsVerified,
      rulesRequired: requiredRules.length,
      rulesCovered: controlOut.checkedRules.length,
    },
    violations,
  });
};

export const evaluateCapabilityIsolationDeclarationJson = (
  raw: string
): CapabilityIsolationVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return refuseCapabilityIsolationSeam(parsed.failure.message);
  }
  const seamId = extractSeamId(parsed.success);
  const decoded = decodeCapabilityIsolationDeclaration(parsed.success);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(decoded.failure, seamId);
  }
  const decl = decoded.success;
  const violations: Array<CapabilityIsolationFinding> = [];
  const { requiredRules, totalExports } = validateDeclarationShape(
    decl,
    violations
  );
  const covered = new Set<CapabilityRuleId>();
  const seenIds = new Set<string>();
  for (const ctrl of decl.controls) {
    if (seenIds.has(ctrl.id)) {
      violations.push({
        code: "duplicate-control",
        layer: "control",
        entryPath: ctrl.entryPath,
        rule: ctrl.rule,
        controlId: ctrl.id,
        message: `Duplicate planted control id: ${ctrl.id}`,
      });
    }
    seenIds.add(ctrl.id);
    covered.add(ctrl.rule);
  }
  for (const rule of requiredRules) {
    if (!covered.has(rule)) {
      violations.push({
        code: "missing-control",
        layer: "control",
        entryPath: "<controls>",
        rule,
        message: `Missing planted control for active rule ${rule}`,
      });
    }
  }
  return buildVerdict({
    seamId: decl.seamId,
    inputDigest: computeCapabilityDeclarationDigest(decl),
    sourcesDigest: null,
    checkedEntries: Arr.map(decl.entries, (e) => e.path),
    checkedModules: [],
    checkedControls: Arr.map(decl.controls, (c) => c.id),
    checkedRules: Arr.filter(requiredRules, (r) => covered.has(r)),
    uncheckedItems: [
      {
        scope: "sources",
        reason: "Declaration-only check; source files were not read.",
      },
      {
        scope: "runtime",
        reason: "Declaration-only check; runtime probes were not run.",
      },
    ],
    totals: {
      entries: decl.entries.length,
      exportsDeclared: totalExports,
      exportsCalled: 0,
      modulesScanned: 0,
      importsFollowed: 0,
      packagesResolved: 0,
      dynamicImportsChecked: 0,
      conditionalBranchesSkipped: 0,
      runtimeProbesRun: 0,
      runtimeEventsRecorded: 0,
      controlsDeclared: decl.controls.length,
      controlsVerified: 0,
      rulesRequired: requiredRules.length,
      rulesCovered: Arr.filter(requiredRules, (r) => covered.has(r)).length,
    },
    violations,
  });
};

export const verifyCapabilityIsolationSeam = async (args: {
  readonly declaration: unknown;
  readonly rootDir: string;
  readonly nodePath?: string;
  readonly runProc: CapabilityProcRunner | undefined;
}): Promise<CapabilityIsolationVerdict> => {
  const seamId = extractSeamId(args.declaration);
  const decoded = decodeCapabilityIsolationDeclaration(args.declaration);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(decoded.failure, seamId);
  }
  const decl = decoded.success;
  const inputDigest = computeCapabilityDeclarationDigest(decl);
  const violations: Array<CapabilityIsolationFinding> = [];
  const { forbiddenSet, requiredRules, totalExports } =
    validateDeclarationShape(decl, violations);

  if (args.runProc === undefined) {
    violations.push({
      code: "probe-runner-missing",
      layer: "runtime",
      entryPath: "<runtime>",
      message:
        "A sandboxed process runner (realize/proc.ts runProcSafe) is required; unsandboxed execution is refused.",
    });
    return buildVerdict({
      seamId: decl.seamId,
      inputDigest,
      sourcesDigest: null,
      checkedEntries: Arr.map(decl.entries, (e) => e.path),
      checkedModules: [],
      checkedControls: Arr.map(decl.controls, (c) => c.id),
      checkedRules: [],
      uncheckedItems: [],
      totals: emptyTotals(),
      violations,
    });
  }

  const diskRes = createDiskFsAdapter(args.rootDir);
  if (Result.isFailure(diskRes)) {
    violations.push({
      code: "unreadable-source",
      layer: "static",
      entryPath: "<rootDir>",
      message: diskRes.failure,
    });
    return buildVerdict({
      seamId: decl.seamId,
      inputDigest,
      sourcesDigest: null,
      checkedEntries: Arr.map(decl.entries, (e) => e.path),
      checkedModules: [],
      checkedControls: Arr.map(decl.controls, (c) => c.id),
      checkedRules: [],
      uncheckedItems: [],
      totals: emptyTotals(),
      violations,
    });
  }

  const { rootReal, adapter: fsAdapter } = diskRes.success;
  const nodePath = args.nodePath ?? process.execPath;
  const maxGraphNodes = decl.maxGraphNodes ?? MAX_CAPABILITY_GRAPH_NODES;
  const maxGraphDepth = decl.maxGraphDepth ?? MAX_CAPABILITY_GRAPH_DEPTH;
  const timeoutMs = decl.timeoutMs ?? DEFAULT_CAPABILITY_TIMEOUT_MS;
  const settleMs = decl.settleMs ?? DEFAULT_CAPABILITY_SETTLE_MS;

  const checkedEntries: Array<string> = [];
  const checkedModules: Array<string> = [];
  const uncheckedItems: Array<CapabilityIsolationUncheckedItem> = [];
  const entryDigests = new Set<string>();
  const sourceRecords = new Map<string, string | null>();
  let importsFollowed = 0;
  let packagesResolved = 0;
  let dynamicImportsChecked = 0;
  let conditionalBranchesSkipped = 0;

  for (const entry of decl.entries) {
    checkedEntries.push(entry.path);
    const entryBytes = fsAdapter.readFile(entry.path);
    if (Result.isSuccess(entryBytes)) {
      entryDigests.add(sha256Digest(entryBytes.success));
      sourceRecords.set(entry.path, entryBytes.success);
    } else {
      sourceRecords.set(entry.path, null);
    }
    const out = analyzeModuleGraph({
      entryPath: entry.path,
      forbiddenCapabilities: forbiddenSet,
      fsAdapter,
      maxGraphNodes,
      maxGraphDepth,
      layer: "static",
    });
    checkedModules.push(...out.modulesScanned);
    importsFollowed += out.importsFollowed;
    packagesResolved += out.packagesResolved;
    dynamicImportsChecked += out.dynamicImportsChecked;
    conditionalBranchesSkipped += out.conditionalBranchesSkipped;
    uncheckedItems.push(...out.uncheckedItems);
    violations.push(...out.findings);
    for (const modPath of out.modulesScanned) {
      if (!sourceRecords.has(modPath)) {
        const res = fsAdapter.readFile(modPath);
        sourceRecords.set(modPath, Result.isSuccess(res) ? res.success : null);
      }
    }
  }

  let exportsCalled = 0;
  let runtimeProbesRun = 0;
  let runtimeEventsRecorded = 0;

  for (const entry of decl.entries) {
    if (!fsAdapter.existsFile(entry.path)) continue;
    const plan = buildCapabilityProbePlan({
      nodePath,
      rootDir: rootReal,
      entryPath: entry.path,
      forbiddenCapabilities: decl.forbiddenCapabilities,
      exports: entry.exports,
      timeoutMs,
      settleMs,
    });
    const procResult = await args.runProc(plan.procInput);
    runtimeProbesRun += 1;
    const evaluated = evaluateCapabilityProbeRecord({
      entryPath: entry.path,
      nonce: plan.nonce,
      sentinel: plan.sentinel,
      forbiddenCapabilities: decl.forbiddenCapabilities,
      expectedExports: plan.expectedExports,
      procResult,
      layer: "runtime",
    });
    exportsCalled += evaluated.callsCompleted;
    runtimeEventsRecorded += evaluated.eventsRecorded;
    violations.push(...evaluated.findings);
  }

  const runtimeByControlId = new Map<string, CapabilityProbeEvaluation>();
  for (const ctrl of decl.controls) {
    const needRuntime =
      ctrl.expectedLayer === "runtime" || ctrl.expectedLayer === "both";
    if (!needRuntime) continue;
    if (!fsAdapter.existsFile(ctrl.entryPath)) continue;
    const plan = buildCapabilityProbePlan({
      nodePath,
      rootDir: rootReal,
      entryPath: ctrl.entryPath,
      forbiddenCapabilities: decl.forbiddenCapabilities,
      exports: ctrl.exports,
      timeoutMs,
      settleMs,
    });
    const procResult = await args.runProc(plan.procInput);
    runtimeProbesRun += 1;
    const evaluated = evaluateCapabilityProbeRecord({
      entryPath: ctrl.entryPath,
      nonce: plan.nonce,
      sentinel: plan.sentinel,
      forbiddenCapabilities: decl.forbiddenCapabilities,
      expectedExports: plan.expectedExports,
      procResult,
      layer: "control",
      controlId: ctrl.id,
    });
    runtimeEventsRecorded += evaluated.eventsRecorded;
    runtimeByControlId.set(ctrl.id, evaluated);
  }

  const controlOut = evaluatePlantedControls({
    decl,
    requiredRules,
    fsAdapter,
    runtimeByControlId,
    entryDigests,
    violations,
  });
  checkedModules.push(...controlOut.modulesScanned);
  importsFollowed += controlOut.importsFollowed;
  packagesResolved += controlOut.packagesResolved;
  dynamicImportsChecked += controlOut.dynamicImportsChecked;
  conditionalBranchesSkipped += controlOut.conditionalBranchesSkipped;
  uncheckedItems.push(...controlOut.uncheckedItems);
  for (const modPath of controlOut.modulesScanned) {
    if (!sourceRecords.has(modPath)) {
      const res = fsAdapter.readFile(modPath);
      sourceRecords.set(modPath, Result.isSuccess(res) ? res.success : null);
    }
  }

  const sourcesDigest = computeCapabilitySourcesDigest(
    Arr.map(Arr.fromIterable(sourceRecords.entries()), ([path, content]) => ({
      path,
      content,
    }))
  );

  return buildVerdict({
    seamId: decl.seamId,
    inputDigest,
    sourcesDigest,
    checkedEntries,
    checkedModules,
    checkedControls: controlOut.checkedControls,
    checkedRules: controlOut.checkedRules,
    uncheckedItems,
    totals: {
      entries: decl.entries.length,
      exportsDeclared: totalExports,
      exportsCalled,
      modulesScanned: new Set(checkedModules).size,
      importsFollowed,
      packagesResolved,
      dynamicImportsChecked,
      conditionalBranchesSkipped,
      runtimeProbesRun,
      runtimeEventsRecorded,
      controlsDeclared: decl.controls.length,
      controlsVerified: controlOut.controlsVerified,
      rulesRequired: requiredRules.length,
      rulesCovered: controlOut.checkedRules.length,
    },
    violations,
  });
};
