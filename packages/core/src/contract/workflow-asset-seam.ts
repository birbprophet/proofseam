import { parse, type ParserOptions } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as OptMod from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { conditionRefused } from "./condition-expression.ts";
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
import {
  WasmAbiExport,
  type WasmExternType,
  type WasmValueType,
} from "./wasm-abi.ts";
import { parseWorkflowYaml } from "./workflow-yaml.ts";

export const WORKFLOW_ASSET_SCHEMA_VERSION = "workflow-asset-seam/1" as const;

export const GITHUB_DIFF_FILE_LIMIT_COM = 3000;
export const GITHUB_DIFF_FILE_LIMIT_GHES_LEGACY = 300;
export const GITHUB_PUSH_COMMIT_LIMIT = 1000;
export const MAX_WORKFLOW_ASSET_RULES = 256;
export const MAX_AUTOMATON_STATES = 4096;
export const MAX_AUTOMATON_STEPS = 32_768;
export const MAX_FILTER_PATTERNS = 256;
export const MAX_FILTER_PATTERN_LENGTH = 512;
export const MAX_SOURCE_CHARS = 512_000;
export const MAX_MANIFEST_ENTRIES = 512;

export const GITHUB_WORKFLOW_DOCS = [
  "https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax",
  "https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow",
] as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const WorkflowAssetRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (isConfinedPath(p) &&
        p !== "" &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type WorkflowAssetRepoPath = typeof WorkflowAssetRepoPath.Type;

export const WorkflowFilterEvent = Lit([
  "push",
  "pull_request",
  "pull_request_target",
  "merge_group",
  "workflow_dispatch",
  "workflow_call",
  "workflow_run",
  "schedule",
]);
export type WorkflowFilterEvent = typeof WorkflowFilterEvent.Type;

export const WorkflowDiffEnvironment = Lit(["github-com", "ghes-legacy"]);
export type WorkflowDiffEnvironment = typeof WorkflowDiffEnvironment.Type;

export const WorkflowPathRule = St({
  ruleId: NB,
  pathPattern: NB,
  workflowPath: WorkflowAssetRepoPath,
  requiredJob: NB,
  event: WorkflowFilterEvent,
  targetBranch: Opt(NB),
  isTagPush: Opt(S.Boolean),
  requiredCheck: Opt(S.Boolean),
  maxChangedFiles: Opt(StrictNat),
  environment: Opt(WorkflowDiffEnvironment),
});
export type WorkflowPathRule = typeof WorkflowPathRule.Type;

export const FfiCallingConvention = Lit([
  "c",
  "system",
  "stdcall",
  "fastcall",
  "wasm",
]);
export type FfiCallingConvention = typeof FfiCallingConvention.Type;

export const FfiOwnership = Lit([
  "borrowed",
  "owned",
  "caller-frees",
  "callee-frees",
  "copy",
  "none",
]);
export type FfiOwnership = typeof FfiOwnership.Type;

export const FfiTypeKind = Lit([
  "void",
  "bool",
  "int",
  "float",
  "pointer",
  "opaque",
]);
export type FfiTypeKind = typeof FfiTypeKind.Type;

export const FfiBitWidth = Lit([8, 16, 32, 64, 128]);
export type FfiBitWidth = typeof FfiBitWidth.Type;

export const FfiSignedness = Lit(["signed", "unsigned"]);
export type FfiSignedness = typeof FfiSignedness.Type;

export const FfiPointerSpec = St({
  mutable: S.Boolean,
  optional: S.Boolean,
  ownership: FfiOwnership,
  pointee: NB,
});
export type FfiPointerSpec = typeof FfiPointerSpec.Type;

export const FfiTypeSpec = St({
  kind: FfiTypeKind,
  width: Opt(FfiBitWidth),
  signedness: Opt(FfiSignedness),
  isSize: Opt(S.Boolean),
  pointer: Opt(FfiPointerSpec),
  ownership: Opt(FfiOwnership),
  opaqueName: Opt(NB),
});
export type FfiTypeSpec = typeof FfiTypeSpec.Type;

export const FfiParamSpec = St({
  name: NB,
  type: FfiTypeSpec,
});
export type FfiParamSpec = typeof FfiParamSpec.Type;

export const FfiFunctionManifest = St({
  name: NB,
  callingConvention: FfiCallingConvention,
  params: A(FfiParamSpec),
  returnType: FfiTypeSpec,
});
export type FfiFunctionManifest = typeof FfiFunctionManifest.Type;

export const AssetManifestEntry = St({
  path: WorkflowAssetRepoPath,
  size: StrictNat,
  digest: H,
  mediaType: NB,
});
export type AssetManifestEntry = typeof AssetManifestEntry.Type;

export const NativeLibraryFormat = Lit([
  "elf",
  "mach-o",
  "pe",
  "static-lib",
  "unknown",
]);
export type NativeLibraryFormat = typeof NativeLibraryFormat.Type;

export const NativeLibraryDeclaration = St({
  path: WorkflowAssetRepoPath,
  format: NativeLibraryFormat,
  exportedNames: A(NB),
});
export type NativeLibraryDeclaration = typeof NativeLibraryDeclaration.Type;

export const SourceTextFile = St({
  path: WorkflowAssetRepoPath,
  content: S.NullOr(S.String),
});
export type SourceTextFile = typeof SourceTextFile.Type;

export const WasmArtifactInput = St({
  path: WorkflowAssetRepoPath,
  base64: Opt(S.NullOr(S.String)),
  exports: Opt(A(WasmAbiExport)),
});
export type WasmArtifactInput = typeof WasmArtifactInput.Type;

export const WorkflowAssetInput = St({
  schemaVersion: L(WORKFLOW_ASSET_SCHEMA_VERSION),
  seamId: NB,
  workflowRules: A(WorkflowPathRule),
  workflows: A(SourceTextFile),
  assets: A(AssetManifestEntry),
  observedAssets: A(AssetManifestEntry),
  ffiFunctions: A(FfiFunctionManifest),
  tsDeclaration: Opt(SourceTextFile),
  rustExtern: Opt(SourceTextFile),
  wasmModule: Opt(WasmArtifactInput),
  nativeLibraries: A(NativeLibraryDeclaration),
});
export type WorkflowAssetInput = typeof WorkflowAssetInput.Type;

export const WorkflowAssetViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "zero-checked-items",
  "unread-source",
  "duplicate-declaration",
  "workflow-missing",
  "workflow-invalid-yaml",
  "mutually-exclusive-filter",
  "invalid-filter-pattern",
  "unsupported-event-filter",
  "event-not-triggered",
  "branch-filter-skips",
  "path-not-covered",
  "undocumented-dotfile-behavior",
  "undecidable-pattern-coverage",
  "diff-file-limit-exceeded",
  "required-job-missing",
  "job-condition-skips",
  "job-needs-missing",
  "required-check-skipped",
  "reusable-workflow-unfollowed",
  "third-party-path-filter",
  "unfollowable-job-condition",
  "asset-missing",
  "asset-extra",
  "asset-renamed",
  "asset-size-mismatch",
  "asset-digest-mismatch",
  "asset-media-type-mismatch",
  "ffi-parse-error",
  "ffi-missing",
  "ffi-extra",
  "ffi-renamed",
  "ffi-param-count-mismatch",
  "ffi-param-order-mismatch",
  "ffi-calling-convention-mismatch",
  "ffi-width-mismatch",
  "ffi-sign-mismatch",
  "ffi-i64-as-js-number",
  "ffi-optional-pointer-required",
  "ffi-pointer-mismatch",
  "ffi-return-type-mismatch",
  "ffi-type-mismatch",
  "native-lib-missing-symbol",
  "native-lib-extra-symbol",
  "native-lib-renamed-symbol",
  "control-missing",
  "control-duplicate",
  "control-noop",
  "control-unnoticed",
  "control-wrong-rule",
]);
export type WorkflowAssetViolationCode = typeof WorkflowAssetViolationCode.Type;

export const WorkflowAssetSurface = Lit([
  "input",
  "workflow-path",
  "workflow-job",
  "asset",
  "ffi-ts",
  "ffi-rust",
  "ffi-wasm",
  "native-lib",
  "control",
]);
export type WorkflowAssetSurface = typeof WorkflowAssetSurface.Type;

export const WorkflowAssetFinding = St({
  code: WorkflowAssetViolationCode,
  surface: WorkflowAssetSurface,
  target: NB,
  message: NB,
  witness: Opt(S.String),
  expected: Opt(S.String),
  actual: Opt(S.String),
  source: Opt(S.String),
});
export type WorkflowAssetFinding = typeof WorkflowAssetFinding.Type;

export const UncheckedNote = St({
  scope: NB,
  target: NB,
  reason: NB,
});
export type UncheckedNote = typeof UncheckedNote.Type;

export const WorkflowAssetCounts = St({
  workflowRules: StrictNat,
  workflows: StrictNat,
  jobs: StrictNat,
  assets: StrictNat,
  ffiFunctions: StrictNat,
  tsDeclarations: StrictNat,
  rustDeclarations: StrictNat,
  wasmModules: StrictNat,
  nativeLibraries: StrictNat,
  controls: StrictNat,
});
export type WorkflowAssetCounts = typeof WorkflowAssetCounts.Type;

export const WorkflowAssetVerdict = St({
  schemaVersion: L(WORKFLOW_ASSET_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  checked: WorkflowAssetCounts,
  checkedItems: A(NB),
  whatCouldNotBeChecked: A(UncheckedNote),
  violations: A(WorkflowAssetFinding),
  inputDigest: S.NullOr(H),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type WorkflowAssetVerdict = typeof WorkflowAssetVerdict.Type;

export const WorkflowAssetControl = St({
  controlId: NB,
  ruleCode: WorkflowAssetViolationCode,
  targetId: NB,
  mutatedInput: WorkflowAssetInput,
});
export type WorkflowAssetControl = typeof WorkflowAssetControl.Type;

export interface WorkflowAssetArtifacts {
  readonly wasmBytes?: Uint8Array | undefined;
}

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const findForbiddenKey = (value: unknown, depth = 0): string | null => {
  if (depth > 64) return null;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = findForbiddenKey(item, depth + 1);
      if (hit !== null) return hit;
    }
    return null;
  }
  if (!isPlainRecord(value)) return null;
  for (const key of Rec.keys(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = findForbiddenKey(value[key], depth + 1);
    if (hit !== null) return hit;
  }
  return null;
};

const rawDecodeInput = decodeStrict(WorkflowAssetInput);

export const decodeWorkflowAssetInput = (
  raw: unknown
): Result.Result<WorkflowAssetInput, string> => {
  const forbidden = findForbiddenKey(raw);
  if (forbidden !== null) {
    return Result.fail(`Forbidden prototype-pollution key: ${forbidden}`);
  }
  const decoded = rawDecodeInput(raw);
  if (Result.isFailure(decoded)) {
    return Result.fail(
      `Invalid workflow-asset input: ${decoded.failure.message}`
    );
  }
  const input = decoded.success;
  if (input.workflowRules.length > MAX_WORKFLOW_ASSET_RULES) {
    return Result.fail(
      `workflowRules exceeds max ${String(MAX_WORKFLOW_ASSET_RULES)}`
    );
  }
  if (input.assets.length > MAX_MANIFEST_ENTRIES) {
    return Result.fail(`assets exceeds max ${String(MAX_MANIFEST_ENTRIES)}`);
  }
  if (input.observedAssets.length > MAX_MANIFEST_ENTRIES) {
    return Result.fail(
      `observedAssets exceeds max ${String(MAX_MANIFEST_ENTRIES)}`
    );
  }
  if (input.ffiFunctions.length > MAX_MANIFEST_ENTRIES) {
    return Result.fail(
      `ffiFunctions exceeds max ${String(MAX_MANIFEST_ENTRIES)}`
    );
  }
  if (input.nativeLibraries.length > MAX_MANIFEST_ENTRIES) {
    return Result.fail(
      `nativeLibraries exceeds max ${String(MAX_MANIFEST_ENTRIES)}`
    );
  }
  return Result.succeed(input);
};

export const decodeWorkflowAssetInputJson = (
  raw: string
): Result.Result<WorkflowAssetInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return decodeWorkflowAssetInput(parsed.success);
};

export const describeObservedAsset = (input: {
  readonly path: string;
  readonly bytes: Uint8Array;
  readonly mediaType: string;
}): AssetManifestEntry => ({
  path: input.path,
  size: input.bytes.byteLength,
  digest: sha256Digest(input.bytes),
  mediaType: input.mediaType,
});

const EMPTY_COUNTS: WorkflowAssetCounts = {
  workflowRules: 0,
  workflows: 0,
  jobs: 0,
  assets: 0,
  ffiFunctions: 0,
  tsDeclarations: 0,
  rustDeclarations: 0,
  wasmModules: 0,
  nativeLibraries: 0,
  controls: 0,
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(xs), Order.String);

const findingKey = (f: WorkflowAssetFinding): string =>
  canonicalJson([
    f.code,
    f.surface,
    f.target,
    f.witness ?? "",
    f.expected ?? "",
    f.actual ?? "",
    f.source ?? "",
    f.message,
  ]);

const noteKey = (n: UncheckedNote): string =>
  canonicalJson([n.scope, n.target, n.reason]);

const buildVerdict = (body: {
  readonly seamId: string;
  readonly checked: WorkflowAssetCounts;
  readonly checkedItems: ReadonlyArray<string>;
  readonly whatCouldNotBeChecked: ReadonlyArray<UncheckedNote>;
  readonly violations: ReadonlyArray<WorkflowAssetFinding>;
  readonly inputDigest: H | null;
}): WorkflowAssetVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedItems = sortStrings(body.checkedItems);
  const whatCouldNotBeChecked = Arr.dedupeWith(
    kit.sortBy(body.whatCouldNotBeChecked, noteKey),
    (a, b) => noteKey(a) === noteKey(b)
  );
  const violations = Arr.dedupeWith(
    kit.sortBy(body.violations, findingKey),
    (a, b) => findingKey(a) === findingKey(b)
  );
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: WORKFLOW_ASSET_SCHEMA_VERSION,
    seamId,
    accepted,
    checked: body.checked,
    checkedItems,
    whatCouldNotBeChecked,
    violations,
    inputDigest: body.inputDigest,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("workflow-asset-verdict/1", [
      canonicalJson({
        ...sealed,
        checked: { ...sealed.checked },
        whatCouldNotBeChecked: Arr.map(whatCouldNotBeChecked, (n) => ({
          ...n,
        })),
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): WorkflowAssetVerdict =>
  buildVerdict({
    seamId,
    checked: EMPTY_COUNTS,
    checkedItems: [],
    whatCouldNotBeChecked: [],
    violations: [
      {
        code: "invalid-input",
        surface: "input",
        target: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Workflow/asset input was refused",
      },
    ],
    inputDigest: null,
  });

export const refuseWorkflowAssetSeam = (
  message: string
): WorkflowAssetVerdict => refuseWithSeamId(message, "<input>");

const computeInputDigest = (input: WorkflowAssetInput): H =>
  digestOf("workflow-asset-input/1", [canonicalJson(input)]);

const inRange = (value: number, minimum: number, maximum: number): boolean =>
  Num.between({ minimum, maximum })(value);

const codePoint0 = (s: string): number | undefined =>
  OptMod.getOrUndefined(Str.codePointAt(0)(s));

const isAsciiLower = (code: number): boolean => inRange(code, 0x61, 0x7a);
const isAsciiUpper = (code: number): boolean => inRange(code, 0x41, 0x5a);
const isAsciiDigit = (code: number): boolean => inRange(code, 0x30, 0x39);
const isAsciiAlnum = (code: number): boolean =>
  isAsciiLower(code) || isAsciiUpper(code) || isAsciiDigit(code);

const sameRangeClass = (a: number, b: number): boolean =>
  (isAsciiLower(a) && isAsciiLower(b)) ||
  (isAsciiUpper(a) && isAsciiUpper(b)) ||
  (isAsciiDigit(a) && isAsciiDigit(b));

interface CharRange {
  readonly lo: number;
  readonly hi: number;
}

type FilterAtom =
  | { readonly kind: "lit"; readonly code: number }
  | { readonly kind: "class"; readonly ranges: ReadonlyArray<CharRange> }
  | {
      readonly kind: "quant";
      readonly inner: FilterAtom;
      readonly op: "?" | "+";
    }
  | { readonly kind: "star" }
  | { readonly kind: "globstar" }
  | { readonly kind: "globstarSlash" }
  | { readonly kind: "slashGlobstar" }
  | { readonly kind: "slashGlobstarSlash" };

export interface CompiledGithubFilter {
  readonly raw: string;
  readonly kind: "path" | "ref";
  readonly negated: boolean;
  readonly matchAllExplicit: boolean;
  readonly atoms: ReadonlyArray<FilterAtom>;
}

const SLASH = 0x2f;
const DOT = 0x2e;
const REF_ESCAPABLE = new Set(["*", "?", "+", "[", "]", "!", "\\"]);

const parseCharClass = (
  body: string,
  start: number
): Result.Result<
  { readonly ranges: ReadonlyArray<CharRange>; readonly next: number },
  string
> => {
  const ranges: Array<CharRange> = [];
  let i = start + 1;
  if (i >= body.length) return Result.fail("Unclosed character class '['");
  const first = body[i] ?? "";
  if (first === "!" || first === "^") {
    return Result.fail(
      "Negated character class is not documented in GitHub filter syntax"
    );
  }
  if (first === "]") return Result.fail("Empty character class '[]'");
  while (i < body.length) {
    const ch = body[i] ?? "";
    if (ch === "]") {
      if (ranges.length === 0) {
        return Result.fail("Empty character class '[]'");
      }
      return Result.succeed({ ranges, next: i + 1 });
    }
    const lo = codePoint0(ch);
    if (lo === undefined || !isAsciiAlnum(lo)) {
      return Result.fail(
        `Character '${ch}' inside [...] is outside documented alphanumeric syntax`
      );
    }
    if (body[i + 1] === "-" && i + 2 < body.length && body[i + 2] !== "]") {
      const hiCh = body[i + 2] ?? "";
      const hi = codePoint0(hiCh);
      if (hi === undefined || !sameRangeClass(lo, hi) || lo > hi) {
        return Result.fail(
          `Character range '${ch}-${hiCh}' must stay within a-z, A-Z, or 0-9 in ascending order`
        );
      }
      ranges.push({ lo, hi });
      i += 3;
      continue;
    }
    if (body[i + 1] === "-" && (i + 2 >= body.length || body[i + 2] === "]")) {
      return Result.fail("Trailing '-' in character class is not documented");
    }
    ranges.push({ lo, hi: lo });
    i += 1;
  }
  return Result.fail("Unclosed character class '['");
};

export const compileGithubFilterPattern = (input: {
  readonly pattern: string;
  readonly kind: "path" | "ref";
}): Result.Result<CompiledGithubFilter, string> => {
  const { pattern: raw, kind } = input;
  if (typeof raw !== "string" || raw.length === 0) {
    return Result.fail("Filter pattern must be a non-empty string");
  }
  if (raw.length > MAX_FILTER_PATTERN_LENGTH) {
    return Result.fail(
      `Filter pattern exceeds max length ${String(MAX_FILTER_PATTERN_LENGTH)}`
    );
  }
  if (!raw.isWellFormed() || /[\0\r\n]/u.test(raw)) {
    return Result.fail(
      "Filter pattern contains NUL, newline, or lone surrogate"
    );
  }
  const negated = Str.startsWith("!")(raw);
  const body = negated ? Str.slice(1)(raw) : raw;
  if (body.length === 0) {
    return Result.fail("Negated filter pattern cannot be empty");
  }
  if (Str.startsWith("!")(body)) {
    return Result.fail(
      "Double negation '!!' is not documented in GitHub filter syntax"
    );
  }
  if (kind === "path") {
    if (Str.startsWith("/")(body)) {
      return Result.fail("Path filter pattern must not start with '/'");
    }
    if (Str.endsWith("/")(body)) {
      return Result.fail("Path filter pattern must not end with '/'");
    }
    if (Str.includes("//")(body)) {
      return Result.fail("Path filter pattern must not contain '//'");
    }
    const segs = Str.split("/")(body);
    if (Arr.some(segs, (s) => s === "." || s === "..")) {
      return Result.fail("Path filter pattern must not contain '.' or '..'");
    }
  }
  const atoms: Array<FilterAtom> = [];
  let i = 0;
  while (i < body.length) {
    const ch = body[i] ?? "";
    if (ch === "\\") {
      if (kind === "path") {
        return Result.fail(
          "Backslash escape in paths filter is not documented by GitHub Actions"
        );
      }
      const next = body[i + 1];
      if (next === undefined || !REF_ESCAPABLE.has(next)) {
        return Result.fail(
          `Unsupported backslash escape '\\${next ?? ""}' in ${kind} filter`
        );
      }
      const code = codePoint0(next);
      if (code === undefined) return Result.fail("Invalid escaped character");
      atoms.push({ kind: "lit", code });
      i += 2;
      continue;
    }
    if (ch === "{" || ch === "}" || ch === "(" || ch === ")" || ch === "|") {
      return Result.fail(
        `Character '${ch}' is not documented in GitHub filter syntax`
      );
    }
    if (ch === "]") {
      return Result.fail("Unmatched ']' in filter pattern");
    }
    if (ch === "[") {
      const cls = parseCharClass(body, i);
      if (Result.isFailure(cls)) return Result.fail(cls.failure);
      atoms.push({ kind: "class", ranges: cls.success.ranges });
      i = cls.success.next;
      continue;
    }
    if (ch === "*" && body[i + 1] === "*") {
      if (body[i + 2] === "*") {
        return Result.fail("Triple wildcard '***' is not documented");
      }
      const prev = atoms[atoms.length - 1];
      const after = body[i + 2];
      const prevIsSlash = prev?.kind === "lit" && prev.code === SLASH;
      if (prevIsSlash && after === "/") {
        atoms.pop();
        atoms.push({ kind: "slashGlobstarSlash" });
        i += 3;
        continue;
      }
      if (prevIsSlash && after === undefined) {
        atoms.pop();
        atoms.push({ kind: "slashGlobstar" });
        i += 2;
        continue;
      }
      if ((atoms.length === 0 || prevIsSlash) && after === "/") {
        atoms.push({ kind: "globstarSlash" });
        i += 3;
        continue;
      }
      atoms.push({ kind: "globstar" });
      i += 2;
      continue;
    }
    if (ch === "*") {
      atoms.push({ kind: "star" });
      i += 1;
      continue;
    }
    if (ch === "?" || ch === "+") {
      const prev = atoms[atoms.length - 1];
      if (
        prev === undefined ||
        (prev.kind !== "lit" && prev.kind !== "class")
      ) {
        return Result.fail(
          `Quantifier '${ch}' must follow a literal character or character class`
        );
      }
      if (prev.kind === "lit" && prev.code === SLASH) {
        return Result.fail(`Quantifier '${ch}' cannot apply to '/'`);
      }
      atoms.pop();
      atoms.push({ kind: "quant", inner: prev, op: ch });
      i += 1;
      continue;
    }
    const code = codePoint0(ch);
    if (code === undefined) return Result.fail("Invalid character in pattern");
    const step = code > 0xffff ? 2 : 1;
    atoms.push({ kind: "lit", code });
    i += step;
  }
  const matchAllExplicit = !negated && body === "**";
  return Result.succeed({ raw, kind, negated, matchAllExplicit, atoms });
};

interface Minterm {
  readonly lo: number;
  readonly hi: number;
  readonly isSlash: boolean;
  readonly isDot: boolean;
  readonly witness: string;
}

const pickWitnessChar = (lo: number, hi: number): string => {
  if (inRange(SLASH, lo, hi)) return "/";
  if (inRange(DOT, lo, hi)) return ".";
  if (lo <= 0x7a && hi >= 0x61) {
    return String.fromCodePoint(Math.max(lo, 0x61));
  }
  if (lo <= 0x39 && hi >= 0x30) {
    return String.fromCodePoint(Math.max(lo, 0x30));
  }
  if (lo <= 0x5a && hi >= 0x41) {
    return String.fromCodePoint(Math.max(lo, 0x41));
  }
  if (inRange(0x5f, lo, hi)) return "_";
  if (inRange(0x2d, lo, hi)) return "-";
  return String.fromCodePoint(Math.max(lo, 0x21));
};

const collectSplits = (atom: FilterAtom, splits: Set<number>): void => {
  if (atom.kind === "lit") {
    splits.add(atom.code);
    if (atom.code < 0x10_ffff) splits.add(atom.code + 1);
  } else if (atom.kind === "class") {
    for (const r of atom.ranges) {
      splits.add(r.lo);
      if (r.hi < 0x10_ffff) splits.add(r.hi + 1);
    }
  } else if (atom.kind === "quant") {
    collectSplits(atom.inner, splits);
  }
};

const buildMinterms = (
  patterns: ReadonlyArray<CompiledGithubFilter>
): ReadonlyArray<Minterm> => {
  const splits = new Set<number>([0, SLASH, SLASH + 1, DOT, DOT + 1]);
  for (const p of patterns) {
    for (const a of p.atoms) collectSplits(a, splits);
  }
  const sorted = Arr.sort([...splits], Order.Number);
  const out: Array<Minterm> = [];
  for (let i = 0; i < sorted.length; i += 1) {
    const lo = sorted[i] ?? 0;
    const next = sorted[i + 1];
    const hi = next === undefined ? 0x10_ffff : next - 1;
    if (lo <= hi) {
      out.push({
        lo,
        hi,
        isSlash: lo === SLASH && hi === SLASH,
        isDot: lo === DOT && hi === DOT,
        witness: pickWitnessChar(lo, hi),
      });
    }
  }
  return out;
};

interface NfaEdge {
  readonly to: number;
  readonly noLeadingDot: boolean;
  readonly match: (mt: Minterm) => boolean;
}

interface Nfa {
  readonly start: number;
  readonly accept: number;
  readonly eps: ReadonlyArray<ReadonlyArray<number>>;
  readonly trans: ReadonlyArray<ReadonlyArray<NfaEdge>>;
  readonly matchAllExplicit: boolean;
}

const matchesAtomCode = (atom: FilterAtom, code: number): boolean => {
  if (atom.kind === "lit") return atom.code === code;
  if (atom.kind === "class") {
    return Arr.some(atom.ranges, (r) => inRange(code, r.lo, r.hi));
  }
  return false;
};

const compileNfa = (pattern: CompiledGithubFilter): Nfa => {
  const eps: Array<Array<number>> = [];
  const trans: Array<Array<NfaEdge>> = [];
  const addState = (): number => {
    const id = eps.length;
    eps.push([]);
    trans.push([]);
    return id;
  };
  const addEps = (from: number, to: number) => {
    eps[from]?.push(to);
  };
  const addTrans = (
    from: number,
    to: number,
    noLeadingDot: boolean,
    match: (mt: Minterm) => boolean
  ) => {
    trans[from]?.push({ to, noLeadingDot, match });
  };
  const emit = (atom: FilterAtom, from: number, to: number): void => {
    if (atom.kind === "lit") {
      addTrans(
        from,
        to,
        false,
        (mt) => mt.lo === atom.code && mt.hi === atom.code
      );
      return;
    }
    if (atom.kind === "class") {
      addTrans(from, to, false, (mt) => matchesAtomCode(atom, mt.lo));
      return;
    }
    if (atom.kind === "quant") {
      if (atom.op === "?") {
        addEps(from, to);
        emit(atom.inner, from, to);
      } else {
        const mid = addState();
        emit(atom.inner, from, mid);
        addEps(mid, from);
        addEps(mid, to);
      }
      return;
    }
    if (atom.kind === "star") {
      addEps(from, to);
      addTrans(from, from, true, (mt) => !mt.isSlash);
      return;
    }
    if (atom.kind === "globstar") {
      addEps(from, to);
      addTrans(from, from, !pattern.matchAllExplicit, () => true);
      return;
    }
    if (atom.kind === "globstarSlash") {
      addEps(from, to);
      const dir = addState();
      addTrans(from, dir, true, (mt) => !mt.isSlash);
      addTrans(dir, dir, true, () => true);
      addTrans(dir, to, false, (mt) => mt.isSlash);
      return;
    }
    if (atom.kind === "slashGlobstar") {
      const inside = addState();
      addTrans(from, inside, false, (mt) => mt.isSlash);
      addTrans(inside, to, true, () => true);
      addTrans(to, to, true, () => true);
      return;
    }
    const afterFirst = addState();
    addTrans(from, afterFirst, false, (mt) => mt.isSlash);
    addEps(afterFirst, to);
    const dir = addState();
    addTrans(afterFirst, dir, true, (mt) => !mt.isSlash);
    addTrans(dir, dir, true, () => true);
    addTrans(dir, to, false, (mt) => mt.isSlash);
  };
  const start = addState();
  let cur = start;
  for (const atom of pattern.atoms) {
    const next = addState();
    emit(atom, cur, next);
    cur = next;
  }
  return {
    start,
    accept: cur,
    eps,
    trans,
    matchAllExplicit: pattern.matchAllExplicit,
  };
};

const epsilonClosure = (
  nfa: Nfa,
  seeds: ReadonlyArray<number>
): Array<number> => {
  const seen = new Set<number>(seeds);
  const stack = [...seeds];
  while (stack.length > 0) {
    const s = stack.pop();
    if (s === undefined) break;
    for (const next of nfa.eps[s] ?? []) {
      if (!seen.has(next)) {
        seen.add(next);
        stack.push(next);
      }
    }
  }
  return Arr.sort([...seen], Order.Number);
};

const stepNfa = (
  nfa: Nfa,
  active: ReadonlyArray<number>,
  mt: Minterm,
  atSegStart: boolean,
  dotMatchesWildcard: boolean
): Array<number> => {
  const nextSeeds: Array<number> = [];
  const blockDot =
    !dotMatchesWildcard && !nfa.matchAllExplicit && atSegStart && mt.isDot;
  for (const s of active) {
    for (const e of nfa.trans[s] ?? []) {
      if (e.noLeadingDot && blockDot) continue;
      if (e.match(mt)) nextSeeds.push(e.to);
    }
  }
  return epsilonClosure(nfa, nextSeeds);
};

export const matchesGithubFilterPattern = (input: {
  readonly pattern: CompiledGithubFilter;
  readonly value: string;
  readonly dotMatchesWildcard: boolean;
}): boolean => {
  const nfa = compileNfa(input.pattern);
  let active = epsilonClosure(nfa, [nfa.start]);
  let atSegStart = true;
  for (const ch of input.value) {
    const code = codePoint0(ch);
    if (code === undefined) return false;
    const mt: Minterm = {
      lo: code,
      hi: code,
      isSlash: code === SLASH,
      isDot: code === DOT,
      witness: ch,
    };
    active = stepNfa(nfa, active, mt, atSegStart, input.dotMatchesWildcard);
    if (active.length === 0) return false;
    atSegStart = mt.isSlash;
  }
  return Arr.contains(active, nfa.accept);
};

export const matchesGithubFilterList = (input: {
  readonly mode: "include" | "ignore";
  readonly patterns: ReadonlyArray<CompiledGithubFilter>;
  readonly value: string;
  readonly dotMatchesWildcard: boolean;
}): boolean => {
  if (input.mode === "ignore") {
    return !Arr.some(input.patterns, (p) =>
      matchesGithubFilterPattern({
        pattern: p,
        value: input.value,
        dotMatchesWildcard: input.dotMatchesWildcard,
      })
    );
  }
  let matched = false;
  for (const p of input.patterns) {
    if (
      matchesGithubFilterPattern({
        pattern: p,
        value: input.value,
        dotMatchesWildcard: input.dotMatchesWildcard,
      })
    ) {
      matched = !p.negated;
    }
  }
  return matched;
};

type PathValidity = "start" | "afterSlash" | "dot1" | "dot2" | "normal";

const nextPathValidity = (
  cur: PathValidity,
  mt: Minterm
): PathValidity | undefined => {
  if (mt.isSlash) {
    return cur === "normal" ? "afterSlash" : undefined;
  }
  if (cur === "start" || cur === "afterSlash") {
    return mt.isDot ? "dot1" : "normal";
  }
  if (cur === "dot1") {
    return mt.isDot ? "dot2" : "normal";
  }
  return "normal";
};

type CoverageSingleResult =
  | { readonly status: "covered" }
  | { readonly status: "uncovered"; readonly witness: string }
  | { readonly status: "undecidable" };

const checkCoverageSingle = (input: {
  readonly declared: CompiledGithubFilter;
  readonly mode: "include" | "ignore";
  readonly patterns: ReadonlyArray<CompiledGithubFilter>;
  readonly dotMatchesWildcard: boolean;
}): CoverageSingleResult => {
  const minterms = buildMinterms([input.declared, ...input.patterns]);
  const dNfa = compileNfa(input.declared);
  const wNfas = Arr.map(input.patterns, compileNfa);
  const acceptedBy = (
    states: ReadonlyArray<ReadonlyArray<number>>
  ): boolean => {
    if (input.mode === "ignore") {
      for (let i = 0; i < wNfas.length; i += 1) {
        const nfa = wNfas[i];
        const st = states[i];
        if (
          nfa !== undefined &&
          st !== undefined &&
          Arr.contains(st, nfa.accept)
        ) {
          return false;
        }
      }
      return true;
    }
    let matched = false;
    for (let i = 0; i < wNfas.length; i += 1) {
      const nfa = wNfas[i];
      const st = states[i];
      const pat = input.patterns[i];
      if (
        nfa !== undefined &&
        st !== undefined &&
        pat !== undefined &&
        Arr.contains(st, nfa.accept)
      ) {
        matched = !pat.negated;
      }
    }
    return matched;
  };
  interface Node {
    readonly d: ReadonlyArray<number>;
    readonly w: ReadonlyArray<ReadonlyArray<number>>;
    readonly validity: PathValidity;
    readonly parent: number;
    readonly ch: string;
  }
  const keyOf = (
    d: ReadonlyArray<number>,
    w: ReadonlyArray<ReadonlyArray<number>>,
    v: PathValidity
  ): string =>
    `${v}|${Arr.join(Arr.map(d, String), ",")}|${Arr.join(
      Arr.map(w, (s) => Arr.join(Arr.map(s, String), ",")),
      ";"
    )}`;
  const reconstruct = (nodes: ReadonlyArray<Node>, idx: number): string => {
    const chars: Array<string> = [];
    let cur = idx;
    while (cur > 0) {
      const n = nodes[cur];
      if (n === undefined) break;
      chars.push(n.ch);
      cur = n.parent;
    }
    return Arr.join(Arr.reverse(chars), "");
  };
  const dInit = epsilonClosure(dNfa, [dNfa.start]);
  const wInit = Arr.map(wNfas, (nfa) => epsilonClosure(nfa, [nfa.start]));
  const nodes: Array<Node> = [
    { d: dInit, w: wInit, validity: "start", parent: -1, ch: "" },
  ];
  const seen = new Set<string>([keyOf(dInit, wInit, "start")]);
  let head = 0;
  let steps = 0;
  while (head < nodes.length) {
    if (steps >= MAX_AUTOMATON_STEPS || nodes.length > MAX_AUTOMATON_STATES) {
      return { status: "undecidable" };
    }
    const cur = nodes[head];
    if (cur === undefined) break;
    if (
      cur.validity === "normal" &&
      Arr.contains(cur.d, dNfa.accept) &&
      !acceptedBy(cur.w)
    ) {
      return { status: "uncovered", witness: reconstruct(nodes, head) };
    }
    const atSegStart =
      cur.validity === "start" || cur.validity === "afterSlash";
    for (const mt of minterms) {
      steps += 1;
      if (steps > MAX_AUTOMATON_STEPS) return { status: "undecidable" };
      const nv = nextPathValidity(cur.validity, mt);
      if (nv === undefined) continue;
      const nd = stepNfa(dNfa, cur.d, mt, atSegStart, input.dotMatchesWildcard);
      if (nd.length === 0) continue;
      const nw = Arr.map(wNfas, (nfa, i) =>
        stepNfa(nfa, cur.w[i] ?? [], mt, atSegStart, input.dotMatchesWildcard)
      );
      const k = keyOf(nd, nw, nv);
      if (seen.has(k)) continue;
      seen.add(k);
      if (nodes.length >= MAX_AUTOMATON_STATES) {
        return { status: "undecidable" };
      }
      nodes.push({ d: nd, w: nw, validity: nv, parent: head, ch: mt.witness });
    }
    head += 1;
  }
  return { status: "covered" };
};

export type PatternCoverageResult =
  | { readonly status: "covered" }
  | { readonly status: "uncovered"; readonly witness: string }
  | { readonly status: "undocumented-dotfile"; readonly witness: string }
  | { readonly status: "undecidable" };

export const decidePatternCoverage = (input: {
  readonly declared: CompiledGithubFilter;
  readonly mode: "include" | "ignore";
  readonly patterns: ReadonlyArray<CompiledGithubFilter>;
}): PatternCoverageResult => {
  const withDot = checkCoverageSingle({
    ...input,
    dotMatchesWildcard: true,
  });
  const withoutDot = checkCoverageSingle({
    ...input,
    dotMatchesWildcard: false,
  });
  if (withDot.status === "undecidable" || withoutDot.status === "undecidable") {
    return { status: "undecidable" };
  }
  if (withDot.status === "covered" && withoutDot.status === "covered") {
    return { status: "covered" };
  }
  if (withDot.status === "uncovered" && withoutDot.status === "uncovered") {
    return { status: "uncovered", witness: withDot.witness };
  }
  let witness = "";
  if (withDot.status === "uncovered") {
    witness = withDot.witness;
  } else if (withoutDot.status === "uncovered") {
    witness = withoutDot.witness;
  }
  return { status: "undocumented-dotfile", witness };
};

type JsonRecord = Readonly<Record<string, S.Json>>;
const isRec = (v: unknown): v is JsonRecord =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const at = (obj: unknown, key: string): S.Json | undefined =>
  isRec(obj) && Rec.has(obj, key) ? obj[key] : undefined;

const asStringList = (
  val: S.Json | undefined
): Result.Result<ReadonlyArray<string> | undefined, string> => {
  if (val === undefined || val === null) return Result.succeed(undefined);
  if (typeof val === "string") return Result.succeed([val]);
  if (!Arr.isArray(val)) return Result.fail("Expected string or string list");
  const out: Array<string> = [];
  for (const item of val) {
    if (typeof item !== "string") {
      return Result.fail("Filter list entries must be strings");
    }
    out.push(item);
  }
  return Result.succeed(out);
};

const extractEventConfig = (
  doc: JsonRecord,
  event: WorkflowFilterEvent
): { readonly present: boolean; readonly config: S.Json | undefined } => {
  const on = at(doc, "on");
  if (typeof on === "string") {
    return { present: on === event, config: undefined };
  }
  if (Arr.isArray(on)) {
    return {
      present: Arr.some(on, (e) => e === event),
      config: undefined,
    };
  }
  if (isRec(on) && Rec.has(on as Rec.ReadonlyRecord<string, S.Json>, event)) {
    return { present: true, config: on[event] };
  }
  return { present: false, config: undefined };
};

const THIRD_PARTY_FILTER_ACTION_RE =
  /(?:dorny\/paths-filter|tj-actions\/changed-files|jitterbit\/get-changed-files|gh-action-get-changed-files|file-changes-action|get-diff-action|paths?-filter|changed?-files)/iu;
const STEP_OUTPUT_IF_RE = /\bsteps\.[A-Za-z0-9_-]+\.outputs\./u;

const alwaysRunsCondition = (cond: string): boolean => {
  const trimmed = Str.trim(cond);
  const inner = /^\$\{\{([\s\S]*)\}\}$/u.exec(trimmed)?.[1] ?? trimmed;
  return /^(?:true|always\(\))$/iu.test(Str.trim(inner));
};

const evaluateFilterList = (input: {
  readonly eventConfig: S.Json | undefined;
  readonly includeKey: "paths" | "branches" | "tags";
  readonly ignoreKey: "paths-ignore" | "branches-ignore" | "tags-ignore";
  readonly kind: "path" | "ref";
  readonly target: string;
  readonly pushFinding: (f: WorkflowAssetFinding) => void;
  readonly workflowPath: string;
}):
  | {
      readonly ok: true;
      readonly mode: "include" | "ignore";
      readonly patterns: ReadonlyArray<CompiledGithubFilter>;
    }
  | { readonly ok: false }
  | { readonly ok: true; readonly none: true } => {
  const incRaw = asStringList(at(input.eventConfig, input.includeKey));
  const ignRaw = asStringList(at(input.eventConfig, input.ignoreKey));
  if (Result.isFailure(incRaw)) {
    input.pushFinding({
      code: "invalid-filter-pattern",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `${input.includeKey}: ${incRaw.failure}`,
    });
    return { ok: false };
  }
  if (Result.isFailure(ignRaw)) {
    input.pushFinding({
      code: "invalid-filter-pattern",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `${input.ignoreKey}: ${ignRaw.failure}`,
    });
    return { ok: false };
  }
  const inc = incRaw.success;
  const ign = ignRaw.success;
  if (inc !== undefined && ign !== undefined) {
    input.pushFinding({
      code: "mutually-exclusive-filter",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `Cannot specify both '${input.includeKey}' and '${input.ignoreKey}' on the same event`,
    });
    return { ok: false };
  }
  if (inc === undefined && ign === undefined) {
    return { ok: true, none: true };
  }
  const mode: "include" | "ignore" = inc !== undefined ? "include" : "ignore";
  const rawList = inc ?? ign ?? [];
  if (rawList.length === 0) {
    input.pushFinding({
      code: "invalid-filter-pattern",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `${inc !== undefined ? input.includeKey : input.ignoreKey} must not be empty`,
    });
    return { ok: false };
  }
  if (rawList.length > MAX_FILTER_PATTERNS) {
    input.pushFinding({
      code: "invalid-filter-pattern",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `${inc !== undefined ? input.includeKey : input.ignoreKey} exceeds max ${String(MAX_FILTER_PATTERNS)} patterns`,
    });
    return { ok: false };
  }
  const compiled: Array<CompiledGithubFilter> = [];
  for (const raw of rawList) {
    const c = compileGithubFilterPattern({ pattern: raw, kind: input.kind });
    if (Result.isFailure(c)) {
      input.pushFinding({
        code: "invalid-filter-pattern",
        surface: "workflow-path",
        target: input.target,
        source: input.workflowPath,
        actual: raw,
        message: c.failure,
      });
      return { ok: false };
    }
    if (mode === "ignore" && c.success.negated) {
      input.pushFinding({
        code: "invalid-filter-pattern",
        surface: "workflow-path",
        target: input.target,
        source: input.workflowPath,
        actual: raw,
        message: `Negation pattern '${raw}' is not documented in '${input.ignoreKey}'`,
      });
      return { ok: false };
    }
    compiled.push(c.success);
  }
  if (mode === "include" && Arr.every(compiled, (p) => p.negated)) {
    input.pushFinding({
      code: "invalid-filter-pattern",
      surface: "workflow-path",
      target: input.target,
      source: input.workflowPath,
      message: `'${input.includeKey}' with '!' patterns must include at least one positive pattern`,
    });
    return { ok: false };
  }
  return { ok: true, mode, patterns: compiled };
};

const evaluateWorkflowRules = (input: {
  readonly rules: ReadonlyArray<WorkflowPathRule>;
  readonly workflows: ReadonlyArray<SourceTextFile>;
  readonly violations: Array<WorkflowAssetFinding>;
  readonly unchecked: Array<UncheckedNote>;
  readonly checkedItems: Array<string>;
}): { readonly workflowsChecked: number; readonly jobsChecked: number } => {
  const wfMap = new Map<string, string | null>();
  for (const wf of input.workflows) {
    if (wfMap.has(wf.path)) {
      input.violations.push({
        code: "duplicate-declaration",
        surface: "workflow-path",
        target: wf.path,
        message: `Duplicate workflow file entry: ${wf.path}`,
      });
      continue;
    }
    if (wf.content !== null && wf.content.length > MAX_SOURCE_CHARS) {
      input.violations.push({
        code: "unread-source",
        surface: "workflow-path",
        target: wf.path,
        message: `Workflow file ${wf.path} exceeds max ${String(MAX_SOURCE_CHARS)} characters`,
      });
      wfMap.set(wf.path, null);
      continue;
    }
    wfMap.set(wf.path, wf.content);
  }
  const seenRuleIds = new Set<string>();
  const parsedCache = new Map<
    string,
    JsonRecord | "invalid" | "unread" | "missing"
  >();
  const checkedJobs = new Set<string>();
  const getWorkflow = (
    path: string
  ): JsonRecord | "invalid" | "unread" | "missing" => {
    const cached = parsedCache.get(path);
    if (cached !== undefined) return cached;
    if (!wfMap.has(path)) {
      parsedCache.set(path, "missing");
      return "missing";
    }
    const content = wfMap.get(path) ?? null;
    if (content === null) {
      parsedCache.set(path, "unread");
      return "unread";
    }
    const parsed = parseWorkflowYaml(content);
    if (Result.isFailure(parsed) || !isRec(parsed.success)) {
      parsedCache.set(path, "invalid");
      return "invalid";
    }
    parsedCache.set(path, parsed.success);
    return parsed.success;
  };
  for (const rule of input.rules) {
    if (seenRuleIds.has(rule.ruleId)) {
      input.violations.push({
        code: "duplicate-declaration",
        surface: "workflow-path",
        target: rule.ruleId,
        message: `Duplicate workflow ruleId: ${rule.ruleId}`,
      });
      continue;
    }
    seenRuleIds.add(rule.ruleId);
    input.checkedItems.push(`workflow-rule:${rule.ruleId}`);
    const pushFinding = (f: WorkflowAssetFinding) => {
      input.violations.push(f);
    };
    const wf = getWorkflow(rule.workflowPath);
    if (wf === "missing") {
      pushFinding({
        code: "workflow-missing",
        surface: "workflow-path",
        target: rule.ruleId,
        source: rule.workflowPath,
        message: `Workflow file ${rule.workflowPath} was not provided`,
      });
      continue;
    }
    if (wf === "unread") {
      pushFinding({
        code: "unread-source",
        surface: "workflow-path",
        target: rule.ruleId,
        source: rule.workflowPath,
        message: `Workflow file ${rule.workflowPath} could not be read`,
      });
      continue;
    }
    if (wf === "invalid") {
      pushFinding({
        code: "workflow-invalid-yaml",
        surface: "workflow-path",
        target: rule.ruleId,
        source: rule.workflowPath,
        message: `Workflow file ${rule.workflowPath} failed strict YAML parsing`,
      });
      continue;
    }
    let maySkip = false;
    const ev = extractEventConfig(wf, rule.event);
    if (!ev.present) {
      pushFinding({
        code: "event-not-triggered",
        surface: "workflow-path",
        target: rule.ruleId,
        source: rule.workflowPath,
        expected: rule.event,
        actual: "absent",
        message: `Workflow ${rule.workflowPath} does not trigger on '${rule.event}'`,
      });
      maySkip = true;
    } else {
      const supportsPaths =
        rule.event === "push" ||
        rule.event === "pull_request" ||
        rule.event === "pull_request_target";
      const hasPathsKey =
        at(ev.config, "paths") !== undefined ||
        at(ev.config, "paths-ignore") !== undefined;
      if (!supportsPaths && hasPathsKey) {
        pushFinding({
          code: "unsupported-event-filter",
          surface: "workflow-path",
          target: rule.ruleId,
          source: rule.workflowPath,
          message: `Event '${rule.event}' does not support paths/paths-ignore filters`,
        });
        maySkip = true;
      }
      if (rule.event === "push") {
        const hasBranchFilter =
          at(ev.config, "branches") !== undefined ||
          at(ev.config, "branches-ignore") !== undefined;
        const hasTagFilter =
          at(ev.config, "tags") !== undefined ||
          at(ev.config, "tags-ignore") !== undefined;
        if (rule.isTagPush === true && hasBranchFilter && !hasTagFilter) {
          pushFinding({
            code: "event-not-triggered",
            surface: "workflow-path",
            target: rule.ruleId,
            source: rule.workflowPath,
            message:
              "Push defines only branches/branches-ignore and does not run for tag pushes",
          });
          maySkip = true;
        }
        if (rule.isTagPush !== true && hasTagFilter && !hasBranchFilter) {
          pushFinding({
            code: "event-not-triggered",
            surface: "workflow-path",
            target: rule.ruleId,
            source: rule.workflowPath,
            message:
              "Push defines only tags/tags-ignore and does not run for branch pushes",
          });
          maySkip = true;
        }
        if (rule.isTagPush === true && hasPathsKey) {
          input.unchecked.push({
            scope: "github-tag-push-paths",
            target: rule.ruleId,
            reason:
              "GitHub does not evaluate paths/paths-ignore filters for pushes of tags",
          });
        }
      }
      const supportsBranches =
        rule.event === "push" ||
        rule.event === "pull_request" ||
        rule.event === "pull_request_target" ||
        rule.event === "merge_group" ||
        rule.event === "workflow_run";
      if (supportsBranches && rule.isTagPush !== true) {
        const br = evaluateFilterList({
          eventConfig: ev.config,
          includeKey: "branches",
          ignoreKey: "branches-ignore",
          kind: "ref",
          target: rule.ruleId,
          pushFinding,
          workflowPath: rule.workflowPath,
        });
        if (!br.ok) {
          maySkip = true;
        } else if (!("none" in br)) {
          if (rule.targetBranch !== undefined) {
            const matched = matchesGithubFilterList({
              mode: br.mode,
              patterns: br.patterns,
              value: rule.targetBranch,
              dotMatchesWildcard: true,
            });
            if (!matched) {
              pushFinding({
                code: "branch-filter-skips",
                surface: "workflow-path",
                target: rule.ruleId,
                source: rule.workflowPath,
                witness: rule.targetBranch,
                message: `Branch filter skips target branch '${rule.targetBranch}'`,
              });
              maySkip = true;
            }
          } else {
            input.unchecked.push({
              scope: "branch-filter",
              target: rule.ruleId,
              reason:
                "Workflow defines branches/branches-ignore filter and rule declares no targetBranch",
            });
            if (rule.requiredCheck === true) {
              maySkip = true;
            }
          }
        }
      }
      if (rule.event === "push" && rule.isTagPush === true) {
        evaluateFilterList({
          eventConfig: ev.config,
          includeKey: "tags",
          ignoreKey: "tags-ignore",
          kind: "ref",
          target: rule.ruleId,
          pushFinding,
          workflowPath: rule.workflowPath,
        });
      }
      if (supportsPaths && rule.isTagPush !== true) {
        const pf = evaluateFilterList({
          eventConfig: ev.config,
          includeKey: "paths",
          ignoreKey: "paths-ignore",
          kind: "path",
          target: rule.ruleId,
          pushFinding,
          workflowPath: rule.workflowPath,
        });
        const declared = compileGithubFilterPattern({
          pattern: rule.pathPattern,
          kind: "path",
        });
        if (Result.isFailure(declared)) {
          pushFinding({
            code: "invalid-filter-pattern",
            surface: "workflow-path",
            target: rule.ruleId,
            actual: rule.pathPattern,
            message: `Declared pathPattern invalid: ${declared.failure}`,
          });
          maySkip = true;
        } else if (!pf.ok) {
          maySkip = true;
        } else if (!("none" in pf)) {
          const env = rule.environment ?? "github-com";
          const limit =
            env === "ghes-legacy"
              ? GITHUB_DIFF_FILE_LIMIT_GHES_LEGACY
              : GITHUB_DIFF_FILE_LIMIT_COM;
          if (rule.maxChangedFiles !== undefined) {
            if (rule.maxChangedFiles > limit) {
              pushFinding({
                code: "diff-file-limit-exceeded",
                surface: "workflow-path",
                target: rule.ruleId,
                source: rule.workflowPath,
                expected: `<= ${String(limit)}`,
                actual: String(rule.maxChangedFiles),
                message: `Changed file count ${String(rule.maxChangedFiles)} exceeds GitHub ${env} diff filter limit (${String(limit)}); workflow will not run if matched files fall outside the first ${String(limit)}`,
              });
              maySkip = true;
            }
          } else {
            input.unchecked.push({
              scope: "github-diff-limit",
              target: rule.ruleId,
              reason: `GitHub stops matching paths beyond ${String(limit)} changed files (${env}); pushes over ${String(GITHUB_PUSH_COMMIT_LIMIT)} commits or diff timeouts bypass filters and always run`,
            });
          }
          const cov = decidePatternCoverage({
            declared: declared.success,
            mode: pf.mode,
            patterns: pf.patterns,
          });
          if (cov.status === "uncovered") {
            pushFinding({
              code: "path-not-covered",
              surface: "workflow-path",
              target: rule.ruleId,
              source: rule.workflowPath,
              witness: cov.witness,
              expected: rule.pathPattern,
              message: `Path '${cov.witness}' matches declared '${rule.pathPattern}' but does not trigger ${rule.workflowPath}`,
            });
            maySkip = true;
          } else if (cov.status === "undocumented-dotfile") {
            pushFinding({
              code: "undocumented-dotfile-behavior",
              surface: "workflow-path",
              target: rule.ruleId,
              source: rule.workflowPath,
              witness: cov.witness,
              message: `Coverage depends on undocumented wildcard dotfile matching for '${cov.witness}'`,
            });
            maySkip = true;
          } else if (cov.status === "undecidable") {
            pushFinding({
              code: "undecidable-pattern-coverage",
              surface: "workflow-path",
              target: rule.ruleId,
              source: rule.workflowPath,
              message: `Pattern coverage exceeded deterministic automaton budget (${String(MAX_AUTOMATON_STATES)} states / ${String(MAX_AUTOMATON_STEPS)} steps)`,
            });
            maySkip = true;
          }
        }
      }
    }
    const jobs = at(wf, "jobs");
    const targetJob = isRec(jobs) ? at(jobs, rule.requiredJob) : undefined;
    if (!isRec(jobs) || targetJob === undefined) {
      pushFinding({
        code: "required-job-missing",
        surface: "workflow-job",
        target: `${rule.ruleId}:${rule.requiredJob}`,
        source: rule.workflowPath,
        message: `Required job '${rule.requiredJob}' is missing from ${rule.workflowPath}`,
      });
      maySkip = true;
    } else {
      const visited = new Set<string>();
      const inStack = new Set<string>();
      const walkJob = (jobId: string): boolean => {
        if (inStack.has(jobId)) {
          pushFinding({
            code: "job-needs-missing",
            surface: "workflow-job",
            target: `${rule.ruleId}:${jobId}`,
            source: rule.workflowPath,
            message: `Cyclic job 'needs' dependency involving '${jobId}'`,
          });
          return true;
        }
        if (visited.has(jobId)) return false;
        inStack.add(jobId);
        visited.add(jobId);
        checkedJobs.add(`${rule.workflowPath}#${jobId}`);
        const job = at(jobs, jobId);
        if (!isRec(job)) {
          pushFinding({
            code: "job-needs-missing",
            surface: "workflow-job",
            target: `${rule.ruleId}:${jobId}`,
            source: rule.workflowPath,
            message: `Job '${jobId}' referenced via 'needs' does not exist in ${rule.workflowPath}`,
          });
          inStack.delete(jobId);
          return true;
        }
        let jobMaySkip = false;
        const uses = at(job, "uses");
        if (typeof uses === "string") {
          pushFinding({
            code: "reusable-workflow-unfollowed",
            surface: "workflow-job",
            target: `${rule.ruleId}:${jobId}`,
            source: rule.workflowPath,
            actual: uses,
            message: `Job '${jobId}' calls reusable workflow '${uses}' which cannot be followed here`,
          });
          input.unchecked.push({
            scope: "reusable-workflow",
            target: `${rule.ruleId}:${jobId}`,
            reason: `Reusable workflow '${uses}' internals were not inspected`,
          });
          jobMaySkip = true;
        }
        const jobIf = at(job, "if");
        const jobAlways =
          typeof jobIf === "string" && alwaysRunsCondition(jobIf);
        if (jobIf !== undefined && jobIf !== null) {
          const condStr =
            typeof jobIf === "string" ? jobIf : canonicalJson(jobIf);
          if (conditionRefused(condStr)) {
            pushFinding({
              code: "job-condition-skips",
              surface: "workflow-job",
              target: `${rule.ruleId}:${jobId}`,
              source: rule.workflowPath,
              actual: condStr,
              message: `Job '${jobId}' has an if-condition that always skips or cannot be evaluated: ${condStr}`,
            });
            jobMaySkip = true;
          } else if (!jobAlways) {
            pushFinding({
              code: "unfollowable-job-condition",
              surface: "workflow-job",
              target: `${rule.ruleId}:${jobId}`,
              source: rule.workflowPath,
              actual: condStr,
              message: `Job '${jobId}' has dynamic if-condition '${condStr}' that may skip execution`,
            });
            input.unchecked.push({
              scope: "job-if-condition",
              target: `${rule.ruleId}:${jobId}`,
              reason: `Dynamic job condition '${condStr}' cannot be statically proven true`,
            });
            if (STEP_OUTPUT_IF_RE.test(condStr)) {
              pushFinding({
                code: "third-party-path-filter",
                surface: "workflow-job",
                target: `${rule.ruleId}:${jobId}`,
                source: rule.workflowPath,
                actual: condStr,
                message: `Job '${jobId}' gates execution on step output '${condStr}'`,
              });
            }
            jobMaySkip = true;
          }
        }
        const steps = at(job, "steps");
        if (Arr.isArray(steps)) {
          for (const step of steps) {
            const stepUses = at(step, "uses");
            if (
              typeof stepUses === "string" &&
              THIRD_PARTY_FILTER_ACTION_RE.test(stepUses)
            ) {
              pushFinding({
                code: "third-party-path-filter",
                surface: "workflow-job",
                target: `${rule.ruleId}:${jobId}`,
                source: rule.workflowPath,
                actual: stepUses,
                message: `Job '${jobId}' uses third-party path filter action '${stepUses}'`,
              });
              input.unchecked.push({
                scope: "third-party-path-filter",
                target: `${rule.ruleId}:${jobId}`,
                reason: `Third-party path filter '${stepUses}' cannot be statically verified`,
              });
              jobMaySkip = true;
            }
            const stepIf = at(step, "if");
            if (typeof stepIf === "string" && STEP_OUTPUT_IF_RE.test(stepIf)) {
              pushFinding({
                code: "third-party-path-filter",
                surface: "workflow-job",
                target: `${rule.ruleId}:${jobId}`,
                source: rule.workflowPath,
                actual: stepIf,
                message: `Job '${jobId}' has step gated by step output '${stepIf}'`,
              });
              input.unchecked.push({
                scope: "step-output-filter",
                target: `${rule.ruleId}:${jobId}`,
                reason: `Step condition '${stepIf}' depends on runtime step outputs`,
              });
              jobMaySkip = true;
            }
          }
        }
        const needs = at(job, "needs");
        let needList: ReadonlyArray<string> = [];
        if (typeof needs === "string") {
          needList = [needs];
        } else if (Arr.isArray(needs)) {
          needList = Arr.filter(
            needs,
            (n): n is string => typeof n === "string"
          );
        }
        for (const dep of needList) {
          const depMaySkip = walkJob(dep);
          if (depMaySkip && !jobAlways) {
            jobMaySkip = true;
          }
        }
        inStack.delete(jobId);
        return jobMaySkip;
      };
      if (walkJob(rule.requiredJob)) {
        maySkip = true;
      }
    }
    if (rule.requiredCheck === true && maySkip) {
      pushFinding({
        code: "required-check-skipped",
        surface: "workflow-job",
        target: `${rule.ruleId}:${rule.requiredJob}`,
        source: rule.workflowPath,
        message: `Required check '${rule.requiredJob}' in ${rule.workflowPath} can remain skipped/pending`,
      });
    }
  }
  return {
    workflowsChecked: parsedCache.size,
    jobsChecked: checkedJobs.size,
  };
};

const evaluateAssets = (input: {
  readonly declared: ReadonlyArray<AssetManifestEntry>;
  readonly observed: ReadonlyArray<AssetManifestEntry>;
  readonly violations: Array<WorkflowAssetFinding>;
  readonly checkedItems: Array<string>;
}): void => {
  const declMap = new Map<string, AssetManifestEntry>();
  for (const a of input.declared) {
    if (declMap.has(a.path)) {
      input.violations.push({
        code: "duplicate-declaration",
        surface: "asset",
        target: a.path,
        message: `Duplicate declared asset path: ${a.path}`,
      });
      continue;
    }
    declMap.set(a.path, a);
    input.checkedItems.push(`asset:${a.path}`);
  }
  const obsMap = new Map<string, AssetManifestEntry>();
  for (const a of input.observed) {
    if (obsMap.has(a.path)) {
      input.violations.push({
        code: "duplicate-declaration",
        surface: "asset",
        target: a.path,
        message: `Duplicate observed asset path: ${a.path}`,
      });
      continue;
    }
    obsMap.set(a.path, a);
  }
  const missing: Array<AssetManifestEntry> = [];
  for (const [path, dec] of declMap) {
    const obs = obsMap.get(path);
    if (obs === undefined) {
      missing.push(dec);
      continue;
    }
    if (obs.size !== dec.size) {
      input.violations.push({
        code: "asset-size-mismatch",
        surface: "asset",
        target: path,
        expected: String(dec.size),
        actual: String(obs.size),
        message: `Asset ${path} size mismatch`,
      });
    }
    if (obs.digest !== dec.digest) {
      input.violations.push({
        code: "asset-digest-mismatch",
        surface: "asset",
        target: path,
        expected: dec.digest,
        actual: obs.digest,
        message: `Asset ${path} digest mismatch`,
      });
    }
    if (obs.mediaType !== dec.mediaType) {
      input.violations.push({
        code: "asset-media-type-mismatch",
        surface: "asset",
        target: path,
        expected: dec.mediaType,
        actual: obs.mediaType,
        message: `Asset ${path} media type mismatch`,
      });
    }
  }
  const extra: Array<AssetManifestEntry> = [];
  for (const [path, obs] of obsMap) {
    if (!declMap.has(path)) extra.push(obs);
  }
  const usedExtra = new Set<string>();
  for (const m of missing) {
    const rename = Arr.findFirst(
      extra,
      (e) =>
        !usedExtra.has(e.path) && e.digest === m.digest && e.size === m.size
    );
    if (rename._tag === "Some") {
      usedExtra.add(rename.value.path);
      input.violations.push({
        code: "asset-renamed",
        surface: "asset",
        target: m.path,
        expected: m.path,
        actual: rename.value.path,
        message: `Asset '${m.path}' appears renamed to '${rename.value.path}'`,
      });
    } else {
      input.violations.push({
        code: "asset-missing",
        surface: "asset",
        target: m.path,
        expected: m.path,
        actual: "absent",
        message: `Declared asset '${m.path}' is missing`,
      });
    }
  }
  for (const e of extra) {
    if (!usedExtra.has(e.path)) {
      input.violations.push({
        code: "asset-extra",
        surface: "asset",
        target: e.path,
        expected: "absent",
        actual: e.path,
        message: `Undeclared asset '${e.path}' was observed`,
      });
    }
  }
};

type ParsedTsType =
  | { readonly kind: "void" }
  | { readonly kind: "bool" }
  | { readonly kind: "number" }
  | { readonly kind: "bigint" }
  | { readonly kind: "pointer"; readonly optional: boolean }
  | { readonly kind: "opaque"; readonly name: string }
  | { readonly kind: "unsupported"; readonly detail: string };

interface ParsedTsParam {
  readonly name: string;
  readonly type: ParsedTsType;
  readonly optional: boolean;
}

interface ParsedTsFn {
  readonly name: string;
  readonly params: ReadonlyArray<ParsedTsParam>;
  readonly returnType: ParsedTsType;
}

const isAstNode = (node: unknown): node is Record<string, unknown> =>
  typeof node === "object" && node !== null && !Arr.isArray(node);

const isNullishNode = (node: unknown): boolean =>
  isAstNode(node) &&
  (node["type"] === "TSNullKeyword" || node["type"] === "TSUndefinedKeyword");

const parseTsTypeNode = (node: unknown): ParsedTsType => {
  if (!isAstNode(node)) {
    return { kind: "unsupported", detail: "missing type annotation" };
  }
  const t = node["type"];
  if (t === "TSVoidKeyword" || t === "TSUndefinedKeyword") {
    return { kind: "void" };
  }
  if (t === "TSBooleanKeyword") return { kind: "bool" };
  if (t === "TSNumberKeyword") return { kind: "number" };
  if (t === "TSBigIntKeyword") return { kind: "bigint" };
  if (t === "TSUnionType" && Arr.isArray(node["types"])) {
    const members = node["types"];
    const nullable = Arr.some(members, isNullishNode);
    const nonNull = Arr.filter(members, (m) => !isNullishNode(m));
    if (nonNull.length !== 1) {
      return { kind: "unsupported", detail: "complex union type" };
    }
    const inner = parseTsTypeNode(nonNull[0]);
    if (inner.kind === "pointer") {
      return { kind: "pointer", optional: inner.optional || nullable };
    }
    if (inner.kind === "number" && nullable) {
      return { kind: "pointer", optional: true };
    }
    if (inner.kind === "opaque") {
      return { kind: "pointer", optional: nullable };
    }
    return nullable ? { kind: "pointer", optional: true } : inner;
  }
  if (t === "TSTypeReference" && isAstNode(node["typeName"])) {
    const name = node["typeName"]["name"];
    if (name === "Pointer" || name === "Ptr" || name === "Uint8Array") {
      return { kind: "pointer", optional: false };
    }
    if (typeof name === "string") {
      return { kind: "opaque", name };
    }
  }
  return { kind: "unsupported", detail: typeof t === "string" ? t : "unknown" };
};

const TS_PARSE_OPTS: ParserOptions = {
  sourceType: "module",
  plugins: ["typescript"],
  errorRecovery: false,
};

const parseTsDeclarations = (
  source: string
): Result.Result<ReadonlyArray<ParsedTsFn>, string> => {
  const parsed = Result.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (err) =>
      err instanceof Error ? err.message : "TypeScript parse error",
  });
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const fns: Array<ParsedTsFn> = [];
  const visitFn = (node: unknown) => {
    if (!isAstNode(node)) return;
    const t = node["type"];
    if (t !== "TSDeclareFunction" && t !== "FunctionDeclaration") return;
    const id = node["id"];
    if (!isAstNode(id) || typeof id["name"] !== "string") {
      return;
    }
    const params: Array<ParsedTsParam> = [];
    const rawParams = node["params"];
    if (!Arr.isArray(rawParams)) return;
    for (const p of rawParams) {
      if (!isAstNode(p) || p["type"] !== "Identifier") {
        throw new Error(
          `Unsupported parameter pattern in TS function ${id["name"]}`
        );
      }
      const pName = typeof p["name"] === "string" ? p["name"] : "";
      const pOpt = p["optional"] === true;
      const ann = p["typeAnnotation"];
      if (!isAstNode(ann) || !isAstNode(ann["typeAnnotation"])) {
        throw new Error(
          `Missing type annotation on parameter ${pName} of ${id["name"]}`
        );
      }
      const pType = parseTsTypeNode(ann["typeAnnotation"]);
      if (pType.kind === "unsupported") {
        throw new Error(
          `Unsupported type (${pType.detail}) on parameter ${pName} of ${id["name"]}`
        );
      }
      params.push({ name: pName, type: pType, optional: pOpt });
    }
    const retAnn = node["returnType"];
    if (!isAstNode(retAnn) || !isAstNode(retAnn["typeAnnotation"])) {
      throw new Error(
        `Missing return type annotation on TS function ${id["name"]}`
      );
    }
    const returnType = parseTsTypeNode(retAnn["typeAnnotation"]);
    if (returnType.kind === "unsupported") {
      throw new Error(
        `Unsupported return type (${returnType.detail}) on TS function ${id["name"]}`
      );
    }
    fns.push({ name: id["name"], params, returnType });
  };
  const body = parsed.success.program.body;
  const extracted = Result.try({
    try: () => {
      for (const stmt of body) {
        if (
          stmt.type === "ExportNamedDeclaration" &&
          stmt.declaration !== null &&
          stmt.declaration !== undefined
        ) {
          visitFn(stmt.declaration);
        } else {
          visitFn(stmt);
        }
      }
    },
    catch: (err) =>
      err instanceof Error ? err.message : "TypeScript declaration error",
  });
  if (Result.isFailure(extracted)) return Result.fail(extracted.failure);
  return Result.succeed(fns);
};

interface RustToken {
  readonly kind: "ident" | "string" | "punct";
  readonly value: string;
}

const tokenizeRust = (
  source: string
): Result.Result<ReadonlyArray<RustToken>, string> => {
  const out: Array<RustToken> = [];
  let i = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i] ?? "";
    const next = source[i + 1] ?? "";
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === "/" && next === "/") {
      while (i < n && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && next === "*") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          i += 2;
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return Result.fail("Unterminated Rust block comment");
      continue;
    }
    if (ch === '"') {
      i += 1;
      let val = "";
      let closed = false;
      while (i < n) {
        const c = source[i] ?? "";
        if (c === "\\") {
          const esc = source[i + 1];
          if (esc === undefined)
            return Result.fail("Unterminated escape in Rust string");
          val += esc;
          i += 2;
          continue;
        }
        if (c === '"') {
          closed = true;
          i += 1;
          break;
        }
        val += c;
        i += 1;
      }
      if (!closed) return Result.fail("Unterminated Rust string literal");
      out.push({ kind: "string", value: val });
      continue;
    }
    if (ch === "-" && next === ">") {
      out.push({ kind: "punct", value: "->" });
      i += 2;
      continue;
    }
    if (ch === ":" && next === ":") {
      out.push({ kind: "punct", value: "::" });
      i += 2;
      continue;
    }
    if (ch === "'" && /[A-Za-z_]/u.test(next)) {
      let j = i + 2;
      while (j < n && /[A-Za-z0-9_]/u.test(source[j] ?? "")) j += 1;
      out.push({ kind: "punct", value: Str.slice(i, j)(source) });
      i = j;
      continue;
    }
    if (/[A-Za-z_]/u.test(ch)) {
      let j = i + 1;
      while (j < n && /[A-Za-z0-9_]/u.test(source[j] ?? "")) j += 1;
      out.push({ kind: "ident", value: Str.slice(i, j)(source) });
      i = j;
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      let j = i + 1;
      while (j < n && /[A-Za-z0-9_]/u.test(source[j] ?? "")) j += 1;
      out.push({ kind: "ident", value: Str.slice(i, j)(source) });
      i = j;
      continue;
    }
    if (Str.includes(ch)("{}()[],;:<>#=*&!.")) {
      out.push({ kind: "punct", value: ch });
      i += 1;
      continue;
    }
    return Result.fail(`Unexpected character '${ch}' in Rust extern source`);
  }
  return Result.succeed(out);
};

interface ParsedRustFn {
  readonly name: string;
  readonly abi: FfiCallingConvention;
  readonly params: ReadonlyArray<{
    readonly name: string;
    readonly type: FfiTypeSpec;
  }>;
  readonly returnType: FfiTypeSpec;
}

const mapRustAbi = (
  raw: string
): Result.Result<FfiCallingConvention, string> => {
  const norm = Str.toLowerCase(raw);
  if (norm === "c" || norm === "c-unwind") return Result.succeed("c");
  if (norm === "system" || norm === "system-unwind")
    return Result.succeed("system");
  if (norm === "stdcall") return Result.succeed("stdcall");
  if (norm === "fastcall") return Result.succeed("fastcall");
  if (norm === "wasm") return Result.succeed("wasm");
  return Result.fail(`Unsupported Rust extern ABI '${raw}'`);
};

const RUST_PRIMITIVES = new Map<string, FfiTypeSpec>([
  ["bool", { kind: "bool" }],
  ["i8", { kind: "int", width: 8, signedness: "signed" }],
  ["i16", { kind: "int", width: 16, signedness: "signed" }],
  ["i32", { kind: "int", width: 32, signedness: "signed" }],
  ["i64", { kind: "int", width: 64, signedness: "signed" }],
  ["i128", { kind: "int", width: 128, signedness: "signed" }],
  ["u8", { kind: "int", width: 8, signedness: "unsigned" }],
  ["u16", { kind: "int", width: 16, signedness: "unsigned" }],
  ["u32", { kind: "int", width: 32, signedness: "unsigned" }],
  ["u64", { kind: "int", width: 64, signedness: "unsigned" }],
  ["u128", { kind: "int", width: 128, signedness: "unsigned" }],
  ["isize", { kind: "int", width: 64, signedness: "signed", isSize: true }],
  ["usize", { kind: "int", width: 64, signedness: "unsigned", isSize: true }],
  ["f32", { kind: "float", width: 32 }],
  ["f64", { kind: "float", width: 64 }],
  ["c_void", { kind: "void" }],
]);

const renderPointee = (t: FfiTypeSpec): string => {
  if (t.kind === "void") return "void";
  if (t.kind === "bool") return "bool";
  if (t.kind === "int") {
    if (t.isSize === true)
      return t.signedness === "unsigned" ? "usize" : "isize";
    return `${t.signedness === "unsigned" ? "u" : "i"}${String(t.width ?? 32)}`;
  }
  if (t.kind === "float") return `f${String(t.width ?? 64)}`;
  if (t.kind === "opaque") return t.opaqueName ?? "opaque";
  return "ptr";
};

const parseRustExtern = (
  source: string
): Result.Result<ReadonlyArray<ParsedRustFn>, string> => {
  const tokRes = tokenizeRust(source);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const toks = tokRes.success;
  let pos = 0;
  const peek = () => toks[pos];
  const take = () => {
    const t = toks[pos];
    pos += 1;
    return t;
  };
  const isPunct = (v: string) =>
    peek()?.kind === "punct" && peek()?.value === v;
  const isIdent = (v: string) =>
    peek()?.kind === "ident" && peek()?.value === v;
  const skipAttrs = (): string | undefined => {
    let linkName: string | undefined;
    while (isPunct("#")) {
      take();
      if (!isPunct("[")) return undefined;
      take();
      let depth = 1;
      const body: Array<RustToken> = [];
      while (pos < toks.length && depth > 0) {
        const t = take();
        if (t === undefined) break;
        if (t.kind === "punct" && t.value === "[") depth += 1;
        else if (t.kind === "punct" && t.value === "]") depth -= 1;
        if (depth > 0) body.push(t);
      }
      if (
        body[0]?.kind === "ident" &&
        body[0].value === "link_name" &&
        body[1]?.value === "=" &&
        body[2]?.kind === "string"
      ) {
        linkName = body[2].value;
      }
    }
    return linkName;
  };
  const skipVis = () => {
    if (!isIdent("pub")) return;
    take();
    if (isPunct("(")) {
      let depth = 1;
      take();
      while (pos < toks.length && depth > 0) {
        const t = take();
        if (t?.value === "(") depth += 1;
        else if (t?.value === ")") depth -= 1;
      }
    }
  };
  const readPath = (): string => {
    const parts: Array<string> = [];
    const first = take();
    if (first === undefined || first.kind !== "ident") return "";
    parts.push(first.value);
    while (isPunct("::")) {
      take();
      const seg = take();
      if (seg === undefined || seg.kind !== "ident") return "";
      parts.push(seg.value);
    }
    return parts[parts.length - 1] ?? "";
  };
  const parseType = (): Result.Result<FfiTypeSpec, string> => {
    if (isPunct("(")) {
      take();
      if (!isPunct(")")) return Result.fail("Unsupported Rust tuple type");
      take();
      return Result.succeed({ kind: "void" });
    }
    if (isPunct("*")) {
      take();
      let mutable: boolean;
      if (isIdent("const")) {
        mutable = false;
        take();
      } else if (isIdent("mut")) {
        mutable = true;
        take();
      } else {
        return Result.fail("Expected 'const' or 'mut' after '*' in Rust type");
      }
      const inner = parseType();
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({
        kind: "pointer",
        pointer: {
          mutable,
          optional: false,
          ownership: "borrowed",
          pointee: renderPointee(inner.success),
        },
      });
    }
    if (isPunct("&")) {
      take();
      if (
        peek()?.kind === "punct" &&
        Str.startsWith("'")(peek()?.value ?? "")
      ) {
        take();
      }
      let mutable = false;
      if (isIdent("mut")) {
        mutable = true;
        take();
      }
      const inner = parseType();
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({
        kind: "pointer",
        pointer: {
          mutable,
          optional: false,
          ownership: "borrowed",
          pointee: renderPointee(inner.success),
        },
      });
    }
    const name = readPath();
    if (name === "") return Result.fail("Expected Rust type name");
    if (name === "Option") {
      if (!isPunct("<")) return Result.fail("Expected '<' after Option");
      take();
      const inner = parseType();
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      if (!isPunct(">")) return Result.fail("Expected '>' closing Option");
      take();
      if (
        inner.success.kind === "pointer" &&
        inner.success.pointer !== undefined
      ) {
        return Result.succeed({
          kind: "pointer",
          pointer: { ...inner.success.pointer, optional: true },
        });
      }
      return Result.fail(
        `Unsupported Option<${renderPointee(inner.success)}> in FFI`
      );
    }
    if (name === "NonNull" || name === "Box") {
      if (!isPunct("<")) return Result.fail(`Expected '<' after ${name}`);
      take();
      const inner = parseType();
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      if (!isPunct(">")) return Result.fail(`Expected '>' closing ${name}`);
      take();
      return Result.succeed({
        kind: "pointer",
        pointer: {
          mutable: true,
          optional: false,
          ownership: name === "Box" ? "owned" : "borrowed",
          pointee: renderPointee(inner.success),
        },
      });
    }
    if (isPunct("<")) {
      return Result.fail(`Unsupported generic Rust FFI type '${name}<...>'`);
    }
    const prim = RUST_PRIMITIVES.get(name);
    if (prim !== undefined) return Result.succeed(prim);
    if (
      name === "c_int" ||
      name === "c_uint" ||
      name === "c_long" ||
      name === "c_ulong"
    ) {
      return Result.fail(
        `Platform-dependent C alias '${name}' is refused; use explicit fixed-width integer`
      );
    }
    return Result.succeed({ kind: "opaque", opaqueName: name });
  };
  const parseFnSig = (
    abi: FfiCallingConvention,
    linkName: string | undefined
  ): Result.Result<ParsedRustFn, string> => {
    if (!isIdent("fn")) return Result.fail("Expected 'fn'");
    take();
    const ident = take();
    if (ident === undefined || ident.kind !== "ident") {
      return Result.fail("Expected Rust function name");
    }
    if (!isPunct("(")) return Result.fail(`Expected '(' in fn ${ident.value}`);
    take();
    const params: Array<{ readonly name: string; readonly type: FfiTypeSpec }> =
      [];
    while (!isPunct(")")) {
      if (pos >= toks.length)
        return Result.fail(`Unclosed '(' in fn ${ident.value}`);
      if (isPunct(".")) {
        return Result.fail(
          `Variadic Rust extern fn '${ident.value}' is not supported`
        );
      }
      const pName = take();
      if (pName === undefined || pName.kind !== "ident") {
        return Result.fail(`Expected parameter name in fn ${ident.value}`);
      }
      if (!isPunct(":")) {
        return Result.fail(`Expected ':' after parameter '${pName.value}'`);
      }
      take();
      const pType = parseType();
      if (Result.isFailure(pType)) return Result.fail(pType.failure);
      params.push({ name: pName.value, type: pType.success });
      if (isPunct(",")) {
        take();
        continue;
      }
      if (!isPunct(")")) {
        return Result.fail(`Expected ',' or ')' in fn ${ident.value}`);
      }
    }
    take();
    let returnType: FfiTypeSpec = { kind: "void" };
    if (isPunct("->")) {
      take();
      const rt = parseType();
      if (Result.isFailure(rt)) return Result.fail(rt.failure);
      returnType = rt.success;
    }
    if (isPunct(";")) {
      take();
    } else if (isPunct("{")) {
      let depth = 1;
      take();
      while (pos < toks.length && depth > 0) {
        const t = take();
        if (t?.value === "{") depth += 1;
        else if (t?.value === "}") depth -= 1;
      }
      if (depth !== 0) return Result.fail(`Unclosed body in fn ${ident.value}`);
    } else {
      return Result.fail(`Expected ';' or '{' after fn ${ident.value}`);
    }
    return Result.succeed({
      name: linkName ?? ident.value,
      abi,
      params,
      returnType,
    });
  };
  const fns: Array<ParsedRustFn> = [];
  while (pos < toks.length) {
    const linkName = skipAttrs();
    skipVis();
    if (isIdent("unsafe")) take();
    if (!isIdent("extern")) {
      return Result.fail(
        `Unexpected token '${peek()?.value ?? "EOF"}' in Rust extern declarations`
      );
    }
    take();
    let abiRaw = "C";
    if (peek()?.kind === "string") {
      abiRaw = take()?.value ?? "C";
    }
    const abiRes = mapRustAbi(abiRaw);
    if (Result.isFailure(abiRes)) return Result.fail(abiRes.failure);
    if (isPunct("{")) {
      take();
      while (!isPunct("}")) {
        if (pos >= toks.length) return Result.fail("Unclosed extern block");
        const innerLink = skipAttrs();
        skipVis();
        if (isIdent("unsafe")) take();
        const fnRes = parseFnSig(abiRes.success, innerLink);
        if (Result.isFailure(fnRes)) return Result.fail(fnRes.failure);
        fns.push(fnRes.success);
      }
      take();
    } else {
      const fnRes = parseFnSig(abiRes.success, linkName);
      if (Result.isFailure(fnRes)) return Result.fail(fnRes.failure);
      fns.push(fnRes.success);
    }
  }
  return Result.succeed(fns);
};

const WASM_PREAMBLE = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
const WASM_SECTION_ORDER = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11];
const WASM_VAL_TYPES = new Map<number, WasmValueType>([
  [0x7f, "i32"],
  [0x7e, "i64"],
  [0x7d, "f32"],
  [0x7c, "f64"],
  [0x7b, "v128"],
  [0x70, "funcref"],
  [0x6f, "externref"],
]);
const WASM_UTF8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

const readWasmExports = (
  bytes: Uint8Array
): Result.Result<ReadonlyArray<WasmAbiExport>, string> => {
  let pos = 0;
  let end = bytes.length;
  let problem: string | undefined;
  const ok = () => problem === undefined;
  const types: Array<Extract<WasmExternType, { readonly _tag: "func" }>> = [];
  const funcs: Array<Extract<WasmExternType, { readonly _tag: "func" }>> = [];
  const exports: Array<WasmAbiExport> = [];
  const seenExports = new Set<string>();
  const fail = (msg: string) => {
    problem ??= `${msg} near byte ${String(pos)}`;
  };
  const byte = (): number => {
    if (pos >= end) {
      fail("truncated wasm");
      return 0;
    }
    const b = bytes[pos] ?? 0;
    pos += 1;
    return b;
  };
  const u32 = (): number => {
    let val = 0;
    for (let i = 0; i < 5; i += 1) {
      const b = byte();
      val += (b & 0x7f) * 2 ** (7 * i);
      if (b < 0x80) {
        if (val > 0xffff_ffff) fail("LEB128 overflow");
        return val;
      }
    }
    fail("LEB128 exceeds 5 bytes");
    return 0;
  };
  const name = (): string => {
    const len = u32();
    if (len > end - pos) {
      fail("truncated wasm name");
      return "";
    }
    const slice = bytes.subarray(pos, pos + len);
    pos += len;
    const dec = Result.try(() => WASM_UTF8.decode(slice));
    if (Result.isSuccess(dec)) return dec.success;
    fail("invalid UTF-8 wasm name");
    return "";
  };
  const valType = (): WasmValueType => {
    const t = WASM_VAL_TYPES.get(byte());
    if (t === undefined) {
      fail("unsupported wasm value type");
      return "i32";
    }
    return t;
  };
  const limits = () => {
    const flag = byte();
    if (flag > 1) fail("invalid wasm limits flag");
    u32();
    if (flag === 1) u32();
  };
  if (!Arr.every(WASM_PREAMBLE, (expected) => byte() === expected)) {
    return Result.fail("Invalid WebAssembly magic or version");
  }
  let rank = -1;
  while (pos < bytes.length && ok()) {
    end = bytes.length;
    const id = byte();
    const size = u32();
    if (size > bytes.length - pos) {
      fail("wasm section exceeds input");
      break;
    }
    end = pos + size;
    if (id === 0) {
      name();
      pos = end;
      continue;
    }
    const nextRank = WASM_SECTION_ORDER.indexOf(id);
    if (nextRank <= rank) {
      fail("unknown, duplicate, or misordered wasm section");
      break;
    }
    rank = nextRank;
    if (id === 1) {
      const count = u32();
      for (let i = 0; i < count && ok(); i += 1) {
        if (byte() !== 0x60) {
          fail("unsupported wasm type form");
          break;
        }
        const pc = u32();
        const params: Array<WasmValueType> = [];
        for (let j = 0; j < pc && ok(); j += 1) {
          params.push(valType());
        }
        const rc = u32();
        const results: Array<WasmValueType> = [];
        for (let j = 0; j < rc && ok(); j += 1) {
          results.push(valType());
        }
        types.push({ _tag: "func", params, results });
      }
    } else if (id === 2) {
      const count = u32();
      for (let i = 0; i < count && ok(); i += 1) {
        name();
        name();
        const kind = byte();
        if (kind === 0) {
          const idx = u32();
          const ft = types[idx];
          if (ft === undefined) fail("wasm import type index out of bounds");
          else funcs.push(ft);
        } else if (kind === 1) {
          valType();
          limits();
        } else if (kind === 2) {
          limits();
        } else if (kind === 3) {
          valType();
          if (byte() > 1) fail("invalid global mutability");
        } else {
          fail("unsupported wasm import kind");
        }
      }
    } else if (id === 3) {
      const count = u32();
      for (let i = 0; i < count && ok(); i += 1) {
        const idx = u32();
        const ft = types[idx];
        if (ft === undefined) fail("wasm func type index out of bounds");
        else funcs.push(ft);
      }
    } else if (id === 7) {
      const count = u32();
      for (let i = 0; i < count && ok(); i += 1) {
        const sym = name();
        const kind = byte();
        const idx = u32();
        if (seenExports.has(sym)) {
          fail(`duplicate wasm export '${sym}'`);
          break;
        }
        seenExports.add(sym);
        if (kind === 0) {
          const ft = funcs[idx];
          if (ft === undefined) fail("wasm export func index out of bounds");
          else exports.push({ name: sym, type: ft });
        } else if (kind === 1) {
          exports.push({
            name: sym,
            type: { _tag: "table", element: "funcref" },
          });
        } else if (kind === 2) {
          exports.push({ name: sym, type: { _tag: "memory" } });
        } else if (kind === 3) {
          exports.push({
            name: sym,
            type: { _tag: "global", value: "i32", mutable: false },
          });
        } else {
          fail("unsupported wasm export kind");
        }
      }
    } else {
      pos = end;
    }
    if (pos !== end && ok()) fail("wasm section size mismatch");
  }
  return problem === undefined ? Result.succeed(exports) : Result.fail(problem);
};

const decodeBase64 = (raw: string): Result.Result<Uint8Array, string> => {
  if (!/^[A-Za-z0-9+/]*={0,2}$/u.test(raw) || raw.length % 4 !== 0) {
    return Result.fail("Invalid base64 encoding for WASM module");
  }
  const decoded = Result.try({
    try: () => {
      const bin = atob(raw);
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i += 1) {
        out[i] = OptMod.getOrElse(Str.charCodeAt(i)(bin), () => 0);
      }
      return out;
    },
    catch: () => "Failed to decode base64 WASM module",
  });
  return decoded;
};

const is64BitInt = (t: FfiTypeSpec): boolean =>
  t.kind === "int" && (t.width === 64 || t.width === 128 || t.isSize === true);

const ffiTypeToWasm = (t: FfiTypeSpec): WasmValueType | "void" => {
  if (t.kind === "void") return "void";
  if (t.kind === "bool") return "i32";
  if (t.kind === "pointer" || t.kind === "opaque") return "i32";
  if (t.kind === "float") return t.width === 32 ? "f32" : "f64";
  return t.width === 64 ? "i64" : "i32";
};

const compareFfiTypeWithRust = (
  expected: FfiTypeSpec,
  actual: FfiTypeSpec,
  surface: "ffi-rust",
  target: string,
  source: string,
  isReturn: boolean,
  push: (f: WorkflowAssetFinding) => void
): void => {
  const pushMismatch = (code: WorkflowAssetViolationCode, msg: string) => {
    push({
      code,
      surface,
      target,
      source,
      expected: canonicalJson(expected),
      actual: canonicalJson(actual),
      message: msg,
    });
  };
  if (expected.kind !== actual.kind) {
    pushMismatch(
      isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
      `${target}: expected kind '${expected.kind}', found '${actual.kind}'`
    );
    return;
  }
  if (expected.kind === "int") {
    if (expected.width !== actual.width) {
      pushMismatch(
        "ffi-width-mismatch",
        `${target}: expected integer width ${String(expected.width)}, found ${String(actual.width)}`
      );
    }
    if (expected.signedness !== actual.signedness) {
      pushMismatch(
        "ffi-sign-mismatch",
        `${target}: expected ${String(expected.signedness)}, found ${String(actual.signedness)}`
      );
    }
  }
  if (expected.kind === "float" && expected.width !== actual.width) {
    pushMismatch(
      "ffi-width-mismatch",
      `${target}: expected float width ${String(expected.width)}, found ${String(actual.width)}`
    );
  }
  if (
    expected.kind === "pointer" &&
    expected.pointer !== undefined &&
    actual.pointer !== undefined
  ) {
    if (expected.pointer.optional && !actual.pointer.optional) {
      pushMismatch(
        "ffi-optional-pointer-required",
        `${target}: optional pointer is declared as required`
      );
    } else if (!expected.pointer.optional && actual.pointer.optional) {
      pushMismatch(
        "ffi-pointer-mismatch",
        `${target}: required pointer is declared as optional`
      );
    }
    if (expected.pointer.mutable !== actual.pointer.mutable) {
      pushMismatch(
        "ffi-pointer-mismatch",
        `${target}: pointer mutability mismatch`
      );
    }
    if (expected.pointer.pointee !== actual.pointer.pointee) {
      pushMismatch(
        "ffi-pointer-mismatch",
        `${target}: pointer pointee mismatch (${expected.pointer.pointee} vs ${actual.pointer.pointee})`
      );
    }
  }
};

const compareFfiTypeWithTs = (
  expected: FfiTypeSpec,
  actual: ParsedTsType,
  paramOptional: boolean,
  target: string,
  source: string,
  isReturn: boolean,
  push: (f: WorkflowAssetFinding) => void
): void => {
  const pushMismatch = (code: WorkflowAssetViolationCode, msg: string) => {
    push({
      code,
      surface: "ffi-ts",
      target,
      source,
      expected: canonicalJson(expected),
      actual: canonicalJson(actual),
      message: msg,
    });
  };
  if (is64BitInt(expected) && actual.kind === "number") {
    pushMismatch(
      "ffi-i64-as-js-number",
      `${target}: 64-bit integer must be declared as bigint, not JavaScript number`
    );
    return;
  }
  if (expected.kind === "void" && actual.kind !== "void") {
    pushMismatch(
      isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
      `${target}: expected void in TypeScript declaration`
    );
    return;
  }
  if (expected.kind === "bool" && actual.kind !== "bool") {
    pushMismatch(
      isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
      `${target}: expected boolean in TypeScript declaration`
    );
    return;
  }
  if (expected.kind === "int") {
    const wantBigint = is64BitInt(expected);
    if (wantBigint && actual.kind !== "bigint") {
      pushMismatch(
        isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
        `${target}: expected bigint for ${String(expected.width)}-bit integer`
      );
    } else if (!wantBigint && actual.kind !== "number") {
      pushMismatch(
        isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
        `${target}: expected number for ${String(expected.width)}-bit integer`
      );
    }
    return;
  }
  if (expected.kind === "float" && actual.kind !== "number") {
    pushMismatch(
      isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
      `${target}: expected number for float`
    );
    return;
  }
  if (expected.kind === "pointer" && expected.pointer !== undefined) {
    const tsOptional =
      paramOptional || (actual.kind === "pointer" && actual.optional);
    if (expected.pointer.optional && !tsOptional) {
      pushMismatch(
        "ffi-optional-pointer-required",
        `${target}: optional pointer is declared as required in TypeScript`
      );
      return;
    }
    if (!expected.pointer.optional && tsOptional) {
      pushMismatch(
        "ffi-pointer-mismatch",
        `${target}: required pointer is declared as optional in TypeScript`
      );
      return;
    }
    if (
      actual.kind === "void" ||
      actual.kind === "bool" ||
      actual.kind === "bigint"
    ) {
      pushMismatch(
        "ffi-pointer-mismatch",
        `${target}: incompatible TypeScript type for pointer`
      );
    }
    return;
  }
  if (
    expected.kind === "opaque" &&
    (actual.kind !== "opaque" || actual.name !== expected.opaqueName)
  ) {
    pushMismatch(
      isReturn ? "ffi-return-type-mismatch" : "ffi-type-mismatch",
      `${target}: expected opaque type '${expected.opaqueName ?? "opaque"}' in TypeScript`
    );
  }
};

const evaluateFfiAndLibs = (input: {
  readonly manifest: ReadonlyArray<FfiFunctionManifest>;
  readonly tsDeclaration: SourceTextFile | undefined;
  readonly rustExtern: SourceTextFile | undefined;
  readonly wasmModule: WasmArtifactInput | undefined;
  readonly wasmBytes: Uint8Array | undefined;
  readonly nativeLibraries: ReadonlyArray<NativeLibraryDeclaration>;
  readonly violations: Array<WorkflowAssetFinding>;
  readonly unchecked: Array<UncheckedNote>;
  readonly checkedItems: Array<string>;
}): {
  readonly tsDeclarations: number;
  readonly rustDeclarations: number;
  readonly wasmModules: number;
  readonly nativeLibraries: number;
} => {
  const push = (f: WorkflowAssetFinding) => {
    input.violations.push(f);
  };
  const manifestMap = new Map<string, FfiFunctionManifest>();
  for (const fn of input.manifest) {
    if (manifestMap.has(fn.name)) {
      push({
        code: "duplicate-declaration",
        surface: "input",
        target: fn.name,
        message: `Duplicate FFI manifest function: ${fn.name}`,
      });
      continue;
    }
    manifestMap.set(fn.name, fn);
    input.checkedItems.push(`ffi:${fn.name}`);
  }
  let tsCount = 0;
  let rustCount = 0;
  let wasmCount = 0;

  if (input.tsDeclaration !== undefined) {
    const src = input.tsDeclaration;
    if (src.content === null) {
      push({
        code: "unread-source",
        surface: "ffi-ts",
        target: src.path,
        source: src.path,
        message: `TypeScript declaration ${src.path} could not be read`,
      });
    } else if (src.content.length > MAX_SOURCE_CHARS) {
      push({
        code: "unread-source",
        surface: "ffi-ts",
        target: src.path,
        source: src.path,
        message: `TypeScript declaration ${src.path} exceeds size limit`,
      });
    } else {
      const parsed = parseTsDeclarations(src.content);
      if (Result.isFailure(parsed)) {
        push({
          code: "ffi-parse-error",
          surface: "ffi-ts",
          target: src.path,
          source: src.path,
          message: `Failed to parse TypeScript declarations: ${parsed.failure}`,
        });
      } else {
        tsCount = parsed.success.length;
        input.unchecked.push({
          scope: "ffi-ts-erasure",
          target: src.path,
          reason:
            "TypeScript number cannot distinguish integer signedness, sub-64-bit widths, float width, calling convention, or pointer ownership",
        });
        const tsMap = new Map<string, ParsedTsFn>();
        for (const fn of parsed.success) {
          if (tsMap.has(fn.name)) {
            push({
              code: "duplicate-declaration",
              surface: "ffi-ts",
              target: fn.name,
              source: src.path,
              message: `Duplicate TypeScript declaration: ${fn.name}`,
            });
            continue;
          }
          tsMap.set(fn.name, fn);
        }
        const missing: Array<FfiFunctionManifest> = [];
        const extra: Array<ParsedTsFn> = [];
        for (const [name, mf] of manifestMap) {
          const tf = tsMap.get(name);
          if (tf === undefined) {
            missing.push(mf);
            continue;
          }
          if (tf.params.length !== mf.params.length) {
            push({
              code: "ffi-param-count-mismatch",
              surface: "ffi-ts",
              target: name,
              source: src.path,
              expected: String(mf.params.length),
              actual: String(tf.params.length),
              message: `TS function '${name}' parameter count mismatch`,
            });
          } else {
            const mNames = Arr.map(mf.params, (p) => p.name);
            const tNames = Arr.map(tf.params, (p) => p.name);
            if (
              !Arr.every(mNames, (n, i) => n === tNames[i]) &&
              canonicalJson(sortStrings(mNames)) ===
                canonicalJson(sortStrings(tNames))
            ) {
              push({
                code: "ffi-param-order-mismatch",
                surface: "ffi-ts",
                target: name,
                source: src.path,
                expected: Arr.join(mNames, ","),
                actual: Arr.join(tNames, ","),
                message: `TS function '${name}' parameters appear in a different order`,
              });
            }
            for (let i = 0; i < mf.params.length; i += 1) {
              const mp = mf.params[i];
              const tp = tf.params[i];
              if (mp !== undefined && tp !== undefined) {
                compareFfiTypeWithTs(
                  mp.type,
                  tp.type,
                  tp.optional,
                  `${name}(${mp.name})`,
                  src.path,
                  false,
                  push
                );
              }
            }
          }
          compareFfiTypeWithTs(
            mf.returnType,
            tf.returnType,
            false,
            `${name}:return`,
            src.path,
            true,
            push
          );
        }
        for (const [name, tf] of tsMap) {
          if (!manifestMap.has(name)) extra.push(tf);
        }
        const usedExtra = new Set<string>();
        const tsTypeMatches = (
          mp: FfiTypeSpec,
          tp: ParsedTsType,
          opt: boolean
        ): boolean => {
          const probe: Array<WorkflowAssetFinding> = [];
          compareFfiTypeWithTs(mp, tp, opt, "probe", src.path, false, (f) =>
            probe.push(f)
          );
          return probe.length === 0;
        };
        const tsRenamedMatch = (
          mf: FfiFunctionManifest,
          ef: ParsedTsFn
        ): boolean =>
          ef.params.length === mf.params.length &&
          tsTypeMatches(mf.returnType, ef.returnType, false) &&
          Arr.every(mf.params, (mp, i) => {
            const tp = ef.params[i];
            return (
              tp !== undefined && tsTypeMatches(mp.type, tp.type, tp.optional)
            );
          });
        for (const mf of missing) {
          const hit = Arr.findFirst(
            extra,
            (ef) => !usedExtra.has(ef.name) && tsRenamedMatch(mf, ef)
          );
          if (hit._tag === "Some") {
            usedExtra.add(hit.value.name);
            push({
              code: "ffi-renamed",
              surface: "ffi-ts",
              target: mf.name,
              source: src.path,
              expected: mf.name,
              actual: hit.value.name,
              message: `FFI function '${mf.name}' appears renamed to '${hit.value.name}' in TypeScript`,
            });
          } else {
            push({
              code: "ffi-missing",
              surface: "ffi-ts",
              target: mf.name,
              source: src.path,
              expected: mf.name,
              actual: "absent",
              message: `FFI function '${mf.name}' is missing from TypeScript declaration`,
            });
          }
        }
        for (const ef of extra) {
          if (!usedExtra.has(ef.name)) {
            push({
              code: "ffi-extra",
              surface: "ffi-ts",
              target: ef.name,
              source: src.path,
              expected: "absent",
              actual: ef.name,
              message: `Undeclared function '${ef.name}' in TypeScript declaration`,
            });
          }
        }
      }
    }
  }

  if (input.rustExtern !== undefined) {
    const src = input.rustExtern;
    if (src.content === null) {
      push({
        code: "unread-source",
        surface: "ffi-rust",
        target: src.path,
        source: src.path,
        message: `Rust extern file ${src.path} could not be read`,
      });
    } else if (src.content.length > MAX_SOURCE_CHARS) {
      push({
        code: "unread-source",
        surface: "ffi-rust",
        target: src.path,
        source: src.path,
        message: `Rust extern file ${src.path} exceeds size limit`,
      });
    } else {
      const parsed = parseRustExtern(src.content);
      if (Result.isFailure(parsed)) {
        push({
          code: "ffi-parse-error",
          surface: "ffi-rust",
          target: src.path,
          source: src.path,
          message: `Failed to parse Rust extern declarations: ${parsed.failure}`,
        });
      } else {
        rustCount = parsed.success.length;
        input.unchecked.push({
          scope: "ffi-rust-ownership",
          target: src.path,
          reason:
            "Rust raw pointers (*const/*mut) do not enforce caller-frees/callee-frees/borrowed ownership rules statically",
        });
        const rsMap = new Map<string, ParsedRustFn>();
        for (const fn of parsed.success) {
          if (rsMap.has(fn.name)) {
            push({
              code: "duplicate-declaration",
              surface: "ffi-rust",
              target: fn.name,
              source: src.path,
              message: `Duplicate Rust extern declaration: ${fn.name}`,
            });
            continue;
          }
          rsMap.set(fn.name, fn);
        }
        const missing: Array<FfiFunctionManifest> = [];
        const extra: Array<ParsedRustFn> = [];
        for (const [name, mf] of manifestMap) {
          const rf = rsMap.get(name);
          if (rf === undefined) {
            missing.push(mf);
            continue;
          }
          if (rf.abi !== mf.callingConvention) {
            push({
              code: "ffi-calling-convention-mismatch",
              surface: "ffi-rust",
              target: name,
              source: src.path,
              expected: mf.callingConvention,
              actual: rf.abi,
              message: `Rust extern '${name}' calling convention mismatch`,
            });
          }
          if (rf.params.length !== mf.params.length) {
            push({
              code: "ffi-param-count-mismatch",
              surface: "ffi-rust",
              target: name,
              source: src.path,
              expected: String(mf.params.length),
              actual: String(rf.params.length),
              message: `Rust extern '${name}' parameter count mismatch`,
            });
          } else {
            const mNames = Arr.map(mf.params, (p) => p.name);
            const rNames = Arr.map(rf.params, (p) => p.name);
            if (
              !Arr.every(mNames, (n, i) => n === rNames[i]) &&
              canonicalJson(sortStrings(mNames)) ===
                canonicalJson(sortStrings(rNames))
            ) {
              push({
                code: "ffi-param-order-mismatch",
                surface: "ffi-rust",
                target: name,
                source: src.path,
                expected: Arr.join(mNames, ","),
                actual: Arr.join(rNames, ","),
                message: `Rust extern '${name}' parameters appear in a different order`,
              });
            }
            for (let i = 0; i < mf.params.length; i += 1) {
              const mp = mf.params[i];
              const rp = rf.params[i];
              if (mp !== undefined && rp !== undefined) {
                compareFfiTypeWithRust(
                  mp.type,
                  rp.type,
                  "ffi-rust",
                  `${name}(${mp.name})`,
                  src.path,
                  false,
                  push
                );
              }
            }
          }
          compareFfiTypeWithRust(
            mf.returnType,
            rf.returnType,
            "ffi-rust",
            `${name}:return`,
            src.path,
            true,
            push
          );
        }
        for (const [name, rf] of rsMap) {
          if (!manifestMap.has(name)) extra.push(rf);
        }
        const usedExtra = new Set<string>();
        const rsSig = (rf: ParsedRustFn) =>
          canonicalJson([
            rf.abi,
            Arr.map(rf.params, (p) => canonicalJson(p.type)),
            canonicalJson(rf.returnType),
          ]);
        const mfSig = (mf: FfiFunctionManifest) =>
          canonicalJson([
            mf.callingConvention,
            Arr.map(mf.params, (p) => canonicalJson(p.type)),
            canonicalJson(mf.returnType),
          ]);
        for (const mf of missing) {
          const hit = Arr.findFirst(
            extra,
            (ef) => !usedExtra.has(ef.name) && rsSig(ef) === mfSig(mf)
          );
          if (hit._tag === "Some") {
            usedExtra.add(hit.value.name);
            push({
              code: "ffi-renamed",
              surface: "ffi-rust",
              target: mf.name,
              source: src.path,
              expected: mf.name,
              actual: hit.value.name,
              message: `FFI function '${mf.name}' appears renamed to '${hit.value.name}' in Rust extern`,
            });
          } else {
            push({
              code: "ffi-missing",
              surface: "ffi-rust",
              target: mf.name,
              source: src.path,
              expected: mf.name,
              actual: "absent",
              message: `FFI function '${mf.name}' is missing from Rust extern`,
            });
          }
        }
        for (const ef of extra) {
          if (!usedExtra.has(ef.name)) {
            push({
              code: "ffi-extra",
              surface: "ffi-rust",
              target: ef.name,
              source: src.path,
              expected: "absent",
              actual: ef.name,
              message: `Undeclared Rust extern function '${ef.name}'`,
            });
          }
        }
      }
    }
  }

  if (input.wasmModule !== undefined) {
    const wm = input.wasmModule;
    let exportsRes:
      | Result.Result<ReadonlyArray<WasmAbiExport>, string>
      | undefined;
    if (input.wasmBytes !== undefined) {
      exportsRes = readWasmExports(input.wasmBytes);
    } else if (wm.base64 !== undefined) {
      if (wm.base64 === null) {
        push({
          code: "unread-source",
          surface: "ffi-wasm",
          target: wm.path,
          source: wm.path,
          message: `WASM module ${wm.path} could not be read`,
        });
      } else {
        const b = decodeBase64(wm.base64);
        exportsRes = Result.isFailure(b)
          ? Result.fail(b.failure)
          : readWasmExports(b.success);
      }
    } else if (wm.exports !== undefined) {
      exportsRes = Result.succeed(wm.exports);
    } else {
      push({
        code: "unread-source",
        surface: "ffi-wasm",
        target: wm.path,
        source: wm.path,
        message: `WASM module ${wm.path} provided neither bytes, base64, nor exports`,
      });
    }
    if (exportsRes !== undefined) {
      if (Result.isFailure(exportsRes)) {
        push({
          code: "ffi-parse-error",
          surface: "ffi-wasm",
          target: wm.path,
          source: wm.path,
          message: `Failed to parse WASM exports: ${exportsRes.failure}`,
        });
      } else {
        wasmCount = 1;
        input.unchecked.push({
          scope: "ffi-wasm-erasure",
          target: wm.path,
          reason:
            "WebAssembly core types erase integer signedness, sub-32-bit widths, pointer optionality, mutability, and ownership",
        });
        const fnExports = new Map<
          string,
          Extract<WasmExternType, { readonly _tag: "func" }>
        >();
        for (const exp of exportsRes.success) {
          if (exp.type._tag !== "func") continue;
          if (fnExports.has(exp.name)) {
            push({
              code: "duplicate-declaration",
              surface: "ffi-wasm",
              target: exp.name,
              source: wm.path,
              message: `Duplicate WASM function export: ${exp.name}`,
            });
            continue;
          }
          fnExports.set(exp.name, exp.type);
        }
        const missing: Array<FfiFunctionManifest> = [];
        const extra: Array<
          readonly [string, Extract<WasmExternType, { readonly _tag: "func" }>]
        > = [];
        const wasmSig = (
          ft: Extract<WasmExternType, { readonly _tag: "func" }>
        ) => canonicalJson([ft.params, ft.results]);
        const mfWasmSig = (mf: FfiFunctionManifest) => {
          const ret = ffiTypeToWasm(mf.returnType);
          return canonicalJson([
            Arr.map(mf.params, (p) => ffiTypeToWasm(p.type)),
            ret === "void" ? [] : [ret],
          ]);
        };
        for (const [name, mf] of manifestMap) {
          const wf = fnExports.get(name);
          if (wf === undefined) {
            missing.push(mf);
            continue;
          }
          if (wf.params.length !== mf.params.length) {
            push({
              code: "ffi-param-count-mismatch",
              surface: "ffi-wasm",
              target: name,
              source: wm.path,
              expected: String(mf.params.length),
              actual: String(wf.params.length),
              message: `WASM export '${name}' parameter count mismatch`,
            });
          } else {
            for (let i = 0; i < mf.params.length; i += 1) {
              const mp = mf.params[i];
              const wt = wf.params[i];
              if (mp === undefined || wt === undefined) continue;
              const want = ffiTypeToWasm(mp.type);
              if (want !== wt) {
                push({
                  code: "ffi-width-mismatch",
                  surface: "ffi-wasm",
                  target: `${name}(${mp.name})`,
                  source: wm.path,
                  expected: want,
                  actual: wt,
                  message: `WASM export '${name}' parameter '${mp.name}' type mismatch`,
                });
              }
            }
          }
          const wantRet = ffiTypeToWasm(mf.returnType);
          const wantResults = wantRet === "void" ? [] : [wantRet];
          if (canonicalJson(wantResults) !== canonicalJson(wf.results)) {
            push({
              code: "ffi-return-type-mismatch",
              surface: "ffi-wasm",
              target: `${name}:return`,
              source: wm.path,
              expected: canonicalJson(wantResults),
              actual: canonicalJson(wf.results),
              message: `WASM export '${name}' return type mismatch`,
            });
          }
        }
        for (const [name, ft] of fnExports) {
          if (!manifestMap.has(name)) extra.push([name, ft]);
        }
        const usedExtra = new Set<string>();
        for (const mf of missing) {
          const hit = Arr.findFirst(
            extra,
            ([en, eft]) => !usedExtra.has(en) && wasmSig(eft) === mfWasmSig(mf)
          );
          if (hit._tag === "Some") {
            usedExtra.add(hit.value[0]);
            push({
              code: "ffi-renamed",
              surface: "ffi-wasm",
              target: mf.name,
              source: wm.path,
              expected: mf.name,
              actual: hit.value[0],
              message: `FFI function '${mf.name}' appears renamed to '${hit.value[0]}' in WASM exports`,
            });
          } else {
            push({
              code: "ffi-missing",
              surface: "ffi-wasm",
              target: mf.name,
              source: wm.path,
              expected: mf.name,
              actual: "absent",
              message: `FFI function '${mf.name}' is missing from WASM exports`,
            });
          }
        }
        for (const [en] of extra) {
          if (!usedExtra.has(en)) {
            push({
              code: "ffi-extra",
              surface: "ffi-wasm",
              target: en,
              source: wm.path,
              expected: "absent",
              actual: en,
              message: `Undeclared WASM export '${en}'`,
            });
          }
        }
      }
    }
  }

  for (const lib of input.nativeLibraries) {
    input.checkedItems.push(`native-lib:${lib.path}`);
    input.unchecked.push({
      scope: "native-library-types",
      target: lib.path,
      reason: `No ${lib.format} binary ABI parser is in the repo; only exported symbol names were checked (parameter/return types, widths, sign, calling convention, pointers, and ownership were not checked)`,
    });
    const libSet = new Set<string>(lib.exportedNames);
    const missing: Array<string> = [];
    const extra: Array<string> = [];
    for (const name of manifestMap.keys()) {
      if (!libSet.has(name)) missing.push(name);
    }
    for (const name of libSet) {
      if (!manifestMap.has(name)) extra.push(name);
    }
    const [mSym] = missing;
    const [eSym] = extra;
    if (
      missing.length === 1 &&
      extra.length === 1 &&
      mSym !== undefined &&
      eSym !== undefined
    ) {
      push({
        code: "native-lib-renamed-symbol",
        surface: "native-lib",
        target: mSym,
        source: lib.path,
        expected: mSym,
        actual: eSym,
        message: `Native library ${lib.path} appears to rename '${mSym}' to '${eSym}'`,
      });
    } else {
      for (const m of missing) {
        push({
          code: "native-lib-missing-symbol",
          surface: "native-lib",
          target: m,
          source: lib.path,
          expected: m,
          actual: "absent",
          message: `Native library ${lib.path} is missing declared symbol '${m}'`,
        });
      }
      for (const e of extra) {
        push({
          code: "native-lib-extra-symbol",
          surface: "native-lib",
          target: e,
          source: lib.path,
          expected: "absent",
          actual: e,
          message: `Native library ${lib.path} exports undeclared symbol '${e}'`,
        });
      }
    }
  }

  return {
    tsDeclarations: tsCount,
    rustDeclarations: rustCount,
    wasmModules: wasmCount,
    nativeLibraries: input.nativeLibraries.length,
  };
};

const evaluateDecoded = (
  input: WorkflowAssetInput,
  artifacts?: WorkflowAssetArtifacts,
  controlCount = 0
): WorkflowAssetVerdict => {
  const inputDigest = computeInputDigest(input);
  const violations: Array<WorkflowAssetFinding> = [];
  const unchecked: Array<UncheckedNote> = [];
  const checkedItems: Array<string> = [];
  if (
    input.workflowRules.length === 0 &&
    input.assets.length === 0 &&
    input.ffiFunctions.length === 0
  ) {
    violations.push({
      code: "empty-declaration",
      surface: "input",
      target: "<input>",
      message:
        "Declaration is empty: supply at least one workflow rule, asset entry, or FFI function",
    });
    return buildVerdict({
      seamId: input.seamId,
      checked: EMPTY_COUNTS,
      checkedItems,
      whatCouldNotBeChecked: unchecked,
      violations,
      inputDigest,
    });
  }
  const wfStats = evaluateWorkflowRules({
    rules: input.workflowRules,
    workflows: input.workflows,
    violations,
    unchecked,
    checkedItems,
  });
  if (input.assets.length > 0 || input.observedAssets.length > 0) {
    evaluateAssets({
      declared: input.assets,
      observed: input.observedAssets,
      violations,
      checkedItems,
    });
  }
  const ffiStats = evaluateFfiAndLibs({
    manifest: input.ffiFunctions,
    tsDeclaration: input.tsDeclaration,
    rustExtern: input.rustExtern,
    wasmModule: input.wasmModule,
    wasmBytes: artifacts?.wasmBytes,
    nativeLibraries: input.nativeLibraries,
    violations,
    unchecked,
    checkedItems,
  });
  const totalChecked =
    input.workflowRules.length +
    input.assets.length +
    input.ffiFunctions.length +
    input.nativeLibraries.length;
  if (totalChecked === 0 || checkedItems.length === 0) {
    violations.push({
      code: "zero-checked-items",
      surface: "input",
      target: "<input>",
      message: "Zero items were checked",
    });
  }
  return buildVerdict({
    seamId: input.seamId,
    checked: {
      workflowRules: input.workflowRules.length,
      workflows: wfStats.workflowsChecked,
      jobs: wfStats.jobsChecked,
      assets: input.assets.length,
      ffiFunctions: input.ffiFunctions.length,
      tsDeclarations: ffiStats.tsDeclarations,
      rustDeclarations: ffiStats.rustDeclarations,
      wasmModules: ffiStats.wasmModules,
      nativeLibraries: ffiStats.nativeLibraries,
      controls: controlCount,
    },
    checkedItems,
    whatCouldNotBeChecked: unchecked,
    violations,
    inputDigest,
  });
};

export const evaluateWorkflowAssetSeam = (
  raw: unknown
): WorkflowAssetVerdict => {
  const decoded = decodeWorkflowAssetInput(raw);
  if (Result.isFailure(decoded)) {
    const seamId =
      isPlainRecord(raw) &&
      Rec.has(raw, "seamId") &&
      isNonBlankWellFormed(raw["seamId"])
        ? raw["seamId"]
        : "<input>";
    return refuseWithSeamId(decoded.failure, seamId);
  }
  return evaluateDecoded(decoded.success, undefined, 0);
};

export const evaluateWorkflowAssetSeamWithArtifacts = (input: {
  readonly input: unknown;
  readonly artifacts?: WorkflowAssetArtifacts | undefined;
}): WorkflowAssetVerdict => {
  const decoded = decodeWorkflowAssetInput(input.input);
  if (Result.isFailure(decoded)) {
    const seamId =
      isPlainRecord(input.input) &&
      Rec.has(input.input, "seamId") &&
      isNonBlankWellFormed(input.input["seamId"])
        ? input.input["seamId"]
        : "<input>";
    return refuseWithSeamId(decoded.failure, seamId);
  }
  return evaluateDecoded(decoded.success, input.artifacts, 0);
};

export const evaluateWorkflowAssetSeamJson = (
  raw: string
): WorkflowAssetVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return refuseWorkflowAssetSeam(parsed.failure.message);
  }
  return evaluateWorkflowAssetSeam(parsed.success);
};

export const evaluateWorkflowAssetControls = (input: {
  readonly baseline: unknown;
  readonly requiredRules: ReadonlyArray<WorkflowAssetViolationCode>;
  readonly controls: ReadonlyArray<WorkflowAssetControl>;
  readonly artifacts?: WorkflowAssetArtifacts | undefined;
}): WorkflowAssetVerdict => {
  const baseDecoded = decodeWorkflowAssetInput(input.baseline);
  if (Result.isFailure(baseDecoded)) {
    return refuseWorkflowAssetSeam(baseDecoded.failure);
  }
  const baseVerdict = evaluateDecoded(
    baseDecoded.success,
    input.artifacts,
    input.controls.length
  );
  const violations: Array<WorkflowAssetFinding> = [...baseVerdict.violations];
  const baseDigest = baseVerdict.inputDigest;
  const seenIds = new Set<string>();
  const seenMutants = new Set<string>();
  const coveredRules = new Set<WorkflowAssetViolationCode>();
  for (const ctrl of input.controls) {
    if (seenIds.has(ctrl.controlId)) {
      violations.push({
        code: "control-duplicate",
        surface: "control",
        target: ctrl.controlId,
        message: `Duplicate planted controlId '${ctrl.controlId}'`,
      });
      continue;
    }
    seenIds.add(ctrl.controlId);
    const mutDecoded = decodeWorkflowAssetInput(ctrl.mutatedInput);
    if (Result.isFailure(mutDecoded)) {
      violations.push({
        code: "invalid-input",
        surface: "control",
        target: ctrl.controlId,
        message: `Planted control '${ctrl.controlId}' mutatedInput invalid: ${mutDecoded.failure}`,
      });
      continue;
    }
    const mutDigest = computeInputDigest(mutDecoded.success);
    if (mutDigest === baseDigest) {
      violations.push({
        code: "control-noop",
        surface: "control",
        target: ctrl.controlId,
        message: `Planted control '${ctrl.controlId}' makes no change to baseline input`,
      });
      continue;
    }
    const mutKey = `${ctrl.ruleCode}:${mutDigest}`;
    if (seenMutants.has(mutKey)) {
      violations.push({
        code: "control-duplicate",
        surface: "control",
        target: ctrl.controlId,
        message: `Planted control '${ctrl.controlId}' duplicates an earlier control mutation for '${ctrl.ruleCode}'`,
      });
      continue;
    }
    seenMutants.add(mutKey);
    const forwardArtifacts =
      input.artifacts?.wasmBytes !== undefined &&
      mutDecoded.success.wasmModule?.path ===
        baseDecoded.success.wasmModule?.path &&
      mutDecoded.success.wasmModule?.base64 === undefined &&
      mutDecoded.success.wasmModule?.exports === undefined
        ? input.artifacts
        : undefined;
    const mutVerdict = evaluateDecoded(mutDecoded.success, forwardArtifacts, 0);
    if (mutVerdict.accepted) {
      violations.push({
        code: "control-unnoticed",
        surface: "control",
        target: ctrl.controlId,
        expected: ctrl.ruleCode,
        actual: "accepted",
        message: `Planted control '${ctrl.controlId}' was not noticed by any rule`,
      });
      continue;
    }
    const codes = new Set(Arr.map(mutVerdict.violations, (v) => v.code));
    if (!codes.has(ctrl.ruleCode) || codes.size !== 1) {
      violations.push({
        code: "control-wrong-rule",
        surface: "control",
        target: ctrl.controlId,
        expected: ctrl.ruleCode,
        actual: Arr.join(sortStrings([...codes]), ","),
        message: `Planted control '${ctrl.controlId}' was noticed by wrong rule(s): ${Arr.join(sortStrings([...codes]), ",")}`,
      });
      continue;
    }
    coveredRules.add(ctrl.ruleCode);
  }
  const requiredSorted = Arr.sort(
    Arr.dedupe(input.requiredRules),
    Order.String
  );
  for (const rule of requiredSorted) {
    if (!coveredRules.has(rule)) {
      violations.push({
        code: "control-missing",
        surface: "control",
        target: rule,
        expected: rule,
        actual: "absent",
        message: `No valid planted control covers rule '${rule}'`,
      });
    }
  }
  return buildVerdict({
    seamId: baseVerdict.seamId,
    checked: { ...baseVerdict.checked, controls: input.controls.length },
    checkedItems: baseVerdict.checkedItems,
    whatCouldNotBeChecked: baseVerdict.whatCouldNotBeChecked,
    violations,
    inputDigest: baseDigest,
  });
};
