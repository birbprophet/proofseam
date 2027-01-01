import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  classifyWithPreset,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
} from "./ast-walker.ts";
import {
  type JsParseResult,
  parseSourceSync,
  resolveJsxFallback,
} from "./js-parse.ts";
import { AnalyzeLang } from "./rust-std-analyze.ts";
import {
  analyzeZeroMagicConstantSource,
  type ZeroMagicConstantFinding,
} from "./zero-magic-constant.ts";

export interface DiagnosticInput {
  readonly source: string;
  readonly filename: string;
  readonly lang?: AnalyzeLang | undefined;
  readonly mathPaths?: ReadonlyArray<string> | undefined;
  readonly governedConfigModules?: ReadonlyArray<string> | undefined;
  readonly liveStateCalls?: ReadonlyArray<string> | undefined;
  readonly parsed?: JsParseResult | undefined;
  readonly obligationWorkLimit?: number | undefined;
}

type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };

const isRec = (v: unknown): v is Record<string, AstVal> =>
  typeof v === "object" && v !== null;
const strProp = (v: unknown, k: string): string | null =>
  isRec(v) && typeof v[k] === "string" ? v[k] : null;
const identOf = (v: unknown): string | null =>
  strProp(v, "type") === "Identifier" ? strProp(v, "name") : null;
const memberChain = (v: unknown): ReadonlyArray<string> | null => {
  const id = identOf(v);
  if (id !== null) return [id];
  if (!isRec(v) || v["type"] !== "MemberExpression" || v["computed"] === true)
    return null;
  const obj = memberChain(v["object"]);
  const prop = identOf(v["property"]);
  return obj !== null && prop !== null ? [...obj, prop] : null;
};
const stripGlobal = (chain: ReadonlyArray<string>) =>
  chain[0] === "globalThis" || chain[0] === "window" || chain[0] === "self"
    ? chain.slice(1)
    : chain;

const lineForOffset = (starts: ReadonlyArray<number>, offset: number) => {
  let [lo, hi] = [0, starts.length - 1];
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if ((starts[mid] ?? 0) <= offset) lo = mid + 1;
    else hi = mid - 1;
  }
  return Math.max(1, hi + 1);
};

const DATE_RE = /\bDate\b/u;
const MATH_RE = /\bMath\b/u;
const RANDOM_RE = /\brandom\b/u;
const PERF_RE = /\b(?:performance|perf_hooks)\b/u;
const NOW_RE = /\b(?:now|timeOrigin)\b/u;
const PROCESS_RE = /\bprocess\b/u;
const HRTIME_RE = /\bhrtime\b/u;
const CRYPTO_RE = /\bcrypto\b/u;
const CRYPTO_RNG_RE =
  /\b(?:randomUUID|getRandomValues|randomInt|randomFillSync|randomFill|generateKeySync)\b/u;
const GLOBAL_ND_RE = /\b(?:globalThis|window|self|global)\b/u;
const REFLECT_RE = /\bReflect\b/u;
const DIRECT_OBL_RE =
  /\b(?:Verify|exploreModel|checkTape|checkTapeProof|FastCheck|fast-check)\b/u;
const FC_RE = /\bfc\b/u;
const FC_MEMBER_RE = /\b(?:property|asyncProperty|assert|check|pre)\b/u;
const GEN_RE = /\bgen\b/u;
const PROP_RE = /\bprop\b/u;

const mayHaveNonEffectNdText = (s: string): boolean =>
  DATE_RE.test(s) ||
  REFLECT_RE.test(s) ||
  (MATH_RE.test(s) && (RANDOM_RE.test(s) || Str.includes("[")(s))) ||
  (PERF_RE.test(s) && (NOW_RE.test(s) || Str.includes("[")(s))) ||
  (PROCESS_RE.test(s) && (HRTIME_RE.test(s) || Str.includes("[")(s))) ||
  (CRYPTO_RE.test(s) && (CRYPTO_RNG_RE.test(s) || Str.includes("[")(s))) ||
  (Str.includes("[")(s) && GLOBAL_ND_RE.test(s));

const mayHaveOblText = (s: string): boolean =>
  DIRECT_OBL_RE.test(s) ||
  (FC_RE.test(s) && (FC_MEMBER_RE.test(s) || Str.includes("[")(s))) ||
  (GEN_RE.test(s) && PROP_RE.test(s));

const DX_SCAN_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    "CallExpression",
    "ExportDefaultSpecifier",
    "ExportNamespaceSpecifier",
    "ExportSpecifier",
    "Identifier",
    "ImportDefaultSpecifier",
    "ImportNamespaceSpecifier",
    "ImportSpecifier",
    "Literal",
    "MemberExpression",
    "NewExpression",
    "Property",
    "TSExternalModuleReference",
    "TSImportEqualsDeclaration",
    "TSQualifiedName",
    "TemplateElement",
  ],
  preset: TS_JS_WALKER_PRESET,
});

const makeFinding = (
  file: string,
  line: number,
  code: C.ProofseamDiagnosticCode
): C.DiagnosticFinding => ({
  code,
  severity: "error",
  file,
  line,
  message: C.DIAGNOSTIC_REGISTRY.get(code)?.title ?? code,
});

const sortFindings = (out: ReadonlyArray<C.DiagnosticFinding>) =>
  A.sort(
    Order.mapInput(Order.Number, (f: C.DiagnosticFinding) => f.line ?? 0)
  )(out);

const AnalyzeErrorCode = S.Literals([
  "invalid-key",
  "invalid-preview",
  "invalid-baseline-mode",
  "invalid-operation",
  "conflicting-operation",
  "invalid-scope",
  "invalid-lang",
  "io",
]);
type AnalyzeErrorCode = typeof AnalyzeErrorCode.Type;

export class AnalyzeError extends S.TaggedError<
  AnalyzeError,
  { readonly brand: unique symbol }
>()("AnalyzeError", { code: AnalyzeErrorCode, message: S.String }) {}

export type AnalyzeOperation = "preview" | "check" | "init" | "update";

export type RunAnalyzeInput = C.SourceScope &
  RunAnalyzeOperation & {
    readonly lang?: AnalyzeLang | undefined;
  };

type RunAnalyzeOperation =
  | {
      readonly cwd: string;
      readonly operation: "preview";
      readonly preview?: undefined;
      readonly baselineMode?: undefined;
    }
  | {
      readonly cwd: string;
      readonly operation: "check";
      readonly preview?: undefined;
      readonly baselineMode?: undefined;
    }
  | {
      readonly cwd: string;
      readonly operation: "init" | "update";
      readonly preview?: undefined;
      readonly baselineMode?: undefined;
    }
  | {
      readonly cwd: string;
      readonly operation?: undefined;
      readonly preview: true;
      readonly baselineMode?: undefined;
    }
  | {
      readonly cwd: string;
      readonly operation?: undefined;
      readonly preview?: false | undefined;
      readonly baselineMode?: "init" | "update" | undefined;
    };

export const resolveAnalyzeOperation = (o: {
  readonly operation?: unknown;
  readonly preview?: unknown;
  readonly baselineMode?: unknown;
}): E.Effect<AnalyzeOperation, AnalyzeError> => {
  const fail = (code: AnalyzeErrorCode, message: string) =>
    E.fail(AnalyzeError.make({ code, message }));
  const shown = (x: unknown) => (typeof x === "string" ? x : typeof x);
  const keys: ReadonlyArray<string> = Object.getOwnPropertyNames(o);
  for (const key of keys)
    if (key === "__proto__" || key === "constructor" || key === "prototype")
      return fail("invalid-key", `Invalid analyze key: ${key}`);
  if (o.preview !== undefined && typeof o.preview !== "boolean")
    return fail("invalid-preview", `Invalid preview: ${shown(o.preview)}`);
  const bm = o.baselineMode;
  if (bm !== undefined && bm !== "init" && bm !== "update")
    return fail("invalid-baseline-mode", `Invalid baseline mode: ${shown(bm)}`);
  const op = o.operation;
  if (
    op !== undefined &&
    op !== "preview" &&
    op !== "check" &&
    op !== "init" &&
    op !== "update"
  )
    return fail("invalid-operation", `Invalid operation: ${shown(op)}`);
  const preview = o.preview === true;
  const write = bm ?? (op === "init" || op === "update" ? op : undefined);
  if ((preview || op === "preview") && write !== undefined)
    return fail(
      "conflicting-operation",
      "Mutually exclusive: --preview cannot be combined with --baseline init/update"
    );
  if (
    (op === "preview" && o.preview === false) ||
    (op === "check" && (preview || write !== undefined)) ||
    ((op === "init" || op === "update") && bm !== undefined && bm !== op)
  )
    return fail(
      "conflicting-operation",
      "Conflicting analyze operation: --preview, check, and --baseline init/update are mutually exclusive"
    );
  return E.succeed(op ?? (preview ? "preview" : (write ?? "check")));
};

const SourceScopeInput = S.Struct({
  include: S.optionalKey(C.SourceGlobs),
  exclude: S.optionalKey(C.SourceGlobs),
});

export const AnalysisReport = S.Struct({
  mode: S.optionalKey(S.Literal("check")),
  preview: S.optionalKey(S.Literal(false)),
  dryRun: S.optionalKey(S.Literal(false)),
  fix: S.optionalKey(S.Literal(false)),
  regressions: S.optionalKey(S.Array(S.Never)),
  baseline: S.optionalKey(
    S.Struct({
      path: S.String,
      action: S.Literal("none"),
      existed: S.Boolean,
      read: S.Literal(false),
      wrote: S.Literal(false),
    })
  ),
  tool: S.Literal("proofseam-witness"),
  command: S.Literal("analyze"),
  ok: S.Boolean,
  message: S.String,
  scannedFiles: S.Int,
  lang: S.optionalKey(AnalyzeLang),
  scope: S.optionalKey(SourceScopeInput),
  findings: S.Array(
    S.Struct({
      code: C.ProofseamDiagnosticCode,
      severity: S.Literals(["error", "warning"]),
      file: S.String,
      line: S.optionalKey(S.Int),
      refusal: S.optionalKey(S.Literal(true)),
      message: S.String,
    })
  ),
});
export type AnalysisReport = typeof AnalysisReport.Type;

const scopeError = (message: string) =>
  AnalyzeError.make({ code: "invalid-scope", message });

const makeScanHandlers = (
  seen: Set<string>,
  unsafeOffsets: Array<number>,
  markComputed: () => void
) => ({
  CallExpression: (node: JsNode) => {
    const raw = memberChain(node["callee"]);
    const chain = raw ? stripGlobal(raw) : null;
    if (chain) {
      const name = A.join(chain, ".");
      if (name === "eval" || name === "Function")
        unsafeOffsets.push(
          typeof node["start"] === "number" ? node["start"] : 0
        );
    }
  },
  Identifier: (node: JsNode) => {
    if (typeof node["name"] === "string") seen.add(node["name"]);
  },
  Literal: (node: JsNode) => {
    if (typeof node["value"] === "string") seen.add(node["value"]);
  },
  MemberExpression: (node: JsNode) => {
    if (node["computed"] === true) markComputed();
  },
  NewExpression: (node: JsNode) => {
    const raw = memberChain(node["callee"]);
    const chain = raw ? stripGlobal(raw) : null;
    if (chain && A.join(chain, ".") === "Function")
      unsafeOffsets.push(typeof node["start"] === "number" ? node["start"] : 0);
  },
  Property: (node: JsNode) => {
    if (node["computed"] === true) markComputed();
  },
  TemplateElement: (node: JsNode) => {
    const val = node["value"];
    if (isRec(val) && typeof val["cooked"] === "string")
      seen.add(val["cooked"]);
  },
});

const parseJsInput = (args: {
  readonly filename: string;
  readonly source: string;
  readonly parsed?: JsParseResult | undefined;
}): JsParseResult =>
  args.parsed === undefined
    ? parseSourceSync({
        filename: args.filename,
        source: args.source,
      })
    : resolveJsxFallback({
        filename: args.filename,
        source: args.source,
        parsed: args.parsed,
      });

const collectZeroMagicFindings = (
  i: DiagnosticInput,
  mathPaths: ReadonlyArray<string>
): ReadonlyArray<ZeroMagicConstantFinding> => {
  const policy = C.resolveZeroMagicConstantPolicy({
    mathPaths,
    ...(i.governedConfigModules === undefined
      ? {}
      : { governedConfigModules: i.governedConfigModules }),
    ...(i.liveStateCalls === undefined
      ? {}
      : { liveStateCalls: i.liveStateCalls }),
  });
  return analyzeZeroMagicConstantSource({
    file: i.filename,
    source: i.source,
    policy,
    ...(i.parsed === undefined ? {} : { parsed: i.parsed }),
  });
};

const formatMagicFinding = (finding: ZeroMagicConstantFinding) => {
  const line = finding.line ?? finding.span?.line ?? 1;
  const exprPart =
    finding.expression === undefined ? "" : ` (${finding.expression})`;
  const colPart =
    finding.column === undefined ? "" : `:${String(finding.column)}`;
  const msg = `[${finding.code}]${exprPart}${colPart}: ${finding.message}`;
  const key = `${String(line)}:${String(finding.column ?? 0)}:${finding.code}:${finding.expression ?? ""}`;
  return { line, msg, key };
};

const appendUnhandledFindings = (args: {
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
  readonly starts: ReadonlyArray<number>;
  readonly filename: string;
  readonly seen: Set<string>;
  readonly out: Array<C.DiagnosticFinding>;
}) => {
  for (const u of args.unhandled) {
    const line = u.line ?? lineForOffset(args.starts, u.start ?? 0);
    const key = `${String(line)}:PROOFSEAM_ANALYZER_REFUSAL:${u.kind}`;
    if (args.seen.has(key)) continue;
    args.seen.add(key);
    args.out.push({
      code: "PROOFSEAM_ANALYZER_REFUSAL",
      severity: "error",
      file: args.filename,
      line,
      message: `[unhandled-ast-node]: Unhandled AST node (${u.kind})`,
    });
  }
};

const appendBudgetFinding = (args: {
  readonly starts: ReadonlyArray<number>;
  readonly offset: number;
  readonly code: C.ProofseamDiagnosticCode;
  readonly budget: { readonly workLimit: number; readonly steps: number };
  readonly filename: string;
  readonly seen: Set<string>;
  readonly out: Array<C.DiagnosticFinding>;
}) => {
  const line = lineForOffset(args.starts, args.offset);
  const key = `${String(line)}:${args.code}:budget:${String(args.budget.workLimit)}:${String(args.budget.steps)}`;
  if (args.seen.has(key)) return;
  args.seen.add(key);
  args.out.push({
    code: args.code,
    severity: "error",
    file: args.filename,
    line,
    refusal: true,
    message: C.formatObligationBudgetMessage(args.budget),
  });
};

const pushRefusal = (args: {
  readonly seen: Set<string>;
  readonly out: Array<C.DiagnosticFinding>;
  readonly file: string;
  readonly line: number;
  readonly message: string;
  readonly key: string;
}) => {
  if (args.seen.has(args.key)) return;
  args.seen.add(args.key);
  args.out.push({
    code: "PROOFSEAM_UNRESOLVED_OBLIGATION",
    severity: "error",
    file: args.file,
    line: args.line,
    refusal: true,
    message: args.message,
  });
};

export const dxAnalyzeOps = {
  isRec,
  lineForOffset,
  mayHaveNonEffectNdText,
  mayHaveOblText,
  DX_SCAN_CLASSIFICATION,
  makeFinding,
  sortFindings,
  SourceScopeInput,
  scopeError,
  makeScanHandlers,
  parseJsInput,
  collectZeroMagicFindings,
  formatMagicFinding,
  appendUnhandledFindings,
  appendBudgetFinding,
  pushRefusal,
};
