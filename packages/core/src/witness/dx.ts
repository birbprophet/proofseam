import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import { leanAdmitTacticLines } from "./admit-scan.ts";
import {
  classifyWithPreset,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";
import {
  type JsParseResult,
  parseSourceSync,
  resolveJsxFallback,
} from "./js-parse.ts";
import {
  hasNondeterminismPotential,
  nondeterminismOffsets,
} from "./nondeterminism.ts";
import {
  analyzeObligations,
  type ObligationFindingKind,
} from "./obligation-tautology.ts";
import {
  AnalyzeLang,
  collectRustStdDiagnostics,
  shouldSkipRelForLang,
  skipDirsForLang,
  sourceReForLang,
} from "./rust-std-analyze.ts";
import { analyzeZeroMagicConstantSource } from "./zero-magic-constant.ts";

const JS_RE = /\.[cm]?[jt]sx?$/;

const WS_Y = /[ \t\r\n]+/y;
const LINE_CMT_Y = /--[^\n]*/y;
const BLK_OPEN_Y = /\/-[-!]?/y;
const BLK_STEP_G = /\/-|-\//g;
const RAW_OPEN_Y = /r(#*)"/y;
const INTERP_OPEN_Y = /(?:[\p{L}_][\p{L}\p{N}_']*|«[^»\n]*»)!"/uy;
const INTERPOLATORS = new Set([
  "s",
  "m",
  "f",
  "v",
  "println",
  "reportIssue",
  "reportDbgIssue",
  "reportEMatchIssue",
]);
const traced = new Set(["trace", "trace_goal", "Macro.trace"]);
const messages = new Map([
  ["throwErrorAt", 1],
  ["throwNamedError", 1],
  ["throwNamedErrorAt", 2],
  ["logNamedError", 1],
  ["logNamedErrorAt", 2],
  ["logNamedWarning", 1],
  ["logNamedWarningAt", 2],
]);
const messageArgument = (
  tokens: ReadonlyArray<LeanToken>,
  depth: number,
  atLineStart: boolean
) => {
  if (atLineStart) return false;
  let args = 0;
  for (let i = tokens.length - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (!t || t.depth < depth) break;
    if (t.depth > depth) continue;
    const need = messages.get(t.text);
    if (need !== undefined) return args === need;
    if (
      t.lineStart ||
      t.kind === "str" ||
      t.text === ";" ||
      t.text === "=" ||
      t.text === "," ||
      args >= 2
    )
      break;
    args += 1;
  }
  return false;
};
const INTERP_TXT_Y = /[^"\\{]+/y;
const STR_Y = /"((?:\\[\s\S]|[^"\\])*)"/y;
const CHAR_Y = /'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^\\'\n])'/uy;
const NUM_Y =
  /(?:0[xX][\da-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d[\d_]*)?)/y;
const ID_Y =
  /(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_']*)(?:\.(?!r#*")(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_']*))*/uy;

export interface LeanToken {
  readonly text: string;
  readonly kind: "id" | "str" | "other";
  readonly lineStart: boolean;
  readonly depth: number;
  readonly line: number;
  readonly col: number;
  readonly offset: number;
}

export interface LeanScanResult {
  readonly tokens: ReadonlyArray<LeanToken>;
  readonly closed: boolean;
  readonly unclosedLine?: number | undefined;
}

const at = (re: RegExp, src: string, i: number) => {
  re.lastIndex = i;
  return re.exec(src);
};

const scanBlockComment = (src: string, start: number, openLen: number) => {
  let depth = 1;
  let pos = start + openLen;
  while (depth > 0) {
    const m = at(BLK_STEP_G, src, pos);
    if (!m) return -1;
    depth += Str.startsWith("/-")(m[0]) ? 1 : -1;
    pos = BLK_STEP_G.lastIndex;
  }
  return pos;
};

const scanRawString = (src: string, start: number) => {
  const m = at(RAW_OPEN_Y, src, start);
  if (!m) return undefined;
  const close = `"${m[1] ?? ""}`;
  const bodyStart = RAW_OPEN_Y.lastIndex;
  const closeRe = new RegExp(close, "g");
  closeRe.lastIndex = bodyStart;
  const hit = closeRe.exec(src);
  if (!hit) return { end: -1, text: "" } as const;
  return {
    end: hit.index + close.length,
    text: Str.slice(bodyStart, hit.index)(src),
  } as const;
};

const scanInterpString = (src: string, start: number): number => {
  let j = start;
  let dep = 0;
  const n = src.length;
  while (j < n) {
    if (dep === 0) {
      if (at(INTERP_TXT_Y, src, j)) {
        j = INTERP_TXT_Y.lastIndex;
        continue;
      }
      const c = src[j] ?? "";
      if (c === "\\") {
        if (j + 1 >= n) return -1;
        j += 2;
      } else if (c === '"') return j + 1;
      else if (c === "{") {
        dep = 1;
        j += 1;
      } else j += 1;
      continue;
    }
    const c = src[j] ?? "";
    if (at(WS_Y, src, j)) j = WS_Y.lastIndex;
    else if (at(LINE_CMT_Y, src, j)) j = LINE_CMT_Y.lastIndex;
    else {
      const bm = at(BLK_OPEN_Y, src, j);
      if (bm) {
        const end = scanBlockComment(src, j, bm[0].length);
        if (end < 0) return -1;
        j = end;
        continue;
      }
      if (at(INTERP_OPEN_Y, src, j)) {
        const end = scanInterpString(src, INTERP_OPEN_Y.lastIndex);
        if (end < 0) return -1;
        j = end;
        continue;
      }
      const raw = c === "r" ? scanRawString(src, j) : undefined;
      if (raw) {
        if (raw.end < 0) return -1;
        j = raw.end;
        continue;
      }
      if (c === '"') {
        if (!at(STR_Y, src, j)) return -1;
        j = STR_Y.lastIndex;
        continue;
      }
      if (c === "'" && at(CHAR_Y, src, j)) {
        j = CHAR_Y.lastIndex;
        continue;
      }
      if (at(NUM_Y, src, j)) j = NUM_Y.lastIndex;
      else if (at(ID_Y, src, j)) j = ID_Y.lastIndex;
      else {
        if (c === "{") dep += 1;
        else if (c === "}") dep -= 1;
        j += 1;
      }
    }
  }
  return -1;
};

export const scanLeanTokens = (src: string): LeanScanResult => {
  const tokens: Array<LeanToken> = [];
  const n = src.length;
  let [i, line, col, depth, lineStart, closed] = [0, 1, 0, 0, true, true];
  let unclosedLine: number | undefined;
  const advancePos = (from: number, to: number) => {
    let sawNl = false;
    for (let k = from; k < to; k += 1) {
      if (src[k] === "\n") {
        line += 1;
        col = 0;
        sawNl = true;
      } else col += 1;
    }
    return sawNl;
  };
  const push = (
    text: string,
    kind: LeanToken["kind"],
    startLine: number,
    startCol: number,
    startOffset: number
  ) => {
    tokens.push({
      text,
      kind,
      lineStart,
      depth,
      line: startLine,
      col: startCol,
      offset: startOffset,
    });
    lineStart = false;
    if (kind === "str") return;
    if (text === "(" || text === "[" || text === "{") depth += 1;
    else if (text === ")" || text === "]" || text === "}")
      depth = Math.max(0, depth - 1);
  };
  while (i < n) {
    if (at(WS_Y, src, i)) {
      const next = WS_Y.lastIndex;
      if (advancePos(i, next)) lineStart = true;
      i = next;
      continue;
    }
    if (at(LINE_CMT_Y, src, i)) {
      const next = LINE_CMT_Y.lastIndex;
      advancePos(i, next);
      i = next;
      continue;
    }
    const bm = at(BLK_OPEN_Y, src, i);
    if (bm) {
      const end = scanBlockComment(src, i, bm[0].length);
      if (end < 0) {
        closed = false;
        unclosedLine = line;
        break;
      }
      if (advancePos(i, end)) lineStart = true;
      i = end;
      continue;
    }
    const [startLine, startCol] = [line, col];
    const c = src[i] ?? "";
    const im = at(INTERP_OPEN_Y, src, i);
    if (im) {
      const bodyStart = INTERP_OPEN_Y.lastIndex;
      const end = scanInterpString(src, bodyStart);
      if (end < 0) {
        closed = false;
        unclosedLine = startLine;
        break;
      }
      push(Str.slice(bodyStart, end - 1)(src), "str", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    const raw = c === "r" ? scanRawString(src, i) : undefined;
    if (raw) {
      if (raw.end < 0) {
        closed = false;
        unclosedLine = startLine;
        break;
      }
      push(raw.text, "str", startLine, startCol, i);
      advancePos(i, raw.end);
      i = raw.end;
      continue;
    }
    if (c === '"') {
      const sm = at(STR_Y, src, i);
      if (!sm) {
        closed = false;
        unclosedLine = startLine;
        break;
      }
      const end = STR_Y.lastIndex;
      push(sm[1] ?? "", "str", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    if (c === "'" && at(CHAR_Y, src, i)) {
      const end = CHAR_Y.lastIndex;
      push(Str.slice(i, end)(src), "other", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    const nm = at(NUM_Y, src, i);
    if (nm) {
      const end = NUM_Y.lastIndex;
      push(nm[0], "other", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    const idm = at(ID_Y, src, i);
    if (idm) {
      const end = ID_Y.lastIndex;
      push(idm[0], "id", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    push(c, "other", startLine, startCol, i);
    advancePos(i, i + 1);
    i += 1;
  }
  return { tokens, closed, unclosedLine };
};

const scanLeanInterp = (src: string): LeanScanResult => {
  const frames: Array<{
    depth: number;
    line: number;
    col: number;
    offset: number;
    lineStart: boolean;
    start: number;
    index: number;
    expand: boolean;
  }> = [];
  let literal = false;
  const tokens: Array<LeanToken> = [];
  const n = src.length;
  let [i, line, col, depth, lineStart, closed] = [0, 1, 0, 0, true, true];
  let unclosedLine: number | undefined;
  const advancePos = (from: number, to: number) => {
    let sawNl = false;
    for (let k = from; k < to; k += 1) {
      if (src[k] === "\n") {
        line += 1;
        col = 0;
        sawNl = true;
      } else col += 1;
    }
    return sawNl;
  };
  const push = (
    text: string,
    kind: LeanToken["kind"],
    startLine: number,
    startCol: number,
    tokOffset: number
  ) => {
    tokens.push({
      text,
      kind,
      lineStart,
      depth,
      line: startLine,
      col: startCol,
      offset: tokOffset,
    });
    lineStart = false;
    if (kind === "str") return;
    if (text === "(" || text === "[" || text === "{") depth += 1;
    else if (text === ")" || text === "]" || text === "}")
      depth = Math.max(0, depth - 1);
  };
  while (i < n) {
    const frame = frames.at(-1);
    if (frame && literal) {
      const from = i;
      while (i < n && src[i] !== '"' && src[i] !== "{") {
        if (at(INTERP_TXT_Y, src, i)) i = INTERP_TXT_Y.lastIndex;
        else i += 2;
      }
      advancePos(from, i);
      if (i >= n) break;
      literal = false;
      if (src[i] === '"') {
        frames.pop();
        if (frame.expand) push("", "str", line, col, i);
        else {
          tokens.length = frame.index;
          lineStart = frame.lineStart;
          push(
            Str.slice(frame.start, i)(src),
            "str",
            frame.line,
            frame.col,
            frame.offset
          );
        }
        advancePos(i, i + 1);
        i += 1;
        continue;
      }
    } else if (frame && src[i] === "}" && depth === frame.depth + 1)
      literal = true;
    if (at(WS_Y, src, i)) {
      const next = WS_Y.lastIndex;
      if (advancePos(i, next)) lineStart = true;
      i = next;
      continue;
    }
    if (at(LINE_CMT_Y, src, i)) {
      const next = LINE_CMT_Y.lastIndex;
      advancePos(i, next);
      i = next;
      continue;
    }
    const bm = at(BLK_OPEN_Y, src, i);
    if (bm) {
      const end = scanBlockComment(src, i, bm[0].length);
      if (end < 0) {
        closed = false;
        unclosedLine = line;
        break;
      }
      if (advancePos(i, end)) lineStart = true;
      i = end;
      continue;
    }
    const [startLine, startCol] = [line, col];
    const c = src[i] ?? "";
    const prev = tokens.at(-1);
    const prefix = tokens.at(-2);
    const bang =
      prev?.text === "!" &&
      prefix?.kind === "id" &&
      !Str.includes(".")(prefix.text) &&
      prefix.line === prev.line &&
      prefix.col + prefix.text.length === prev.col &&
      prev.line === startLine &&
      prev.col + 1 === startCol
        ? prefix
        : undefined;
    const expand =
      (bang !== undefined && INTERPOLATORS.has(bang.text)) ||
      (prev?.kind === "id" && prev.text === "throwError") ||
      prev?.text === "dbg_trace" ||
      (prev?.text === "]" && traced.has(tokens.at(-4)?.text ?? "")) ||
      messageArgument(tokens, depth, lineStart);
    if (c === '"' && (bang !== undefined || expand)) {
      frames.push({
        depth,
        line: bang ? bang.line : line,
        col: bang ? bang.col : col,
        offset: bang ? bang.offset : i,
        lineStart: bang ? bang.lineStart : lineStart,
        start: i + 1,
        index: tokens.length - (bang ? 2 : 0),
        expand,
      });
      literal = true;
      advancePos(i, i + 1);
      i += 1;
      continue;
    }
    const raw = c === "r" ? scanRawString(src, i) : undefined;
    if (raw) {
      if (raw.end < 0) {
        closed = false;
        unclosedLine = startLine;
        break;
      }
      push(raw.text, "str", startLine, startCol, i);
      advancePos(i, raw.end);
      i = raw.end;
      continue;
    }
    if (c === '"') {
      const sm = at(STR_Y, src, i);
      if (!sm) {
        closed = false;
        unclosedLine = startLine;
        break;
      }
      const end = STR_Y.lastIndex;
      push(sm[1] ?? "", "str", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    if (c === "'" && at(CHAR_Y, src, i)) {
      const end = CHAR_Y.lastIndex;
      push(Str.slice(i, end)(src), "other", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    const nm = at(NUM_Y, src, i);
    if (nm) {
      const end = NUM_Y.lastIndex;
      push(nm[0], "other", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    const idm = at(ID_Y, src, i);
    if (idm) {
      const end = ID_Y.lastIndex;
      push(idm[0], "id", startLine, startCol, i);
      advancePos(i, end);
      i = end;
      continue;
    }
    push(c, "other", startLine, startCol, i);
    advancePos(i, i + 1);
    i += 1;
  }
  const outer = frames[0];
  if (outer) return { tokens, closed: false, unclosedLine: outer.line };
  return { tokens, closed, unclosedLine };
};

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
const lineOffsets = (src: string): ReadonlyArray<number> => {
  const out = [0];
  for (const match of Str.matchAll(src, /\r\n|[\n\r\u2028\u2029]/gu))
    out.push((match.index ?? 0) + match[0].length);
  return out;
};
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
const EFFECT_RUN_RE =
  /\b(?:runSync|runPromise|runFork|runSyncExit|runPromiseExit|runCallback)(?:With)?\b/u;
const mayHaveNdText = (s: string): boolean =>
  DATE_RE.test(s) ||
  REFLECT_RE.test(s) ||
  (MATH_RE.test(s) && (RANDOM_RE.test(s) || Str.includes("[")(s))) ||
  (PERF_RE.test(s) && (NOW_RE.test(s) || Str.includes("[")(s))) ||
  (PROCESS_RE.test(s) && (HRTIME_RE.test(s) || Str.includes("[")(s))) ||
  (CRYPTO_RE.test(s) && (CRYPTO_RNG_RE.test(s) || Str.includes("[")(s))) ||
  (Str.includes("[")(s) && GLOBAL_ND_RE.test(s)) ||
  EFFECT_RUN_RE.test(s);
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

export interface JsProgramScanResult {
  readonly hasNd: boolean;
  readonly unsafeOffsets: ReadonlyArray<number>;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
}

export const scanJsProgram = (root: unknown): JsProgramScanResult =>
  scanProgram(root, []);

const scanProgram = (
  root: unknown,
  unsafeOffsets: Array<number>
): JsProgramScanResult => {
  const seen = new Set<string>();
  let hasComputed = false;

  if (!isRec(root) || A.isArray(root))
    return { hasNd: false, unsafeOffsets, unhandled: [] };
  const result = walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: DX_SCAN_CLASSIFICATION,
    handlers: {
      CallExpression: (node) => {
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
      Identifier: (node) => {
        if (typeof node["name"] === "string") seen.add(node["name"]);
      },
      Literal: (node) => {
        if (typeof node["value"] === "string") seen.add(node["value"]);
      },
      MemberExpression: (node) => {
        if (node["computed"] === true) hasComputed = true;
      },
      NewExpression: (node) => {
        const raw = memberChain(node["callee"]);
        const chain = raw ? stripGlobal(raw) : null;
        if (chain && A.join(chain, ".") === "Function")
          unsafeOffsets.push(
            typeof node["start"] === "number" ? node["start"] : 0
          );
      },
      Property: (node) => {
        if (node["computed"] === true) hasComputed = true;
      },
      TemplateElement: (node) => {
        const val = node["value"];
        if (isRec(val) && typeof val["cooked"] === "string")
          seen.add(val["cooked"]);
      },
    },
    root,
  });
  return {
    hasNd: hasNondeterminismPotential(seen, hasComputed),
    unsafeOffsets,
    unhandled: result.unhandled,
  };
};
const stripGlobal = (chain: ReadonlyArray<string>) =>
  chain[0] === "globalThis" || chain[0] === "window" || chain[0] === "self"
    ? chain.slice(1)
    : chain;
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

const OBLIGATION_CODES: Readonly<
  Record<ObligationFindingKind, C.ProofseamDiagnosticCode>
> = {
  "circular-alias": "PROOFSEAM_CIRCULAR_OBLIGATION",
  "constant-obligation": "PROOFSEAM_VACUOUS_OBLIGATION",
  "vacuous-guard": "PROOFSEAM_VACUOUS_OBLIGATION",
  "vacuous-property": "PROOFSEAM_VACUOUS_OBLIGATION",
  unresolved: "PROOFSEAM_UNRESOLVED_OBLIGATION",
};

const GATE_REFUSALS: ReadonlySet<C.ZeroMagicConstantViolationCode> = new Set([
  "analyzer-unavailable",
  "empty-math-scope",
  "invalid-input",
  "unparseable-source",
  "unsupported-target",
]);

interface DiagnosticInput {
  readonly source: string;
  readonly filename: string;
  readonly lang?: AnalyzeLang | undefined;
  readonly mathPaths?: ReadonlyArray<string> | undefined;
  readonly governedConfigModules?: ReadonlyArray<string> | undefined;
  readonly liveStateCalls?: ReadonlyArray<string> | undefined;
  readonly parsed?: JsParseResult | undefined;
  readonly obligationWorkLimit?: number | undefined;
}

export const collectFormulaDiagnostics = (
  i: DiagnosticInput
): ReadonlyArray<C.DiagnosticFinding> => {
  const out: Array<C.DiagnosticFinding> = [];
  const seen = new Set<string>();
  if (
    i.mathPaths === undefined ||
    !A.isReadonlyArrayNonEmpty(i.mathPaths) ||
    !C.isMathPathMatch({ mathPaths: i.mathPaths, file: i.filename })
  )
    return [];
  const policy = C.resolveZeroMagicConstantPolicy({
    mathPaths: i.mathPaths,
    ...(i.governedConfigModules === undefined
      ? {}
      : { governedConfigModules: i.governedConfigModules }),
    ...(i.liveStateCalls === undefined
      ? {}
      : { liveStateCalls: i.liveStateCalls }),
  });
  for (const finding of analyzeZeroMagicConstantSource({
    file: i.filename,
    source: i.source,
    policy,
    ...(i.parsed === undefined ? {} : { parsed: i.parsed }),
  })) {
    const line = finding.line ?? finding.span?.line ?? 1;
    const exprPart =
      finding.expression === undefined ? "" : ` (${finding.expression})`;
    const colPart =
      finding.column === undefined ? "" : `:${String(finding.column)}`;
    const msg = `[${finding.code}]${exprPart}${colPart}: ${finding.message}`;
    const key = `${String(line)}:${String(finding.column ?? 0)}:${finding.code}:${finding.expression ?? ""}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push({
      code: GATE_REFUSALS.has(finding.code)
        ? "PROOFSEAM_ANALYZER_REFUSAL"
        : "PROOFSEAM_MAGIC_CONSTANT",
      severity: "error",
      file: i.filename,
      line,
      message: msg,
    });
  }
  return out;
};

const RESERVED = new Set([
  "sorryAx",
  "ofReduceBool",
  "ofReduceNat",
  "trustCompiler",
  "native_decide",
  "bv_decide",
]);
const reservedName = (text: string) => {
  if (!Str.includes("«")(text) && !Str.includes(".")(text))
    return RESERVED.has(text);
  const [, parts] = splitLeanSegs(text);
  return A.some(parts, (part) => RESERVED.has(part));
};

export const collectDiagnostics = (
  i: DiagnosticInput
): ReadonlyArray<C.DiagnosticFinding> => {
  const out: Array<C.DiagnosticFinding> = [];
  const seen = new Set<string>();
  const refuse = (line = 1, message = "Unresolved proof obligation") => {
    const key = `refusal:${String(line)}:${message}`;
    if (seen.has(key)) return;
    seen.add(key);
    out.push({
      code: "PROOFSEAM_UNRESOLVED_OBLIGATION",
      severity: "error",
      file: i.filename,
      line,
      refusal: true,
      message,
    });
  };
  const record = (
    line: number,
    code: C.ProofseamDiagnosticCode,
    message?: string
  ) => {
    const key = `${String(line)}:${code}`;
    if (seen.has(key)) return;
    seen.add(key);
    try {
      if (message !== undefined)
        out.push({ ...makeFinding(i.filename, line, code), message });
      else out.push(makeFinding(i.filename, line, code));
    } catch {
      refuse();
      out.push({
        code,
        file: i.filename,
        line,
        severity: "error",
        message: "Diagnostic description unavailable",
      });
    }
  };
  const appendMagic = (parsed?: JsParseResult) => {
    out.push(
      ...collectFormulaDiagnostics(parsed === undefined ? i : { ...i, parsed })
    );
  };
  if (Str.endsWith(".lean")(i.filename)) {
    const base = scanLeanTokens(i.source);
    const interp = scanLeanInterp(i.source);
    const tacticAdmits = leanAdmitTacticLines(base.tokens);
    const checkToken = (tok: LeanToken) => {
      if (tok.kind !== "id") return;
      const pos = tok.offset;
      if (tok.text === "sorry" || tok.text === "debug.skipKernelTC")
        record(tok.line, "PROOFSEAM_FORBIDDEN_SYNTAX");
      else if (
        i.source[pos - 1] !== "`" &&
        reservedName(
          tok.text +
            (/[!?]/u.test(i.source[pos + tok.text.length] ?? "") ? "?" : "")
        )
      )
        record(
          tok.line,
          "PROOFSEAM_FORBIDDEN_SYNTAX",
          "This name is reserved in checked Lean files. Rename local uses of this name."
        );
    };
    for (const tok of base.tokens) {
      checkToken(tok);
      if (
        tok.kind === "id" &&
        tok.text === "admit" &&
        tacticAdmits.has(tok.line)
      )
        record(tok.line, "PROOFSEAM_FORBIDDEN_SYNTAX");
    }
    if (!base.closed)
      record(base.unclosedLine ?? 1, "PROOFSEAM_FORBIDDEN_SYNTAX");
    for (const tok of interp.tokens) checkToken(tok);
    appendMagic();
    return A.sort(
      Order.mapInput(Order.Number, (f: C.DiagnosticFinding) => f.line ?? 0)
    )(out);
  }
  const recordNd = (parsed: JsParseResult, starts: ReadonlyArray<number>) => {
    for (const offset of nondeterminismOffsets(parsed.program))
      record(lineForOffset(starts, offset), "PROOFSEAM_NONDETERMINISM");
  };
  if (JS_RE.test(i.filename)) {
    const parsed =
      i.parsed === undefined
        ? parseSourceSync({
            filename: i.filename,
            source: i.source,
          })
        : resolveJsxFallback({
            filename: i.filename,
            source: i.source,
            parsed: i.parsed,
          });
    let cachedStarts: ReadonlyArray<number> | undefined;
    const startsOf = () => (cachedStarts ??= lineOffsets(i.source));
    const hasEscape = Str.includes("\\")(i.source);
    const mayNd = hasEscape || mayHaveNdText(i.source);
    const mayObl =
      Number.isNaN(i.obligationWorkLimit) ||
      parsed.errors.length > 0 ||
      hasEscape ||
      mayHaveOblText(i.source);
    const unsafeOffsets: Array<number> = [];
    const recordUnsafe = () => {
      for (const start of unsafeOffsets)
        record(lineForOffset(startsOf(), start), "PROOFSEAM_UNSAFE_CODE");
    };
    try {
      const scan = scanProgram(parsed.program, unsafeOffsets);
      if (scan.unhandled.length > 0) {
        const starts = startsOf();
        for (const u of scan.unhandled) {
          const line = u.line ?? lineForOffset(starts, u.start ?? 0);
          const key = `${String(line)}:PROOFSEAM_ANALYZER_REFUSAL:${u.kind}`;
          if (seen.has(key)) continue;
          seen.add(key);
          out.push({
            code: "PROOFSEAM_ANALYZER_REFUSAL",
            severity: "error",
            file: i.filename,
            line,
            message: `[unhandled-ast-node]: Unhandled AST node (${u.kind})`,
          });
        }
      }
      if (mayNd && scan.hasNd) recordNd(parsed, startsOf());
      recordUnsafe();
    } catch {
      recordUnsafe();
      refuse();
    }
    if (mayObl) {
      const obligations = analyzeObligations({
        parsed,
        source: i.source,
        ...(i.obligationWorkLimit === undefined
          ? {}
          : { workLimit: i.obligationWorkLimit }),
      });
      if (obligations.length > 0) {
        const starts = startsOf();
        for (const obligation of obligations) {
          try {
            const { kind, offset, budget, refusal } = obligation;
            if (budget !== undefined) {
              const line = lineForOffset(starts, offset);
              const code = OBLIGATION_CODES[kind];
              const key = `${String(line)}:${code}:budget:${String(budget.workLimit)}:${String(budget.steps)}`;
              if (seen.has(key)) continue;
              seen.add(key);
              out.push({
                code,
                severity: "error",
                file: i.filename,
                line,
                refusal: true,
                message: C.formatObligationBudgetMessage(budget),
              });
              continue;
            }
            if (refusal === true) {
              const error = parsed.internalFailure
                ? parsed.errors[0]
                : undefined;
              refuse(
                lineForOffset(starts, error?.pos ?? offset),
                error?.pos === undefined ? undefined : error.message
              );
              continue;
            }
            record(lineForOffset(starts, offset), OBLIGATION_CODES[kind]);
          } catch {
            refuse();
          }
        }
      }
    }
    appendMagic(parsed);
    return A.sort(
      Order.mapInput(Order.Number, (f: C.DiagnosticFinding) => f.line ?? 0)
    )(out);
  }
  if (
    (i.lang === "rust" || i.lang === "auto") &&
    Str.endsWith(".rs")(i.filename)
  ) {
    out.push(
      ...collectRustStdDiagnostics({ source: i.source, filename: i.filename })
    );
    appendMagic();
    return A.sort(
      Order.mapInput(Order.Number, (f: C.DiagnosticFinding) => f.line ?? 0)
    )(out);
  }
  appendMagic();
  return A.sort(
    Order.mapInput(Order.Number, (f: C.DiagnosticFinding) => f.line ?? 0)
  )(out);
};

const formatFindings = (fs0: ReadonlyArray<C.DiagnosticFinding>) =>
  fs0.length === 0
    ? "No seam diagnostics found."
    : A.join(
        A.map(
          fs0,
          (f) => `${f.code} ${f.file}:${String(f.line ?? 0)}: ${f.message}`
        ),
        "\n"
      );
const [encB, decB] = [
  S.encodeEffect(S.fromJsonString(C.BaselineManifest)),
  S.decodeUnknownEffect(S.fromJsonString(C.BaselineManifest)),
];
const wr = (file: string, data: string) =>
  E.sync(() => {
    const tmp = `${file}.tmp.${randomBytes(6).toString("hex")}`;
    const fd = fs.openSync(tmp, "wx", 0o600);
    fs.writeSync(fd, data, 0, "utf8");
    fs.closeSync(fd);
    fs.renameSync(tmp, file);
  });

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
  const keys: ReadonlyArray<string> = Rec.keys(o);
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
export const decodeSourceScope = ({ include, exclude }: C.SourceScope) =>
  S.decodeUnknownEffect(SourceScopeInput)({
    ...(include === undefined ? {} : { include }),
    ...(exclude === undefined ? {} : { exclude }),
  }).pipe(
    E.mapError((e) =>
      scopeError(`Invalid include or exclude glob: ${e.message}`)
    )
  );
const analyzeIo = <X>(read: () => X) =>
  E.try({
    try: read,
    catch: (e) => AnalyzeError.make({ code: "io", message: String(e) }),
  });
const SOURCE_OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readSourceNoFollow = (file: string): string => {
  const absolute = p.resolve(file);
  unlinkedPath(p.dirname(absolute));
  const fd = fs.openSync(absolute, SOURCE_OPEN_FLAGS);
  try {
    if (!fs.fstatSync(fd).isFile())
      throw new Error(`Not a regular file: ${file}`);
    return readUtf8Strict(fd);
  } finally {
    fs.closeSync(fd);
  }
};

export const runAnalyze = E.fn("Witness.runAnalyze")(function* (
  o: RunAnalyzeInput,
  strictZero: boolean = false
) {
  const operation = yield* resolveAnalyzeOperation(o);
  const scope = yield* decodeSourceScope(o);
  if (o.lang !== undefined && !S.is(AnalyzeLang)(o.lang))
    return yield* AnalyzeError.make({
      code: "invalid-lang",
      message: `Invalid --lang: ${String(o.lang)} (expected ts, rust, or auto)`,
    });
  if (
    strictZero &&
    (operation !== "check" || (o.lang !== undefined && o.lang !== "auto"))
  )
    return yield* scopeError(
      "--strict-zero requires check mode and --lang auto"
    );
  const lang: AnalyzeLang = o.lang ?? (strictZero ? "auto" : "ts");
  const srcRe = sourceReForLang(lang);
  const skipDirs = skipDirsForLang(lang);
  const root = p.resolve(o.cwd);
  const bf = p.resolve(root, "proofseam-baseline.json");
  const rootReal = yield* analyzeIo(() => unlinkedPath(root));
  const rootPre = Str.endsWith(p.sep)(rootReal)
    ? rootReal
    : `${rootReal}${p.sep}`;
  const inRoot = (x: string) => x === rootReal || Str.startsWith(rootPre)(x);
  const toDisp = (path: string) => C.toSourcePath({ path, separator: p.sep });
  const files: Array<string> = [];
  const ancestors = new Set<string>([rootReal]);
  const walk = (dir: string, rel: string, curReal: string) => {
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const name = ent.name;
      const nextRel = rel === "" ? name : p.join(rel, name);
      if (ent.isDirectory()) {
        if (skipDirs.has(name)) continue;
        const nextReal = p.join(curReal, name);
        ancestors.add(nextReal);
        walk(p.join(dir, name), nextRel, nextReal);
        ancestors.delete(nextReal);
        continue;
      }
      if (ent.isSymbolicLink()) {
        if (skipDirs.has(name)) continue;
        const full = p.join(dir, name);
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) {
          if (srcRe.test(name) && !shouldSkipRelForLang({ lang, rel: nextRel }))
            fs.statSync(full);
          continue;
        }
        const targetReal = fs.realpathSync.native(full);
        if (st.isFile() && shouldSkipRelForLang({ lang, rel: nextRel }))
          continue;
        if (!inRoot(targetReal))
          throw new Error(
            `Symlinked ${st.isDirectory() ? "directory" : "file"} escapes root: ${toDisp(nextRel)}`
          );
        if (st.isDirectory()) {
          if (ancestors.has(targetReal)) continue;
          ancestors.add(targetReal);
          walk(full, nextRel, targetReal);
          ancestors.delete(targetReal);
          continue;
        }
        if (
          st.isFile() &&
          srcRe.test(name) &&
          !shouldSkipRelForLang({ lang, rel: nextRel })
        )
          files.push(toDisp(nextRel));
        continue;
      }
      if (
        ent.isFile() &&
        srcRe.test(name) &&
        !shouldSkipRelForLang({ lang, rel: nextRel })
      )
        files.push(toDisp(nextRel));
    }
  };
  yield* analyzeIo(() => walk(root, "", rootReal));
  const refusal = C.sourceScopeRefusal({ scope, files });
  if (refusal !== undefined) return yield* scopeError(refusal);
  const scanned = A.filter(files, (file) => C.isInSourceScope({ scope, file }));
  const fs0 = yield* analyzeIo(() =>
    A.flatMap(A.sort(Order.String)(scanned), (file) => {
      const target = fs.realpathSync.native(p.resolve(root, file));
      if (!inRoot(target))
        throw new Error(`Symlinked file escapes root: ${file}`);
      return collectDiagnostics({
        source: readSourceNoFollow(target),
        filename: file,
        lang,
      });
    })
  );
  const hasB = yield* analyzeIo(
    () => fs.lstatSync(bf, { throwIfNoEntry: false }) !== undefined
  );
  const done = (message: string, exitCode: number) => {
    const analysis: AnalysisReport = {
      tool: "proofseam-witness",
      command: "analyze",
      ok: exitCode === 0,
      message,
      scannedFiles: scanned.length,
      ...(o.lang === undefined && !strictZero ? {} : { lang }),
      ...(strictZero
        ? ({
            mode: "check",
            preview: false,
            dryRun: false,
            fix: false,
            regressions: [],
            baseline: {
              path: "proofseam-baseline.json",
              action: "none",
              existed: hasB,
              read: false,
              wrote: false,
            },
          } as const)
        : {}),
      ...(C.formatSourceScope(scope) === "" ? {} : { scope }),
      findings: fs0,
    };
    return {
      output: A.join([message, ...C.describeSourceScan(analysis)], "\n"),
      exitCode,
      analysis,
    };
  };
  const fmt = (selected: ReadonlyArray<C.DiagnosticFinding>) =>
    formatFindings(operation === "init" ? fs0 : selected);
  const refusals = A.filter(fs0, (f) => !C.isBaselinable(f));
  if (strictZero && hasB)
    return done("Remove proofseam-baseline.json under --strict-zero", 2);
  if (operation === "init") {
    if (refusals.length > 0) return done(fmt(refusals), 2);
    if (hasB) return done(`Baseline exists: ${bf}`, 2);
    const m = yield* E.fromResult(
      C.makeBaselineManifest(
        A.map(fs0, (f) => ({ file: f.file, codes: [f.code] as const }))
      )
    );
    yield* wr(bf, `${yield* encB(m)}\n`);
    return done(`Wrote ${bf} (${String(m.entries.length)}).`, 0);
  }
  if (operation === "update" || (operation === "check" && hasB)) {
    if (!hasB) {
      const missing = `Baseline not found: ${bf}`;
      return done(refusals.length > 0 ? `${missing}\n${fmt(fs0)}` : missing, 2);
    }
    const baseline = yield* analyzeIo(() => readUtf8Strict(bf));
    const decodedBase = yield* decB(baseline);
    const foundFiles = new Set(
      A.map(fs0, (f) => C.toSourcePath({ path: f.file, separator: p.sep }))
    );
    const inLang = (file: string) =>
      (srcRe.test(file) && !shouldSkipRelForLang({ lang, rel: file })) ||
      foundFiles.has(file);
    const scopedEntries = A.filter(decodedBase.entries, (e) =>
      inLang(C.toSourcePath({ path: e.file, separator: p.sep }))
    );
    const preservedEntries = A.filter(
      decodedBase.entries,
      (e) => !inLang(C.toSourcePath({ path: e.file, separator: p.sep }))
    );
    const scopedBase = yield* E.fromResult(
      C.makeBaselineManifest(scopedEntries)
    );
    const r = C.ratchetBaseline({
      baseline: scopedBase,
      findings: fs0,
      scope,
      separator: p.sep,
    });
    const rNext = yield* E.fromResult(r.next);
    const nx = yield* E.fromResult(
      C.makeBaselineManifest([...rNext.entries, ...preservedEntries])
    );
    if (operation === "update" && r.ok) yield* wr(bf, `${yield* encB(nx)}\n`);
    return done(
      r.ok
        ? `Ratcheted: ${String(r.resolved.length)} resolved, ${String(nx.entries.length)} remaining.`
        : fmt(refusals.length > 0 ? fs0 : r.regressions),
      r.ok ? 0 : 2
    );
  }
  return done(
    fmt(fs0),
    fs0.length === 0 || (operation === "preview" && refusals.length === 0)
      ? 0
      : 2
  );
});
type R = ReadonlyArray<string>;
const COMP_SFX = new Set(
  Str.split(" ")(
    "eq_def eq_unfold congr_simp splitter sizeOf_spec noConfusion noConfusionType recOn casesOn below brecOn binductionOn ctorIdx toCtorIdx ctorElim ctorElimType inj injEq _sizeOf_1 _sizeOf_inst _flat_ctor _sunfold _unsafe_rec _f _impl"
  )
);
const COMP_SEG =
  /^(?:_proof_[0-9_]+|_simp_[0-9_]+|match_\d+|_cstage\d+|_lambda_\d+|_closed_\d+|_boxed|_rarg)$/;
const COMP_EQ = /^(?:eq_\d+|congr_eq_\d+)$/;
const SPEC_RE = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
const PRIV_RE = /^_private\.(.+)\.\d+\.(.+)$/;
const spPriv = (n: string) => {
  const m = PRIV_RE.exec(n);
  return m?.[1] && m[2]
    ? ([true, m[1], m[2]] as const)
    : ([false, "", n] as const);
};
export const isCompilerAuxName = (name: string): boolean => {
  const gs: ReadonlyArray<string> = Str.split(".")(spPriv(name)[2]);
  const [la, pv] = [gs[gs.length - 1] ?? "", gs[gs.length - 2] ?? ""];
  const sfx =
    COMP_SFX.has(la) ||
    COMP_EQ.test(la) ||
    ((la === "go" || la === "eq") && pv === "brecOn");
  return A.some(gs, (g) => COMP_SEG.test(g)) || (gs.length >= 2 && sfx);
};
export const invalidSpecRoot = (roots?: R) => {
  const bad = A.findFirst(roots ?? [], (r) => !SPEC_RE.test(r));
  return bad._tag === "Some" ? bad.value : undefined;
};
const AXIOM_RE =
  /^(?:[A-Za-z_][A-Za-z0-9_']*|«[^«»\r\n]+»)(?:\.(?:[A-Za-z_][A-Za-z0-9_']*|«[^«»\r\n]+»))*$/;
export const invalidAllowAxiom = (names?: R) => {
  const seen = new Set<string>();
  for (const name of names ?? []) {
    if (!AXIOM_RE.test(name)) return `Invalid --allow-axiom: ${name}`;
    if (seen.has(name)) return `Duplicate --allow-axiom: ${name}`;
    seen.add(name);
  }
  return undefined;
};
export const matchesSpecRoot = (i: { name: string; roots?: R | undefined }) => {
  if (!i.roots || i.roots.length === 0) return true;
  const hit = (x: string, r: string) => x === r || Str.startsWith(`${r}.`)(x);
  return A.some(i.roots, (r) => hit(i.name, r) || hit(spPriv(i.name)[2], r));
};
const CMD_RE =
  /^(?:(theorem|lemma|def|abbrev|axiom|opaque|structure|inductive|class|instance|constant)|import|namespace|section|end|example|private|protected|noncomputable|partial|unsafe|open|variable|universe|attribute|macro|syntax|elab|mutual|where|deriving|set_option|local|scoped)$/;
type Segs = ReadonlyArray<string>;
const segsEq = (a: Segs, b: Segs) =>
  a.length === b.length && A.every(a, (x, i) => x === b[i]);
const splitLeanSegs = (raw: string): readonly [boolean, Segs] => {
  const segs: Array<string> = [];
  let plain = true;
  for (const sm of Str.matchAll(raw, /«([^»]*)»|([^.«]+)/g)) {
    plain = plain && sm[1] === undefined;
    segs.push(sm[1] ?? sm[2] ?? "");
  }
  return [plain, segs] as const;
};
export const moduleDeclaresSpecRoot: {
  (roots: R): (src: string) => boolean;
  (src: string, roots: R): boolean;
} = dual(2, (src: string, roots: R): boolean => {
  if (roots.length === 0) return true;
  const scan = scanLeanTokens(src);
  if (!scan.closed) return true;
  const rs = A.map(roots, (r) => Str.split(".")(r));
  type Tok = readonly [string, boolean, Segs, number, number];
  const ts: Array<Tok> = A.map(scan.tokens, (t) => {
    if (t.kind !== "id") return [t.text, false, [], t.line, t.col] as const;
    const [plain, segs] = splitLeanSegs(t.text);
    return [t.text, plain, segs, t.line, t.col] as const;
  });
  const stack: Array<readonly ["n" | "s", Segs]> = [];
  const ns = (): Segs => A.flatMap(stack, (x) => (x[0] === "n" ? x[1] : []));
  const named = (t: Tok | undefined) =>
    t && t[2].length > 0 && !(t[1] && CMD_RE.test(t[0])) ? t : undefined;
  const hit = (name: Segs) =>
    A.some(
      rs,
      (r) => name.length >= r.length && A.every(r, (x, k) => name[k] === x)
    );
  for (let i = 0; i < ts.length; i += 1) {
    const t = ts[i];
    if (!t || t[2].length === 0 || !t[1]) continue;
    const [kw, q] = [t[0], ts[i + 1]];
    if (kw === "namespace" && q && q[2].length > 0) {
      stack.push(["n", q[2]]);
      if (hit(ns())) return true;
    } else if (kw === "section" || kw === "mutual") {
      const v =
        kw === "section" && q && (q[3] === t[3] || q[4] > t[4])
          ? named(q)
          : undefined;
      stack.push(["s", v ? v[2] : []]);
      if (v) i += 1;
    } else if (kw === "end") {
      const v = q && (q[3] === t[3] || q[4] > t[4]) ? named(q) : undefined;
      if (v) i += 1;
      if (!v) {
        stack.pop();
        continue;
      }
      let rem: Segs = v[2];
      let bad = false;
      const bak = stack.slice();
      while (rem.length > 0) {
        const cur = stack.at(-1);
        if (!cur || cur[1].length === 0) {
          bad = true;
          break;
        }
        const m = cur[1].length;
        const tail = rem.length >= m;
        const a = tail
          ? rem.slice(rem.length - m)
          : cur[1].slice(m - rem.length);
        const b = tail ? cur[1] : rem;
        if (!segsEq(a, b)) {
          bad = true;
          break;
        }
        if (tail) {
          stack.pop();
          rem = rem.slice(0, rem.length - m);
        } else {
          stack[stack.length - 1] = [cur[0], cur[1].slice(0, m - rem.length)];
          rem = [];
        }
      }
      if (bad) {
        stack.length = 0;
        stack.push(...bak);
      }
    } else if (CMD_RE.exec(kw)?.[1] && q && q[2].length > 0) {
      const nm = q[2];
      if (hit(nm[0] === "_root_" ? nm.slice(1) : [...ns(), ...nm])) return true;
    }
  }
  return false;
});
export const isImportOnlyLean = (raw: string): boolean => {
  if (Str.includes("\t")(raw)) return false;
  const reserved = new Set([
    "public",
    "meta",
    "module",
    "prelude",
    "all",
    "import",
  ]);
  const imp =
    /^ *import +([A-Za-z_][A-Za-z0-9_']*)(?:\.[A-Za-z_][A-Za-z0-9_']*)* *$/;
  let saw = false;
  for (const line of Str.split(/\r?\n/)(raw)) {
    if (/^ *$/.test(line) || /^ *--[^\r\n]*$/.test(line)) continue;
    const m = imp.exec(line);
    if (!m || reserved.has(m[1] ?? "")) return false;
    saw = true;
  }
  return saw;
};
export const isVisibilityMovePair = (i: { base: string; head: string }) => {
  if (i.base === i.head) return false;
  const [a, b] = [spPriv(i.base), spPriv(i.head)];
  if (!a[0]) return false;
  if (b[0]) return a[2] === b[2];
  return a[2] === b[2] || (a[1] !== "" && `${a[1]}.${a[2]}` === b[2]);
};

const MAX_CYCLE_HOPS = 16;
export const formatImportCycle = (labels: ReadonlyArray<string>): string => {
  if (labels.length <= MAX_CYCLE_HOPS + 1)
    return `Lean import cycle: ${A.join(labels, " -> ")}`;
  const head = labels.slice(0, MAX_CYCLE_HOPS);
  const omitted = labels.length - MAX_CYCLE_HOPS - 1;
  const end = labels[labels.length - 1] ?? "";
  return `Lean import cycle: ${A.join(head, " -> ")} -> ... (+${String(omitted)} more) -> ${end}`;
};

export const computeDagWaves: {
  (
    depsOf: (m: string) => ReadonlyArray<string>
  ): (modules: ReadonlyArray<string>) => ReadonlyArray<ReadonlyArray<string>>;
  (
    modules: ReadonlyArray<string>,
    depsOf: (m: string) => ReadonlyArray<string>
  ): ReadonlyArray<ReadonlyArray<string>>;
} = dual(
  2,
  (
    modules: ReadonlyArray<string>,
    depsOf: (m: string) => ReadonlyArray<string>
  ): ReadonlyArray<ReadonlyArray<string>> => {
    const msSet = new Set(modules);
    const depth = new Map<string, number>();
    const st = new Set<string>();
    const get = (m: string): number => {
      const hit = depth.get(m);
      if (hit !== undefined) return hit;
      if (st.has(m)) {
        const path = [...st];
        const idx = path.indexOf(m);
        const cyc = [...path.slice(idx < 0 ? 0 : idx), m];
        throw new Error(formatImportCycle(cyc));
      }
      st.add(m);
      let d0 = 0;
      for (const k of depsOf(m)) {
        if (!msSet.has(k)) continue;
        d0 = Math.max(d0, get(k) + 1);
      }
      st.delete(m);
      depth.set(m, d0);
      return d0;
    };
    for (const m of modules) get(m);
    const grouped = new Map<number, Array<string>>();
    for (const m of modules) {
      const w = depth.get(m) ?? 0;
      const cur = grouped.get(w);
      if (cur) cur.push(m);
      else grouped.set(w, [m]);
    }
    const top = A.reduce([...grouped.keys()], -1, (a, b) => (b > a ? b : a));
    return top < 0 ? [] : A.makeBy(top + 1, (i) => grouped.get(i) ?? []);
  }
);
export interface DagNode<K extends string = string> {
  readonly id: K;
  readonly label?: string;
  readonly deps: ReadonlyArray<K>;
}
const validateDagAcyclic = <K extends string>(
  nodes: ReadonlyArray<DagNode<K>>
): void => {
  const byId = new Map<string, DagNode<K>>();
  for (const n of nodes) {
    if (byId.has(n.id)) throw new Error(`Duplicate DAG node id: ${n.id}`);
    byId.set(n.id, n);
  }
  const done = new Set<string>();
  const st = new Set<string>();
  const visit = (id: string): void => {
    if (done.has(id)) return;
    if (st.has(id)) {
      const path = [...st];
      const idx = path.indexOf(id);
      const cyc = [...path.slice(idx < 0 ? 0 : idx), id];
      const labels = A.map(cyc, (k) => byId.get(k)?.label ?? k);
      throw new Error(formatImportCycle(labels));
    }
    st.add(id);
    const node = byId.get(id);
    if (node) {
      for (const d of node.deps) {
        if (!byId.has(d)) continue;
        visit(d);
      }
    }
    st.delete(id);
    done.add(id);
  };
  for (const n of nodes) visit(n.id);
};
export const scheduleDag = <N extends DagNode, Err, R = never>(input: {
  readonly nodes: ReadonlyArray<N>;
  readonly run: (node: N) => E.Effect<void, Err, R>;
  readonly onCycle: (message: string) => Err;
}): E.Effect<void, Err, R> =>
  E.gen(function* () {
    const { nodes, run, onCycle } = input;
    yield* E.try({
      try: () => validateDagAcyclic(nodes),
      catch: (e) => onCycle(e instanceof Error ? e.message : String(e)),
    });
    if (nodes.length === 0) return;
    const defs = new Map<string, Def.Deferred<void, Err>>();
    for (const n of nodes) defs.set(n.id, Def.makeUnsafe<void, Err>());
    yield* E.forEach(
      nodes,
      (n) => {
        const self = defs.get(n.id);
        const depDefs = A.flatMap(A.dedupe(n.deps), (d) => {
          const dep = defs.get(d);
          return dep !== undefined ? [dep] : [];
        });
        const work = E.forEach(depDefs, Def.await, {
          concurrency: 1,
          discard: true,
        }).pipe(E.andThen(run(n)));
        return self
          ? work.pipe(E.onExit((exit) => Def.done(self, exit)))
          : work;
      },
      { concurrency: nodes.length, discard: true }
    );
  });
