import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

export const AnalyzeLang = S.Literals(["ts", "rust", "auto"]);
export type AnalyzeLang = typeof AnalyzeLang.Type;

export const RustStdFindingKind = S.Literals([
  "hashmap-nondeterminism",
  "wall-clock-or-os-rng",
  "float-equality-or-nan",
  "global-mutable-state",
  "unclosed-rust-token",
]);
export type RustStdFindingKind = typeof RustStdFindingKind.Type;

export interface RustStdFinding {
  readonly kind: RustStdFindingKind;
  readonly code: C.ProofseamDiagnosticCode;
  readonly file: string;
  readonly line: number;
  readonly column: number;
  readonly symbol: string;
  readonly message: string;
}

export type RustTokenKind =
  | "ident"
  | "number"
  | "str"
  | "char"
  | "lifetime"
  | "punct";

export interface RustToken {
  readonly kind: RustTokenKind;
  readonly text: string;
  readonly line: number;
  readonly column: number;
  readonly isFloat?: boolean | undefined;
  readonly isRaw?: boolean | undefined;
}

export interface RustLexResult {
  readonly tokens: ReadonlyArray<RustToken>;
  readonly closed: boolean;
  readonly unclosedLine?: number | undefined;
  readonly unclosedColumn?: number | undefined;
  readonly unclosedReason?: string | undefined;
}

const TS_SRC_RE = /\.(?:lean|[cm]?[jt]sx?)$/u;
const RUST_SRC_RE = /\.rs$/u;
const AUTO_SRC_RE = /\.(?:lean|rs|[cm]?[jt]sx?)$/u;

const TS_SKIP_DIRS: ReadonlySet<string> = new Set([
  ".git",
  ".lake",
  "node_modules",
  "dist",
]);
const RUST_SKIP_DIRS: ReadonlySet<string> = new Set([
  ".git",
  ".lake",
  "node_modules",
  "dist",
  "target",
]);
const TS_SKIP_RE = /(?:^|[\\/])(?:\.git|\.lake|node_modules|dist)(?:[\\/]|$)/u;
const RUST_SKIP_RE =
  /(?:^|[\\/])(?:\.git|\.lake|node_modules|dist|target)(?:[\\/]|$)/u;

export const sourceReForLang = (lang: AnalyzeLang): RegExp => {
  if (lang === "rust") return RUST_SRC_RE;
  if (lang === "auto") return AUTO_SRC_RE;
  return TS_SRC_RE;
};

export const skipDirsForLang = (lang: AnalyzeLang): ReadonlySet<string> =>
  lang === "rust" ? RUST_SKIP_DIRS : TS_SKIP_DIRS;

export const skipReForLang = (lang: AnalyzeLang): RegExp =>
  lang === "rust" ? RUST_SKIP_RE : TS_SKIP_RE;

export const shouldSkipRelForLang = (input: {
  readonly lang: AnalyzeLang;
  readonly rel: string;
}): boolean =>
  input.lang === "auto"
    ? TS_SKIP_RE.test(input.rel) ||
      (RUST_SRC_RE.test(input.rel) && RUST_SKIP_RE.test(input.rel))
    : skipReForLang(input.lang).test(input.rel);

const IDENT_START_RE = /^[\p{L}_]$/u;
const IDENT_CONT_RE = /^[\p{L}\p{N}_]$/u;
const DIGIT_RE = /^[0-9]$/u;
const HEX_RE = /^[0-9a-fA-F_]$/u;
const BIN_RE = /^[01_]$/u;
const OCT_RE = /^[0-7_]$/u;
const NUM_SUFFIX_RE = /^(?:f32|f64|[iu](?:8|16|32|64|128|size))/u;
const PUNCT3 = new Set(["..=", "<<=", ">>=", "..."]);
const PUNCT2 = new Set([
  "::",
  "==",
  "!=",
  "<=",
  ">=",
  "->",
  "=>",
  "&&",
  "||",
  "..",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<",
  ">>",
]);

const isIdentStart = (ch: string): boolean =>
  ch.length > 0 && IDENT_START_RE.test(ch);
const isIdentCont = (ch: string): boolean =>
  ch.length > 0 && IDENT_CONT_RE.test(ch);

export const tokenizeRustSource = (source: string): RustLexResult => {
  const tokens: Array<RustToken> = [];
  const n = source.length;
  let i = 0;
  let line = 1;
  let col = 1;

  const step = (count: number) => {
    for (let k = 0; k < count && i < n; k += 1) {
      if (source[i] === "\n") {
        line += 1;
        col = 1;
      } else {
        col += 1;
      }
      i += 1;
    }
  };

  const fail = (
    unclosedLine: number,
    unclosedColumn: number,
    unclosedReason: string
  ): RustLexResult => ({
    tokens,
    closed: false,
    unclosedLine,
    unclosedColumn,
    unclosedReason,
  });

  const scanRawStringAt = (
    prefixLen: number,
    startLine: number,
    startCol: number
  ): "none" | "ok" | "unclosed" => {
    let j = i + prefixLen;
    let hashes = 0;
    while (j < n && source[j] === "#") {
      hashes += 1;
      j += 1;
    }
    if (j >= n || source[j] !== '"') return "none";
    const startIdx = i;
    step(j - i + 1);
    while (i < n) {
      if (source[i] === '"') {
        let matched = true;
        for (let h = 0; h < hashes; h += 1) {
          if (source[i + 1 + h] !== "#") {
            matched = false;
            break;
          }
        }
        if (matched) {
          step(1 + hashes);
          tokens.push({
            kind: "str",
            text: Str.slice(startIdx, i)(source),
            line: startLine,
            column: startCol,
          });
          return "ok";
        }
      }
      step(1);
    }
    return "unclosed";
  };

  const scanQuotedStringAt = (
    prefixLen: number,
    startLine: number,
    startCol: number
  ): boolean => {
    const startIdx = i;
    step(prefixLen + 1);
    while (i < n) {
      const ch = source[i] ?? "";
      if (ch === "\\") {
        if (i + 1 >= n) return false;
        step(2);
        continue;
      }
      if (ch === '"') {
        step(1);
        tokens.push({
          kind: "str",
          text: Str.slice(startIdx, i)(source),
          line: startLine,
          column: startCol,
        });
        return true;
      }
      step(1);
    }
    return false;
  };

  const scanEscapedCharBody = (): boolean => {
    if (i >= n || source[i] !== "\\") return false;
    step(1);
    if (i >= n) return false;
    const esc = source[i] ?? "";
    if (esc === "u" && source[i + 1] === "{") {
      step(2);
      while (i < n && source[i] !== "}" && source[i] !== "\n") step(1);
      if (i >= n || source[i] !== "}") return false;
      step(1);
    } else if (esc === "x") {
      step(1);
      if (i + 1 >= n) return false;
      step(2);
    } else {
      if (esc === "\n") return false;
      step(1);
    }
    if (i >= n || source[i] !== "'") return false;
    step(1);
    return true;
  };

  while (i < n) {
    const c = source[i] ?? "";
    if (c === " " || c === "\t" || c === "\r" || c === "\n") {
      step(1);
      continue;
    }
    if (c === "/" && source[i + 1] === "/") {
      step(2);
      while (i < n && source[i] !== "\n") step(1);
      continue;
    }
    if (c === "/" && source[i + 1] === "*") {
      const [startLine, startCol] = [line, col];
      let depth = 1;
      step(2);
      while (i < n && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          step(2);
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          step(2);
        } else {
          step(1);
        }
      }
      if (depth > 0) return fail(startLine, startCol, "Unclosed block comment");
      continue;
    }

    const [startLine, startCol] = [line, col];

    if ((c === "b" || c === "c") && source[i + 1] === "r") {
      const rawRes = scanRawStringAt(2, startLine, startCol);
      if (rawRes === "unclosed")
        return fail(startLine, startCol, "Unclosed raw string literal");
      if (rawRes === "ok") continue;
    }
    if (c === "r") {
      const rawRes = scanRawStringAt(1, startLine, startCol);
      if (rawRes === "unclosed")
        return fail(startLine, startCol, "Unclosed raw string literal");
      if (rawRes === "ok") continue;
      if (source[i + 1] === "#" && isIdentStart(source[i + 2] ?? "")) {
        step(2);
        const idStart = i;
        while (i < n && isIdentCont(source[i] ?? "")) step(1);
        tokens.push({
          kind: "ident",
          text: Str.slice(idStart, i)(source),
          line: startLine,
          column: startCol,
          isRaw: true,
        });
        continue;
      }
    }
    if ((c === "b" || c === "c") && source[i + 1] === '"') {
      if (!scanQuotedStringAt(1, startLine, startCol))
        return fail(startLine, startCol, "Unclosed string literal");
      continue;
    }
    if (c === '"') {
      if (!scanQuotedStringAt(0, startLine, startCol))
        return fail(startLine, startCol, "Unclosed string literal");
      continue;
    }
    if (c === "b" && source[i + 1] === "'") {
      const startIdx = i;
      step(2);
      if (i < n && source[i] === "\\") {
        if (!scanEscapedCharBody())
          return fail(startLine, startCol, "Unclosed byte literal");
      } else if (
        i + 1 < n &&
        source[i] !== "'" &&
        source[i] !== "\n" &&
        source[i + 1] === "'"
      ) {
        step(2);
      } else {
        return fail(startLine, startCol, "Unclosed byte literal");
      }
      tokens.push({
        kind: "char",
        text: Str.slice(startIdx, i)(source),
        line: startLine,
        column: startCol,
      });
      continue;
    }
    if (c === "'") {
      const startIdx = i;
      if (source[i + 1] === "\\") {
        step(1);
        if (!scanEscapedCharBody())
          return fail(startLine, startCol, "Unclosed char literal");
        tokens.push({
          kind: "char",
          text: Str.slice(startIdx, i)(source),
          line: startLine,
          column: startCol,
        });
        continue;
      }
      const nextCp = Str.codePointAt(i + 1)(source);
      const nextWidth = Option.isSome(nextCp) && nextCp.value > 0xffff ? 2 : 1;
      if (
        Option.isSome(nextCp) &&
        source[i + 1] !== "'" &&
        source[i + 1] !== "\n" &&
        source[i + 1 + nextWidth] === "'"
      ) {
        step(1 + nextWidth + 1);
        tokens.push({
          kind: "char",
          text: Str.slice(startIdx, i)(source),
          line: startLine,
          column: startCol,
        });
        continue;
      }
      if (
        source[i + 1] === "r" &&
        source[i + 2] === "#" &&
        isIdentStart(source[i + 3] ?? "")
      ) {
        step(3);
        while (i < n && isIdentCont(source[i] ?? "")) step(1);
        tokens.push({
          kind: "lifetime",
          text: Str.slice(startIdx, i)(source),
          line: startLine,
          column: startCol,
        });
        continue;
      }
      if (isIdentStart(source[i + 1] ?? "")) {
        step(2);
        while (i < n && isIdentCont(source[i] ?? "")) step(1);
        tokens.push({
          kind: "lifetime",
          text: Str.slice(startIdx, i)(source),
          line: startLine,
          column: startCol,
        });
        continue;
      }
      return fail(startLine, startCol, "Unclosed char literal");
    }
    if (DIGIT_RE.test(c)) {
      const startIdx = i;
      let isFloat = false;
      if (
        c === "0" &&
        (source[i + 1] === "x" ||
          source[i + 1] === "X" ||
          source[i + 1] === "b" ||
          source[i + 1] === "B" ||
          source[i + 1] === "o" ||
          source[i + 1] === "O")
      ) {
        const baseCh = Str.toLowerCase(source[i + 1] ?? "");
        let re = OCT_RE;
        if (baseCh === "x") re = HEX_RE;
        else if (baseCh === "b") re = BIN_RE;
        step(2);
        while (i < n && re.test(source[i] ?? "")) step(1);
      } else {
        while (i < n && (DIGIT_RE.test(source[i] ?? "") || source[i] === "_"))
          step(1);
        if (source[i] === ".") {
          const afterDot = source[i + 1] ?? "";
          if (
            DIGIT_RE.test(afterDot) ||
            (afterDot !== "." && !isIdentStart(afterDot))
          ) {
            isFloat = true;
            step(1);
            while (
              i < n &&
              (DIGIT_RE.test(source[i] ?? "") || source[i] === "_")
            )
              step(1);
          }
        }
        if (source[i] === "e" || source[i] === "E") {
          const expNext = source[i + 1] ?? "";
          const expDigit =
            expNext === "+" || expNext === "-"
              ? (source[i + 2] ?? "")
              : expNext;
          if (DIGIT_RE.test(expDigit)) {
            isFloat = true;
            step(expNext === "+" || expNext === "-" ? 2 : 1);
            while (
              i < n &&
              (DIGIT_RE.test(source[i] ?? "") || source[i] === "_")
            )
              step(1);
          }
        }
      }
      const sfxMatch = NUM_SUFFIX_RE.exec(Str.slice(i, i + 8)(source));
      if (sfxMatch !== null) {
        const sfx = sfxMatch[0];
        if (sfx === "f32" || sfx === "f64") isFloat = true;
        step(sfx.length);
      }
      tokens.push({
        kind: "number",
        text: Str.slice(startIdx, i)(source),
        line: startLine,
        column: startCol,
        isFloat,
      });
      continue;
    }
    if (isIdentStart(c)) {
      const startIdx = i;
      step(1);
      while (i < n && isIdentCont(source[i] ?? "")) step(1);
      tokens.push({
        kind: "ident",
        text: Str.slice(startIdx, i)(source),
        line: startLine,
        column: startCol,
      });
      continue;
    }
    const p3 = Str.slice(i, i + 3)(source);
    if (PUNCT3.has(p3)) {
      step(3);
      tokens.push({
        kind: "punct",
        text: p3,
        line: startLine,
        column: startCol,
      });
      continue;
    }
    const p2 = Str.slice(i, i + 2)(source);
    if (PUNCT2.has(p2)) {
      step(2);
      tokens.push({
        kind: "punct",
        text: p2,
        line: startLine,
        column: startCol,
      });
      continue;
    }
    step(1);
    tokens.push({ kind: "punct", text: c, line: startLine, column: startCol });
  }

  return { tokens, closed: true };
};

interface TypeAliasDef {
  readonly rhs: ReadonlyArray<RustToken>;
  readonly scopeId: number;
}

type VarKind = "hash" | "float" | "nonfloat" | "other";

interface VarBinding {
  readonly pos: number;
  readonly kind: VarKind;
}

interface ScopeNode {
  readonly parent: number;
  readonly aliases: Map<string, ReadonlyArray<string>>;
  readonly wildcards: Set<string>;
  readonly typeAliases: Map<string, TypeAliasDef>;
  readonly vars: Map<string, Array<VarBinding>>;
  readonly hashFields: Set<string>;
}

interface ScopeTable {
  readonly nodes: ReadonlyArray<ScopeNode>;
  readonly tokenScope: ReadonlyArray<number>;
  readonly useRanges: ReadonlyArray<readonly [number, number]>;
}

interface UseContext {
  readonly scopes: ScopeTable;
  readonly scopeId: number;
  readonly usePos?: number | undefined;
}

const MAX_TYPE_ALIAS_DEPTH = 16;

const isKw = (tok: RustToken | undefined, kw: string): boolean =>
  tok?.kind === "ident" && tok.isRaw !== true && tok.text === kw;

const isPubVisEnd = (
  tokens: ReadonlyArray<RustToken>,
  closeParenIdx: number
): boolean => {
  const closeTok = tokens[closeParenIdx];
  if (closeTok?.kind !== "punct" || closeTok.text !== ")") return false;
  let depth = 0;
  for (let k = closeParenIdx; k >= 0; k -= 1) {
    const t = tokens[k];
    if (t?.kind !== "punct") continue;
    if (t.text === ")") depth += 1;
    else if (t.text === "(") {
      depth -= 1;
      if (depth === 0) return isKw(tokens[k - 1], "pub");
    }
  }
  return false;
};

const isItemOrStmtStart = (
  tokens: ReadonlyArray<RustToken>,
  idx: number
): boolean => {
  const prev = tokens[idx - 1];
  if (prev === undefined) return true;
  if (
    prev.kind === "punct" &&
    (prev.text === ";" ||
      prev.text === "{" ||
      prev.text === "}" ||
      prev.text === "]")
  )
    return true;
  if (isKw(prev, "pub")) return true;
  if (prev.kind === "punct" && prev.text === ")")
    return isPubVisEnd(tokens, idx - 1);
  return false;
};

const makeScopeNode = (parent: number): ScopeNode => ({
  parent,
  aliases: new Map(),
  wildcards: new Set(),
  typeAliases: new Map(),
  vars: new Map(),
  hashFields: new Set(),
});

const lookupAlias = (
  ctx: UseContext,
  name: string
): ReadonlyArray<string> | undefined => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const hit = node.aliases.get(name);
    if (hit !== undefined) return hit;
    s = node.parent;
  }
  return undefined;
};

const hasAlias = (ctx: UseContext, name: string): boolean =>
  lookupAlias(ctx, name) !== undefined;

const hasWildcard = (ctx: UseContext, target: string): boolean => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    if (node.wildcards.has(target)) return true;
    s = node.parent;
  }
  return false;
};

const lookupTypeAlias = (
  ctx: UseContext,
  name: string
): TypeAliasDef | undefined => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const hit = node.typeAliases.get(name);
    if (hit !== undefined) return hit;
    s = node.parent;
  }
  return undefined;
};

const addVarBinding = (
  node: ScopeNode,
  name: string,
  pos: number,
  kind: VarKind
): void => {
  const list = node.vars.get(name);
  if (list === undefined) {
    node.vars.set(name, [{ pos, kind }]);
    return;
  }
  const existing = A.findFirstIndex(list, (b) => b.pos === pos);
  if (Option.isSome(existing)) {
    list[existing.value] = { pos, kind };
    return;
  }
  let insertAt = list.length;
  while (insertAt > 0 && (list[insertAt - 1]?.pos ?? -1) > pos) {
    insertAt -= 1;
  }
  list.splice(insertAt, 0, { pos, kind });
};

const hasVarBindingAt = (
  node: ScopeNode,
  name: string,
  pos: number
): boolean => {
  const list = node.vars.get(name);
  if (list === undefined) return false;
  return A.some(list, (b) => b.pos === pos);
};

const lookupVarKind = (ctx: UseContext, name: string): VarKind | undefined => {
  const pos = ctx.usePos;
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const list = node.vars.get(name);
    if (list !== undefined) {
      if (pos === undefined) {
        const last = list[list.length - 1];
        if (last !== undefined) return last.kind;
      } else {
        for (let k = list.length - 1; k >= 0; k -= 1) {
          const entry = list[k];
          if (entry !== undefined && entry.pos <= pos) return entry.kind;
        }
      }
    }
    s = node.parent;
  }
  return undefined;
};

const isHashVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "hash";

const isFloatVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "float";

const isNonFloatVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "nonfloat";

const hasHashField = (ctx: UseContext, name: string): boolean => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    if (node.hashFields.has(name)) return true;
    s = node.parent;
  }
  return false;
};

const scopeCtx = (scopes: ScopeTable, tokenIdx: number): UseContext => ({
  scopes,
  scopeId: scopes.tokenScope[tokenIdx] ?? 0,
  usePos: tokenIdx,
});

const findMatchingClose = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number,
  openText: string,
  closeText: string
): number => {
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "punct") continue;
    if (t.text === openText) depth += 1;
    else if (t.text === closeText) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const skipAngleGenerics = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number
): number => {
  const open = tokens[openIdx];
  if (open?.kind !== "punct" || open.text !== "<") return -1;
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) return -1;
    if (t.kind === "punct") {
      if (t.text === "<") depth += 1;
      else if (t.text === ">") {
        depth -= 1;
        if (depth === 0) return i;
      } else if (t.text === ">>") {
        depth -= 2;
        if (depth <= 0) return i;
      } else if (t.text === ";" || t.text === "{" || t.text === "}") return -1;
    }
  }
  return -1;
};

const buildScopeTable = (tokens: ReadonlyArray<RustToken>): ScopeTable => {
  const nodes: Array<ScopeNode> = [makeScopeNode(-1)];
  const tokenScope: Array<number> = A.makeBy(tokens.length, () => 0);
  const useRanges: Array<readonly [number, number]> = [];
  const stack: Array<number> = [0];
  const fnParams: Array<{
    readonly paramStart: number;
    readonly paramEnd: number;
    readonly bodyBraceIdx: number;
  }> = [];
  const structBraces = new Set<number>();

  const parseUseTree = (
    node: ScopeNode,
    start: number,
    end: number,
    prefix: ReadonlyArray<string>
  ): number => {
    let i = start;
    const segs: Array<string> = [...prefix];
    if (i < end && tokens[i]?.kind === "punct" && tokens[i]?.text === "::")
      i += 1;
    while (i < end) {
      const t = tokens[i];
      if (t === undefined) break;
      if (t.kind === "punct" && t.text === "*") {
        if (segs.length > 0) node.wildcards.add(A.join(segs, "::"));
        return i + 1;
      }
      if (t.kind === "punct" && t.text === "{") {
        const close = findMatchingClose(tokens, i, "{", "}");
        const limit = close >= 0 && close < end ? close : end;
        let k = i + 1;
        while (k < limit) {
          const nextK = parseUseTree(node, k, limit, segs);
          k = nextK;
          if (
            k < limit &&
            tokens[k]?.kind === "punct" &&
            tokens[k]?.text === ","
          )
            k += 1;
          else if (nextK === k) k += 1;
        }
        return close >= 0 ? close + 1 : end;
      }
      if (t.kind === "ident") {
        if (isKw(t, "self")) {
          i += 1;
          if (
            i < end &&
            isKw(tokens[i], "as") &&
            tokens[i + 1]?.kind === "ident"
          ) {
            const alias = tokens[i + 1]?.text ?? "";
            if (alias !== "_" && segs.length > 0) node.aliases.set(alias, segs);
            return i + 2;
          }
          const last = segs[segs.length - 1];
          if (last !== undefined) node.aliases.set(last, segs);
          return i;
        }
        segs.push(t.text);
        i += 1;
        if (
          i < end &&
          tokens[i]?.kind === "punct" &&
          tokens[i]?.text === "::"
        ) {
          i += 1;
          continue;
        }
        if (
          i < end &&
          isKw(tokens[i], "as") &&
          tokens[i + 1]?.kind === "ident"
        ) {
          const alias = tokens[i + 1]?.text ?? "";
          if (alias !== "_") node.aliases.set(alias, segs);
          return i + 2;
        }
        const leaf = segs[segs.length - 1];
        if (leaf !== undefined) node.aliases.set(leaf, segs);
        return i;
      }
      break;
    }
    return i;
  };

  for (let i = 0; i < tokens.length; i += 1) {
    const curScope = stack[stack.length - 1] ?? 0;
    const node = nodes[curScope];
    const t = tokens[i];
    if (t === undefined || node === undefined) continue;
    tokenScope[i] = curScope;

    if (isKw(t, "use") && isItemOrStmtStart(tokens, i)) {
      let semi = i + 1;
      let braceDepth = 0;
      while (semi < tokens.length) {
        const cur = tokens[semi];
        if (cur?.kind === "punct") {
          if (cur.text === "{") braceDepth += 1;
          else if (cur.text === "}") braceDepth = Math.max(0, braceDepth - 1);
          else if (cur.text === ";" && braceDepth === 0) break;
        }
        semi += 1;
      }
      if (semi < tokens.length) {
        parseUseTree(node, i + 1, semi, []);
        useRanges.push([i, semi]);
        for (let k = i; k <= semi; k += 1) tokenScope[k] = curScope;
        i = semi;
        continue;
      }
    }

    if (isKw(t, "type") && isItemOrStmtStart(tokens, i)) {
      const nameTok = tokens[i + 1];
      if (nameTok?.kind === "ident" && nameTok.text !== "_") {
        let k = i + 2;
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "<") {
          const closeG = skipAngleGenerics(tokens, k);
          if (closeG >= 0) k = closeG + 1;
        }
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "=") {
          let semi = k + 1;
          let depth = 0;
          while (semi < tokens.length) {
            const cur = tokens[semi];
            if (cur?.kind === "punct") {
              if (
                cur.text === "(" ||
                cur.text === "[" ||
                cur.text === "{" ||
                cur.text === "<"
              )
                depth += 1;
              else if (cur.text === ">>") depth = Math.max(0, depth - 2);
              else if (
                cur.text === ")" ||
                cur.text === "]" ||
                cur.text === "}" ||
                cur.text === ">"
              )
                depth = Math.max(0, depth - 1);
              else if (cur.text === ";" && depth === 0) break;
            }
            semi += 1;
          }
          if (semi > k + 1) {
            node.typeAliases.set(nameTok.text, {
              rhs: tokens.slice(k + 1, semi),
              scopeId: curScope,
            });
          }
        }
      }
    }

    if (isKw(t, "fn")) {
      let k = i + 1;
      if (tokens[k]?.kind === "ident") {
        k += 1;
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "<") {
          const closeG = skipAngleGenerics(tokens, k);
          if (closeG >= 0) k = closeG + 1;
        }
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "(") {
          const closeP = findMatchingClose(tokens, k, "(", ")");
          if (closeP > k) {
            let scan = closeP + 1;
            let pDepth = 0;
            let aDepth = 0;
            while (scan < tokens.length) {
              const st = tokens[scan];
              if (st?.kind === "punct") {
                if (st.text === "(" || st.text === "[") pDepth += 1;
                else if (st.text === ")" || st.text === "]")
                  pDepth = Math.max(0, pDepth - 1);
                else if (st.text === "<") aDepth += 1;
                else if (st.text === ">>") aDepth = Math.max(0, aDepth - 2);
                else if (st.text === ">") aDepth = Math.max(0, aDepth - 1);
                else if (pDepth === 0 && aDepth === 0 && st.text === ";") break;
                else if (pDepth === 0 && aDepth === 0 && st.text === "{") {
                  fnParams.push({
                    paramStart: k + 1,
                    paramEnd: closeP,
                    bodyBraceIdx: scan,
                  });
                  break;
                }
              }
              scan += 1;
            }
          }
        }
      }
    }

    if (isKw(t, "struct")) {
      let k = i + 1;
      if (tokens[k]?.kind === "ident") {
        k += 1;
        let scan = k;
        let pDepth = 0;
        let aDepth = 0;
        while (scan < tokens.length) {
          const st = tokens[scan];
          if (st?.kind === "punct") {
            if (st.text === "(" || st.text === "[") pDepth += 1;
            else if (st.text === ")" || st.text === "]")
              pDepth = Math.max(0, pDepth - 1);
            else if (st.text === "<") aDepth += 1;
            else if (st.text === ">>") aDepth = Math.max(0, aDepth - 2);
            else if (st.text === ">") aDepth = Math.max(0, aDepth - 1);
            else if (pDepth === 0 && aDepth === 0 && st.text === ";") break;
            else if (pDepth === 0 && aDepth === 0 && st.text === "{") {
              structBraces.add(scan);
              break;
            }
          }
          scan += 1;
        }
      }
    }

    if (t.kind === "punct" && t.text === "{") {
      const childId = nodes.length;
      nodes.push(makeScopeNode(curScope));
      stack.push(childId);
      tokenScope[i] = childId;
    } else if (t.kind === "punct" && t.text === "}") {
      tokenScope[i] = curScope;
      if (stack.length > 1) stack.pop();
    }
  }

  const scopes: ScopeTable = { nodes, tokenScope, useRanges };
  const recordFieldScope = new Set<number>();
  for (const braceIdx of structBraces) {
    const sid = tokenScope[braceIdx];
    if (sid !== undefined) recordFieldScope.add(sid);
  }

  const scanTypeAt = (
    toks: ReadonlyArray<RustToken>,
    start: number,
    ctx: UseContext,
    allowWrapper = true,
    visited: ReadonlySet<string> = new Set(),
    depth = 0
  ): VarKind => {
    if (depth > MAX_TYPE_ALIAS_DEPTH) return "other";
    let i = start;
    while (
      i < toks.length &&
      ((toks[i]?.kind === "punct" && toks[i]?.text === "&") ||
        toks[i]?.kind === "lifetime" ||
        isKw(toks[i], "mut"))
    ) {
      i += 1;
    }
    const p = readPathAt(toks, i);
    if (p === undefined) return "other";
    const resolved = resolvePath(p.segments, ctx);
    const leaf = resolved[resolved.length - 1];
    if (leaf === "f64" || leaf === "f32") return "float";
    if (isHashTypePath(resolved, ctx)) return "hash";
    if (
      leaf !== undefined &&
      (FLOAT_NON_FLOAT_CAST_TYPES.has(leaf) ||
        leaf === "str" ||
        leaf === "String")
    )
      return "nonfloat";
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(ctx, name);
      if (alias !== undefined) {
        const visitKey = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(visitKey)) {
          const nextVisited = new Set(visited);
          nextVisited.add(visitKey);
          return scanTypeAt(
            alias.rhs,
            0,
            { scopes: ctx.scopes, scopeId: alias.scopeId },
            allowWrapper,
            nextVisited,
            depth + 1
          );
        }
      }
    }
    if (
      allowWrapper &&
      (leaf === "Option" ||
        leaf === "Result" ||
        leaf === "Box" ||
        leaf === "Arc" ||
        leaf === "Rc" ||
        leaf === "Mutex" ||
        leaf === "RwLock" ||
        leaf === "RefCell") &&
      toks[p.end + 1]?.kind === "punct" &&
      toks[p.end + 1]?.text === "<"
    ) {
      const inner = scanTypeAt(toks, p.end + 2, ctx, true, visited, depth + 1);
      if (inner === "hash") return "hash";
    }
    return "other";
  };

  const paramRanges: ReadonlyArray<readonly [number, number]> = A.map(
    fnParams,
    (fp) => [fp.paramStart, fp.paramEnd] as const
  );

  for (const fp of fnParams) {
    const bodyScopeId = tokenScope[fp.bodyBraceIdx] ?? 0;
    const bodyNode = nodes[bodyScopeId];
    if (bodyNode === undefined) continue;
    const declScopeId = bodyNode.parent >= 0 ? bodyNode.parent : 0;
    const declCtx: UseContext = {
      scopes,
      scopeId: declScopeId,
      usePos: fp.paramStart,
    };
    let depth = 0;
    let atParamStart = true;
    for (let i = fp.paramStart; i < fp.paramEnd; i += 1) {
      const cur = tokens[i];
      if (cur?.kind === "punct") {
        if (cur.text === "(" || cur.text === "[" || cur.text === "{")
          depth += 1;
        else if (cur.text === ")" || cur.text === "]" || cur.text === "}")
          depth = Math.max(0, depth - 1);
        else if (cur.text === "," && depth === 0) {
          atParamStart = true;
          continue;
        }
      }
      if (depth === 0 && atParamStart) {
        let k = i;
        if (isKw(tokens[k], "mut")) k += 1;
        const nameTok = tokens[k];
        if (
          nameTok?.kind === "ident" &&
          tokens[k + 1]?.kind === "punct" &&
          tokens[k + 1]?.text === ":"
        ) {
          addVarBinding(
            bodyNode,
            nameTok.text,
            fp.bodyBraceIdx,
            scanTypeAt(tokens, k + 2, declCtx)
          );
          atParamStart = false;
        }
      }
    }
  }

  for (let i = 0; i < tokens.length; i += 1) {
    if (inRanges(useRanges, i) || inRanges(paramRanges, i)) continue;
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    const sid = tokenScope[i] ?? 0;
    const node = nodes[sid];
    if (node === undefined) continue;
    const isFieldScope = recordFieldScope.has(sid);
    const declScopeId = isFieldScope && node.parent >= 0 ? node.parent : sid;
    const ctx: UseContext = { scopes, scopeId: declScopeId, usePos: i };
    if (tokens[i + 1]?.kind === "punct" && tokens[i + 1]?.text === ":") {
      const prev = tokens[i - 1];
      const looksLikeDecl =
        prev === undefined ||
        (prev.kind === "punct" &&
          (prev.text === "(" ||
            prev.text === "," ||
            prev.text === "{" ||
            prev.text === ";")) ||
        isKw(prev, "let") ||
        isKw(prev, "mut") ||
        isKw(prev, "pub") ||
        isKw(prev, "static") ||
        isKw(prev, "const");
      if (looksLikeDecl) {
        const ty = scanTypeAt(tokens, i + 2, ctx);
        if (isFieldScope) {
          if (ty === "hash") nodes[declScopeId]?.hashFields.add(t.text);
        } else if (
          isKw(prev, "let") ||
          (isKw(prev, "mut") && isKw(tokens[i - 2], "let"))
        ) {
          const endIdx = statementEnd(tokens, i + 2);
          addVarBinding(node, t.text, endIdx + 1, ty);
        } else if (isKw(prev, "static") || isKw(prev, "const")) {
          addVarBinding(node, t.text, 0, ty);
        }
      }
    }
  }

  for (let pass = 0; pass < 2; pass += 1) {
    for (let i = 0; i < tokens.length; i += 1) {
      if (inRanges(useRanges, i)) continue;
      if (!isKw(tokens[i], "let")) continue;
      const sid = tokenScope[i] ?? 0;
      const node = nodes[sid];
      if (node === undefined) continue;
      let k = i + 1;
      if (isKw(tokens[k], "mut")) k += 1;
      const nameTok = tokens[k];
      if (nameTok?.kind !== "ident") continue;
      let eqIdx = k + 1;
      while (
        eqIdx < tokens.length &&
        !(tokens[eqIdx]?.kind === "punct" && tokens[eqIdx]?.text === "=") &&
        !(tokens[eqIdx]?.kind === "punct" && tokens[eqIdx]?.text === ";")
      ) {
        eqIdx += 1;
      }
      if (tokens[eqIdx]?.kind !== "punct" || tokens[eqIdx]?.text !== "=")
        continue;
      let semi = eqIdx + 1;
      let depth = 0;
      while (semi < tokens.length) {
        const cur = tokens[semi];
        if (cur?.kind === "punct") {
          if (cur.text === "(" || cur.text === "[" || cur.text === "{")
            depth += 1;
          else if (cur.text === ")" || cur.text === "]" || cur.text === "}")
            depth = Math.max(0, depth - 1);
          else if (cur.text === ";" && depth === 0) break;
        }
        semi += 1;
      }
      const bindingPos = semi + 1;
      if (hasVarBindingAt(node, nameTok.text, bindingPos)) continue;
      const initSlice = tokens.slice(eqIdx + 1, semi);
      if (initSlice.length === 0) continue;
      const ctx: UseContext = { scopes, scopeId: sid, usePos: eqIdx };
      if (classifyFloatExpr(initSlice, ctx)) {
        addVarBinding(node, nameTok.text, bindingPos, "float");
        continue;
      }
      if (isExplicitNonFloatInit(initSlice)) {
        addVarBinding(node, nameTok.text, bindingPos, "nonfloat");
        continue;
      }
      const initPath = readPathAt(initSlice, 0);
      if (initPath !== undefined) {
        const resolved = resolvePath(initPath.segments, ctx);
        const owner = resolved.slice(0, -1);
        if (isHashTypePath(owner, ctx)) {
          addVarBinding(node, nameTok.text, bindingPos, "hash");
          continue;
        }
      }
      for (let j = 0; j < initSlice.length; j += 1) {
        if (
          isKw(initSlice[j], "collect") &&
          initSlice[j + 1]?.kind === "punct" &&
          initSlice[j + 1]?.text === "::" &&
          initSlice[j + 2]?.kind === "punct" &&
          initSlice[j + 2]?.text === "<"
        ) {
          const tp = readPathAt(initSlice, j + 3);
          if (
            tp !== undefined &&
            isHashTypePath(resolvePath(tp.segments, ctx), ctx)
          )
            addVarBinding(node, nameTok.text, bindingPos, "hash");
        }
      }
    }
  }

  return scopes;
};

const inRanges = (
  ranges: ReadonlyArray<readonly [number, number]>,
  idx: number
): boolean =>
  A.some(ranges, ([minimum, maximum]) =>
    Num.between({ minimum, maximum })(idx)
  );

const readPathAt = (
  tokens: ReadonlyArray<RustToken>,
  start: number
):
  | {
      readonly segments: ReadonlyArray<string>;
      readonly end: number;
      readonly line: number;
      readonly column: number;
    }
  | undefined => {
  let i = start;
  const firstTok = tokens[start];
  if (firstTok === undefined) return undefined;
  if (firstTok.kind === "punct" && firstTok.text === "::") i += 1;
  const head = tokens[i];
  if (head?.kind !== "ident") return undefined;
  const segments: Array<string> = [head.text];
  let end = i;
  i += 1;
  while (i < tokens.length) {
    if (tokens[i]?.kind !== "punct" || tokens[i]?.text !== "::") break;
    const afterColon = tokens[i + 1];
    if (afterColon?.kind === "punct" && afterColon.text === "<") {
      const close = skipAngleGenerics(tokens, i + 1);
      if (close < 0) break;
      i = close + 1;
      continue;
    }
    if (afterColon?.kind !== "ident") break;
    segments.push(afterColon.text);
    end = i + 1;
    i += 2;
  }
  return { segments, end, line: firstTok.line, column: firstTok.column };
};

const resolvePath = (
  segments: ReadonlyArray<string>,
  ctx: UseContext
): ReadonlyArray<string> => {
  const [first, ...rest] = segments;
  if (first === undefined) return segments;
  const mapped = lookupAlias(ctx, first);
  return mapped === undefined ? segments : [...mapped, ...rest];
};

const HASH_CONTAINERS = new Set(["HashMap", "HashSet"]);
const HASH_CTORS = new Set(["new", "with_capacity", "default", "from"]);
const HASH_HASHER_CTORS = new Set(["with_hasher", "with_capacity_and_hasher"]);
const HASH_ITER_METHODS = new Set([
  "iter",
  "iter_mut",
  "into_iter",
  "into_keys",
  "into_values",
  "keys",
  "values",
  "values_mut",
  "drain",
]);
const SORT_METHODS = new Set([
  "sort",
  "sort_by",
  "sort_by_key",
  "sort_unstable",
  "sort_unstable_by",
  "sort_unstable_by_key",
]);
const SERIALIZE_FNS = new Set([
  "to_string",
  "to_string_pretty",
  "to_vec",
  "to_vec_pretty",
  "to_writer",
  "to_writer_pretty",
  "to_value",
  "serialize",
]);

const INTERIOR_MUT_TYPES = new Set([
  "Mutex",
  "RwLock",
  "RefCell",
  "Cell",
  "UnsafeCell",
  "AtomicBool",
  "AtomicI8",
  "AtomicI16",
  "AtomicI32",
  "AtomicI64",
  "AtomicIsize",
  "AtomicU8",
  "AtomicU16",
  "AtomicU32",
  "AtomicU64",
  "AtomicUsize",
  "AtomicPtr",
]);

const FLOAT_METHODS = new Set([
  "sqrt",
  "cbrt",
  "sin",
  "cos",
  "tan",
  "asin",
  "acos",
  "atan",
  "atan2",
  "sinh",
  "cosh",
  "tanh",
  "asinh",
  "acosh",
  "atanh",
  "ln",
  "ln_1p",
  "log",
  "log2",
  "log10",
  "exp",
  "exp2",
  "exp_m1",
  "powf",
  "powi",
  "floor",
  "ceil",
  "round",
  "trunc",
  "fract",
  "recip",
  "hypot",
  "to_radians",
  "to_degrees",
  "mul_add",
  "copysign",
]);

const NON_FLOAT_METHODS = new Set([
  "to_bits",
  "total_cmp",
  "partial_cmp",
  "cmp",
  "is_nan",
  "is_finite",
  "is_infinite",
  "is_normal",
  "is_subnormal",
  "is_sign_positive",
  "is_sign_negative",
  "classify",
  "len",
  "count",
  "is_empty",
  "to_string",
  "as_str",
  "as_bytes",
  "is_some",
  "is_none",
  "is_ok",
  "is_err",
]);

const FLOAT_NON_FLOAT_CAST_TYPES = new Set([
  "i8",
  "i16",
  "i32",
  "i64",
  "i128",
  "isize",
  "u8",
  "u16",
  "u32",
  "u64",
  "u128",
  "usize",
  "bool",
  "char",
]);

const FLOAT_HAZARD_CONSTS = new Set(["NAN", "INFINITY", "NEG_INFINITY"]);

const isHashTypePath = (
  resolved: ReadonlyArray<string>,
  ctx: UseContext
): boolean => {
  const leaf = resolved[resolved.length - 1];
  if (leaf === undefined || !HASH_CONTAINERS.has(leaf)) return false;
  if (resolved.length === 1) {
    return (
      !hasAlias(ctx, leaf) ||
      hasWildcard(ctx, "std::collections") ||
      hasWildcard(ctx, "std::collections::hash_map") ||
      hasWildcard(ctx, "std::collections::hash_set")
    );
  }
  const head = resolved[0] ?? "";
  return (
    head === "std" ||
    head === "collections" ||
    head === "hashbrown" ||
    head === "hash_map" ||
    head === "hash_set"
  );
};

const isRandomStateToken = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  ctx: UseContext
): boolean => {
  for (let i = start; i <= end; i += 1) {
    if (tokens[i]?.kind !== "ident") continue;
    const p = readPathAt(tokens, i);
    if (p === undefined) continue;
    const resolved = resolvePath(p.segments, ctx);
    if (A.some(resolved, (s) => s === "RandomState" || s === "DefaultHasher"))
      return true;
    i = p.end;
  }
  return false;
};

const isInteriorMutTokens = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  ctx: UseContext,
  visited: ReadonlySet<string> = new Set(),
  depth = 0
): boolean => {
  if (depth > MAX_TYPE_ALIAS_DEPTH) return false;
  for (let i = start; i <= end; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    const p = readPathAt(tokens, i);
    if (p === undefined) continue;
    const resolved = resolvePath(p.segments, ctx);
    if (A.some(resolved, (seg) => INTERIOR_MUT_TYPES.has(seg))) return true;
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(ctx, name);
      if (alias !== undefined) {
        const visitKey = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(visitKey)) {
          const nextVisited = new Set(visited);
          nextVisited.add(visitKey);
          if (
            isInteriorMutTokens(
              alias.rhs,
              0,
              alias.rhs.length - 1,
              { scopes: ctx.scopes, scopeId: alias.scopeId },
              nextVisited,
              depth + 1
            )
          )
            return true;
        }
      }
    }
    i = p.end;
  }
  return false;
};

const isFloatZeroLiteral = (tok: RustToken): boolean => {
  if (tok.kind !== "number" || tok.isFloat !== true) return false;
  const cleaned = Str.replace(
    /(?:f32|f64)$/u,
    ""
  )(Str.replaceAll("_", "")(tok.text));
  const val = Number(cleaned);
  return Number.isFinite(val) && val === 0;
};

const unwrapParens = (
  slice: ReadonlyArray<RustToken>
): ReadonlyArray<RustToken> => {
  let cur = slice;
  while (cur.length >= 2) {
    const head = cur[0];
    const tail = cur[cur.length - 1];
    if (
      head?.kind !== "punct" ||
      head.text !== "(" ||
      tail?.kind !== "punct" ||
      tail.text !== ")"
    )
      break;
    const close = findMatchingClose(cur, 0, "(", ")");
    if (close !== cur.length - 1) break;
    cur = cur.slice(1, -1);
  }
  return cur;
};

const hasTopLevelOperator = (
  slice: ReadonlyArray<RustToken>,
  ops: ReadonlySet<string>
): ReadonlyArray<ReadonlyArray<RustToken>> | undefined => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  const parts: Array<ReadonlyArray<RustToken>> = [];
  let segStart = 0;
  for (let i = 0; i < slice.length; i += 1) {
    const t = slice[i];
    if (t?.kind === "punct") {
      if (t.text === "(") paren += 1;
      else if (t.text === ")") paren = Math.max(0, paren - 1);
      else if (t.text === "[") bracket += 1;
      else if (t.text === "]") bracket = Math.max(0, bracket - 1);
      else if (t.text === "{") brace += 1;
      else if (t.text === "}") brace = Math.max(0, brace - 1);
      else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        ops.has(t.text) &&
        i > segStart
      ) {
        parts.push(slice.slice(segStart, i));
        segStart = i + 1;
      }
    }
  }
  if (parts.length === 0) return undefined;
  parts.push(slice.slice(segStart));
  return parts;
};

const ARITH_OPS = new Set(["+", "-", "*", "/", "%"]);

const classifyFloatExpr = (
  rawSlice: ReadonlyArray<RustToken>,
  ctx: UseContext
): boolean => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];

  if (isKw(prev, "as") && last?.kind === "ident") {
    if (last.text === "f64" || last.text === "f32") return true;
    if (FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)) return false;
  }

  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "number") return only.isFloat === true;
    if (only.kind === "ident") return isFloatVar(ctx, only.text);
    return false;
  }

  const head = slice[0];
  if (
    head?.kind === "punct" &&
    (head.text === "-" ||
      head.text === "+" ||
      head.text === "*" ||
      head.text === "&")
  ) {
    const second = slice[1];
    const rest =
      head.text === "&" && isKw(second, "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return classifyFloatExpr(rest, ctx);
  }

  const arithParts = hasTopLevelOperator(slice, ARITH_OPS);
  if (arithParts !== undefined) {
    return A.some(arithParts, (part) => classifyFloatExpr(part, ctx));
  }

  if (last?.kind === "punct" && last.text === ")") {
    let depth = 0;
    let openIdx = -1;
    for (let i = slice.length - 1; i >= 0; i -= 1) {
      const t = slice[i];
      if (t?.kind === "punct") {
        if (t.text === ")") depth += 1;
        else if (t.text === "(") {
          depth -= 1;
          if (depth === 0) {
            openIdx = i;
            break;
          }
        }
      }
    }
    if (openIdx >= 2) {
      let fnNameIdx = openIdx - 1;
      if (
        slice[fnNameIdx]?.kind === "punct" &&
        slice[fnNameIdx]?.text === ">"
      ) {
        let gDepth = 0;
        for (let k = fnNameIdx; k >= 0; k -= 1) {
          const gt = slice[k];
          if (gt?.kind === "punct") {
            if (gt.text === ">") gDepth += 1;
            else if (gt.text === "<") {
              gDepth -= 1;
              if (gDepth === 0) {
                fnNameIdx =
                  k >= 2 &&
                  slice[k - 1]?.kind === "punct" &&
                  slice[k - 1]?.text === "::"
                    ? k - 2
                    : k - 1;
                break;
              }
            }
          }
        }
      }
      const fnTok = slice[fnNameIdx];
      const dotTok = slice[fnNameIdx - 1];
      if (
        fnTok?.kind === "ident" &&
        dotTok?.kind === "punct" &&
        dotTok.text === "."
      ) {
        if (NON_FLOAT_METHODS.has(fnTok.text)) return false;
        if (FLOAT_METHODS.has(fnTok.text)) return true;
        if (
          fnTok.text === "abs" ||
          fnTok.text === "min" ||
          fnTok.text === "max" ||
          fnTok.text === "clamp" ||
          fnTok.text === "signum"
        ) {
          return classifyFloatExpr(slice.slice(0, fnNameIdx - 1), ctx);
        }
        return false;
      }
      if (
        fnTok?.kind === "ident" &&
        dotTok?.kind === "punct" &&
        dotTok.text === "::"
      ) {
        const prefix = readPathAt(slice, 0);
        if (prefix !== undefined) {
          const resolved = resolvePath(prefix.segments, ctx);
          const owner = resolved[resolved.length - 2];
          if (
            (owner === "f64" || owner === "f32") &&
            !NON_FLOAT_METHODS.has(fnTok.text)
          )
            return true;
        }
        return false;
      }
    }
  }

  if (last?.kind === "ident" && prev?.kind === "punct" && prev.text === ".") {
    return isFloatVar(ctx, last.text);
  }

  const fullPath = readPathAt(slice, 0);
  if (fullPath !== undefined && fullPath.end === slice.length - 1) {
    const resolved = resolvePath(fullPath.segments, ctx);
    const owner = resolved[resolved.length - 2];
    const leaf = resolved[resolved.length - 1] ?? "";
    if (owner === "f64" || owner === "f32") return true;
    if (
      resolved.length === 1 &&
      FLOAT_HAZARD_CONSTS.has(leaf) &&
      (hasWildcard(ctx, "std::f64") ||
        hasWildcard(ctx, "std::f32") ||
        hasWildcard(ctx, "core::f64") ||
        hasWildcard(ctx, "core::f32"))
    )
      return true;
  }

  return false;
};

const INT_SUFFIX_RE = /(?:[iu](?:8|16|32|64|128|size))$/u;

const isExplicitNonFloatInit = (
  rawSlice: ReadonlyArray<RustToken>
): boolean => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const head = slice[0];
  if (
    head?.kind === "punct" &&
    (head.text === "-" ||
      head.text === "+" ||
      head.text === "&" ||
      head.text === "*")
  ) {
    const rest =
      head.text === "&" && isKw(slice[1], "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return isExplicitNonFloatInit(rest);
  }
  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "str" || only.kind === "char") return true;
    if (isKw(only, "true") || isKw(only, "false")) return true;
    if (
      only.kind === "number" &&
      only.isFloat !== true &&
      INT_SUFFIX_RE.test(only.text)
    )
      return true;
    return false;
  }
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (
    isKw(prev, "as") &&
    last?.kind === "ident" &&
    FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)
  )
    return true;
  return false;
};

const isDefiniteNonFloatExpr = (
  rawSlice: ReadonlyArray<RustToken>,
  ctx?: UseContext,
  allowIntLiteral = false
): boolean => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const head = slice[0];
  if (
    allowIntLiteral &&
    head?.kind === "punct" &&
    (head.text === "&" ||
      head.text === "*" ||
      head.text === "-" ||
      head.text === "+")
  ) {
    const rest =
      head.text === "&" && isKw(slice[1], "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return isDefiniteNonFloatExpr(rest, ctx, allowIntLiteral);
  }
  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "str" || only.kind === "char") return true;
    if (isKw(only, "true") || isKw(only, "false")) return true;
    if (allowIntLiteral && only.kind === "number" && only.isFloat !== true)
      return true;
    if (
      allowIntLiteral &&
      only.kind === "ident" &&
      ctx !== undefined &&
      isNonFloatVar(ctx, only.text)
    )
      return true;
    return false;
  }
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (
    isKw(prev, "as") &&
    last?.kind === "ident" &&
    FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)
  )
    return true;
  if (
    last?.kind === "ident" &&
    prev?.kind === "punct" &&
    prev.text === "::" &&
    slice[slice.length - 3]?.kind === "ident" &&
    slice[slice.length - 3]?.text === "Ordering"
  )
    return true;
  return false;
};

const splitTopLevelCommas = (
  slice: ReadonlyArray<RustToken>
): ReadonlyArray<ReadonlyArray<RustToken>> => {
  const parts: Array<ReadonlyArray<RustToken>> = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < slice.length; i += 1) {
    const t = slice[i];
    if (t?.kind === "punct") {
      if (t.text === "(" || t.text === "[" || t.text === "{") depth += 1;
      else if (t.text === ")" || t.text === "]" || t.text === "}")
        depth = Math.max(0, depth - 1);
      else if (t.text === "," && depth === 0) {
        parts.push(slice.slice(start, i));
        start = i + 1;
      }
    }
  }
  if (start < slice.length) parts.push(slice.slice(start));
  return parts;
};

const CMP_BOUNDARY_PUNCT = new Set([
  ";",
  "{",
  "}",
  ",",
  "&&",
  "||",
  "=",
  "=>",
  "?",
  "..",
  "..=",
]);
const CMP_BOUNDARY_KEYWORDS = new Set([
  "if",
  "while",
  "return",
  "match",
  "else",
  "let",
  "in",
  "assert",
  "where",
]);

const extractLhsOperand = (
  tokens: ReadonlyArray<RustToken>,
  opIdx: number
): ReadonlyArray<RustToken> => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  let start = opIdx;
  for (let i = opIdx - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === ")") paren += 1;
      else if (t.text === "(") {
        if (paren === 0) break;
        paren -= 1;
      } else if (t.text === "]") bracket += 1;
      else if (t.text === "[") {
        if (bracket === 0) break;
        bracket -= 1;
      } else if (t.text === "}") brace += 1;
      else if (t.text === "{") {
        if (brace === 0) break;
        brace -= 1;
      } else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        (CMP_BOUNDARY_PUNCT.has(t.text) ||
          t.text === "==" ||
          t.text === "!=" ||
          t.text === "<=" ||
          t.text === ">=" ||
          t.text === ":")
      ) {
        break;
      }
    } else if (
      t.kind === "ident" &&
      paren === 0 &&
      bracket === 0 &&
      brace === 0 &&
      CMP_BOUNDARY_KEYWORDS.has(t.text)
    ) {
      break;
    }
    start = i;
  }
  return tokens.slice(start, opIdx);
};

const extractRhsOperand = (
  tokens: ReadonlyArray<RustToken>,
  opIdx: number
): ReadonlyArray<RustToken> => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  let end = opIdx + 1;
  for (let i = opIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === "(") paren += 1;
      else if (t.text === ")") {
        if (paren === 0) break;
        paren -= 1;
      } else if (t.text === "[") bracket += 1;
      else if (t.text === "]") {
        if (bracket === 0) break;
        bracket -= 1;
      } else if (t.text === "{") {
        if (brace === 0 && paren === 0 && bracket === 0) break;
        brace += 1;
      } else if (t.text === "}") {
        if (brace === 0) break;
        brace -= 1;
      } else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        (CMP_BOUNDARY_PUNCT.has(t.text) ||
          t.text === "==" ||
          t.text === "!=" ||
          t.text === "<=" ||
          t.text === ">=")
      ) {
        break;
      }
    }
    end = i + 1;
  }
  return tokens.slice(opIdx + 1, end);
};

const isDirectHashAnnotatedLet = (
  tokens: ReadonlyArray<RustToken>,
  callIdx: number,
  ctx: UseContext
): string | undefined => {
  let letIdx = -1;
  for (let k = callIdx - 1; k >= 0; k -= 1) {
    const kt = tokens[k];
    if (
      kt?.kind === "punct" &&
      (kt.text === ";" || kt.text === "{" || kt.text === "}")
    )
      break;
    if (isKw(kt, "let")) {
      letIdx = k;
      break;
    }
  }
  if (letIdx < 0) return undefined;
  let nmIdx = letIdx + 1;
  if (isKw(tokens[nmIdx], "mut")) nmIdx += 1;
  const nmTok = tokens[nmIdx];
  if (
    nmTok?.kind !== "ident" ||
    tokens[nmIdx + 1]?.kind !== "punct" ||
    tokens[nmIdx + 1]?.text !== ":"
  )
    return undefined;
  let ti = nmIdx + 2;
  while (
    ti < callIdx &&
    ((tokens[ti]?.kind === "punct" && tokens[ti]?.text === "&") ||
      tokens[ti]?.kind === "lifetime" ||
      isKw(tokens[ti], "mut"))
  ) {
    ti += 1;
  }
  const tp = readPathAt(tokens, ti);
  if (tp === undefined) return undefined;
  const check = (
    p: { readonly segments: ReadonlyArray<string> },
    c: UseContext,
    visited: ReadonlySet<string>,
    depth: number
  ): boolean => {
    if (depth > MAX_TYPE_ALIAS_DEPTH) return false;
    const res = resolvePath(p.segments, c);
    if (isHashTypePath(res, c)) return true;
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(c, name);
      if (alias !== undefined) {
        const key = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(key)) {
          const next = new Set(visited);
          next.add(key);
          const ap = readPathAt(alias.rhs, 0);
          if (ap !== undefined)
            return check(
              ap,
              { scopes: c.scopes, scopeId: alias.scopeId },
              next,
              depth + 1
            );
        }
      }
    }
    return false;
  };
  return check(tp, ctx, new Set(), 0) ? nmTok.text : undefined;
};

const SORT_FLOW_KEYWORDS = new Set([
  "if",
  "else",
  "match",
  "loop",
  "while",
  "for",
  "return",
  "break",
  "continue",
]);

const statementEnd = (
  tokens: ReadonlyArray<RustToken>,
  from: number
): number => {
  let depth = 0;
  for (let i = from; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind === "punct") {
      if (t.text === "(" || t.text === "[" || t.text === "{") depth += 1;
      else if (t.text === ")" || t.text === "]" || t.text === "}") {
        if (depth === 0) return i;
        depth -= 1;
      } else if (t.text === ";" && depth === 0) return i;
    }
  }
  return tokens.length;
};

const SAFE_SORT_ITER_METHODS = new Set([
  "keys",
  "values",
  "iter",
  "into_iter",
  "into_keys",
  "into_values",
]);

const SAFE_COLLECT_ADAPTERS = new Set([
  "copied",
  "cloned",
  "map",
  "filter",
  "filter_map",
  "inspect",
]);

const FORMAT_IDENT_DOLLAR_RE =
  /(?<![A-Za-z0-9_])(?:r#)?([A-Za-z_][A-Za-z0-9_]*)\$/gu;

const extractFormatStringBody = (text: string): string | undefined => {
  if (Str.startsWith('"')(text) && Str.endsWith('"')(text) && text.length >= 2)
    return Str.slice(1, text.length - 1)(text);
  if (Str.startsWith("r")(text)) {
    const openQuoteOpt = Str.indexOf('"')(text);
    if (Option.isNone(openQuoteOpt) || openQuoteOpt.value < 1) return undefined;
    const openQuote = openQuoteOpt.value;
    const hashes = openQuote - 1;
    if (text.length < openQuote + 2 + hashes) return undefined;
    for (let k = 1; k <= hashes; k += 1) {
      if (text[k] !== "#") return undefined;
    }
    return Str.slice(openQuote + 1, text.length - 1 - hashes)(text);
  }
  return undefined;
};

const formatStringCapturesVar = (strText: string, varName: string): boolean => {
  const body = extractFormatStringBody(strText);
  if (body === undefined) return false;
  const rawName = `r#${varName}`;
  let idx = 0;
  while (idx < body.length) {
    const ch = body[idx];
    if (ch === "{") {
      if (body[idx + 1] === "{") {
        idx += 2;
        continue;
      }
      const closeRelOpt = Str.indexOf("}")(
        Str.slice(idx + 1, body.length)(body)
      );
      if (Option.isNone(closeRelOpt)) return false;
      const close = idx + 1 + closeRelOpt.value;
      const inner = Str.slice(idx + 1, close)(body);
      const colonOpt = Str.indexOf(":")(inner);
      const argPart = Option.isSome(colonOpt)
        ? Str.slice(0, colonOpt.value)(inner)
        : inner;
      if (argPart === varName || argPart === rawName) return true;
      if (Option.isSome(colonOpt)) {
        const specPart = Str.slice(colonOpt.value + 1, inner.length)(inner);
        FORMAT_IDENT_DOLLAR_RE.lastIndex = 0;
        let match = FORMAT_IDENT_DOLLAR_RE.exec(specPart);
        while (match !== null) {
          if (match[1] === varName) return true;
          match = FORMAT_IDENT_DOLLAR_RE.exec(specPart);
        }
      }
      idx = close + 1;
      continue;
    }
    idx += 1;
  }
  return false;
};

const macroCallCapturesVarInFormat = (
  tokens: ReadonlyArray<RustToken>,
  bangIdx: number,
  varName: string
): boolean => {
  if (tokens[bangIdx - 1]?.kind !== "ident") return false;
  const openTok = tokens[bangIdx + 1];
  if (
    openTok?.kind !== "punct" ||
    (openTok.text !== "(" && openTok.text !== "[" && openTok.text !== "{")
  )
    return false;
  let closeText = "}";
  if (openTok.text === "(") closeText = ")";
  else if (openTok.text === "[") closeText = "]";
  const closeIdx = findMatchingClose(
    tokens,
    bangIdx + 1,
    openTok.text,
    closeText
  );
  if (closeIdx < 0) return true;
  for (let k = bangIdx + 2; k < closeIdx; k += 1) {
    const tk = tokens[k];
    if (tk?.kind === "str" && formatStringCapturesVar(tk.text, varName))
      return true;
  }
  return false;
};

const classifyCollectChain = (
  tokens: ReadonlyArray<RustToken>,
  iterIdx: number,
  stmtEndIdx: number
): "btree" | "collect" | undefined => {
  const iterTok = tokens[iterIdx];
  const iterMethodTok = tokens[iterIdx + 1];
  if (
    iterTok?.kind !== "punct" ||
    iterTok.text !== "." ||
    iterMethodTok?.kind !== "ident" ||
    iterMethodTok.isRaw === true ||
    !SAFE_SORT_ITER_METHODS.has(iterMethodTok.text) ||
    tokens[iterIdx + 2]?.kind !== "punct" ||
    tokens[iterIdx + 2]?.text !== "("
  )
    return undefined;
  const iterClose = findMatchingClose(tokens, iterIdx + 2, "(", ")");
  if (iterClose < 0 || iterClose >= stmtEndIdx) return undefined;
  let cursor = iterClose + 1;
  while (cursor < stmtEndIdx) {
    const dotTok = tokens[cursor];
    const methodTok = tokens[cursor + 1];
    if (
      dotTok?.kind !== "punct" ||
      dotTok.text !== "." ||
      methodTok?.kind !== "ident" ||
      methodTok.isRaw === true
    )
      return undefined;
    let afterMethod = cursor + 2;
    let turboStart = -1;
    if (
      tokens[afterMethod]?.kind === "punct" &&
      tokens[afterMethod]?.text === "::" &&
      tokens[afterMethod + 1]?.kind === "punct" &&
      tokens[afterMethod + 1]?.text === "<"
    ) {
      const closeG = skipAngleGenerics(tokens, afterMethod + 1);
      if (closeG < 0 || closeG >= stmtEndIdx) return undefined;
      turboStart = afterMethod + 2;
      afterMethod = closeG + 1;
    }
    if (
      tokens[afterMethod]?.kind !== "punct" ||
      tokens[afterMethod]?.text !== "("
    )
      return undefined;
    const callClose = findMatchingClose(tokens, afterMethod, "(", ")");
    if (callClose < 0 || callClose >= stmtEndIdx) return undefined;
    if (methodTok.text === "collect") {
      const trailingEnd =
        callClose + 1 === stmtEndIdx ||
        (callClose + 2 === stmtEndIdx &&
          tokens[callClose + 1]?.kind === "punct" &&
          tokens[callClose + 1]?.text === "?");
      if (!trailingEnd) return undefined;
      if (turboStart >= 0) {
        const target = readPathAt(tokens, turboStart);
        const leaf = target?.segments[target.segments.length - 1];
        if (leaf === "BTreeMap" || leaf === "BTreeSet") return "btree";
      }
      return "collect";
    }
    if (!SAFE_COLLECT_ADAPTERS.has(methodTok.text)) return undefined;
    cursor = callClose + 1;
  }
  return undefined;
};

const isCollectedIntoSortedVar = (
  tokens: ReadonlyArray<RustToken>,
  iterIdx: number,
  stmtEndIdx: number
): boolean => {
  const chainKind = classifyCollectChain(tokens, iterIdx, stmtEndIdx);
  if (chainKind === "btree") return true;
  if (chainKind !== "collect") return false;
  let letIdx = -1;
  for (let i = iterIdx - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (
      t?.kind === "punct" &&
      (t.text === ";" || t.text === "{" || t.text === "}")
    )
      break;
    if (isKw(t, "let")) {
      letIdx = i;
      break;
    }
  }
  if (letIdx < 0) return false;
  let nameIdx = letIdx + 1;
  if (isKw(tokens[nameIdx], "mut")) nameIdx += 1;
  const boundTok = tokens[nameIdx];
  if (boundTok?.kind !== "ident") return false;
  const boundName = boundTok.text;
  const endTok = tokens[stmtEndIdx];
  if (endTok?.kind !== "punct" || endTok.text !== ";") return false;
  for (let i = stmtEndIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) return false;
    if (t.kind === "punct" && (t.text === "{" || t.text === "}")) return false;
    if (
      t.kind === "punct" &&
      t.text === "!" &&
      macroCallCapturesVarInFormat(tokens, i, boundName)
    )
      return false;
    if (
      t.kind === "ident" &&
      t.isRaw !== true &&
      SORT_FLOW_KEYWORDS.has(t.text)
    )
      return false;
    if (t.kind === "ident" && t.text === boundName) {
      const prev = tokens[i - 1];
      if (prev?.kind === "punct" && (prev.text === "." || prev.text === "::"))
        continue;
      const isSortStmt =
        prev?.kind === "punct" &&
        prev.text === ";" &&
        tokens[i + 1]?.kind === "punct" &&
        tokens[i + 1]?.text === "." &&
        tokens[i + 2]?.kind === "ident" &&
        tokens[i + 2]?.isRaw !== true &&
        SORT_METHODS.has(tokens[i + 2]?.text ?? "") &&
        tokens[i + 3]?.kind === "punct" &&
        tokens[i + 3]?.text === "(";
      if (!isSortStmt) return false;
      const closeArgs = findMatchingClose(tokens, i + 3, "(", ")");
      if (closeArgs < 0) return false;
      for (let a = i + 4; a < closeArgs; a += 1) {
        const at = tokens[a];
        const aprev = tokens[a - 1];
        if (
          at?.kind === "punct" &&
          at.text === "!" &&
          macroCallCapturesVarInFormat(tokens, a, boundName)
        )
          return false;
        if (
          at?.kind === "ident" &&
          at.text === boundName &&
          !(
            aprev?.kind === "punct" &&
            (aprev.text === "." || aprev.text === "::")
          )
        )
          return false;
      }
      return true;
    }
  }
  return false;
};

const byCanonicalFinding = Order.combine(
  Order.mapInput(Order.Number, (f: RustStdFinding) => f.line),
  Order.combine(
    Order.mapInput(Order.String, (f: RustStdFinding) => f.code),
    Order.combine(
      Order.mapInput(Order.String, (f: RustStdFinding) => f.kind),
      Order.mapInput(Order.String, (f: RustStdFinding) => f.symbol)
    )
  )
);

export const analyzeRustStdSource = (input: {
  readonly source: string;
  readonly filename: string;
}): ReadonlyArray<RustStdFinding> => {
  const { source, filename } = input;
  const lex = tokenizeRustSource(source);
  const out: Array<RustStdFinding> = [];
  const seen = new Set<string>();

  const record = (finding: RustStdFinding) => {
    const key = `${String(finding.line)}:${finding.kind}:${finding.symbol}`;
    if (seen.has(key)) return;
    seen.add(key);
    out.push(finding);
  };

  if (!lex.closed) {
    record({
      kind: "unclosed-rust-token",
      code: "PROOFSEAM_ANALYZER_REFUSAL",
      file: filename,
      line: lex.unclosedLine ?? 1,
      column: lex.unclosedColumn ?? 1,
      symbol: "unclosed-token",
      message: `[rust:unclosed-rust-token] ${lex.unclosedReason ?? "Unclosed Rust comment or literal"}`,
    });
    return out;
  }

  const tokens = lex.tokens;
  const scopes = buildScopeTable(tokens);
  const macroRanges: Array<readonly [number, number]> = [];

  for (let i = 0; i < tokens.length; i += 1) {
    if (inRanges(scopes.useRanges, i)) continue;
    const tok = tokens[i];
    if (tok === undefined) continue;
    const ctx = scopeCtx(scopes, i);

    if (isKw(tok, "static")) {
      if (inRanges(macroRanges, i)) continue;
      const next = tokens[i + 1];
      if (next?.kind === "ident" && next.text === "mut") {
        const name =
          tokens[i + 2]?.kind === "ident" ? tokens[i + 2]?.text : "static mut";
        record({
          kind: "global-mutable-state",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: tok.line,
          column: tok.column,
          symbol: `static mut ${name}`,
          message: `[rust:global-mutable-state] Mutable global static mut ${name} introduces cross-module shared mutable state`,
        });
        continue;
      }
      if (next?.kind === "ident") {
        let nameIdx = i + 1;
        if (next.text === "ref") nameIdx = i + 2;
        const nameTok = tokens[nameIdx];
        if (
          nameTok?.kind === "ident" &&
          tokens[nameIdx + 1]?.kind === "punct" &&
          tokens[nameIdx + 1]?.text === ":"
        ) {
          const endIdx = statementEnd(tokens, nameIdx + 2);
          if (isInteriorMutTokens(tokens, nameIdx + 2, endIdx - 1, ctx)) {
            record({
              kind: "global-mutable-state",
              code: "PROOFSEAM_UNSAFE_CODE",
              file: filename,
              line: tok.line,
              column: tok.column,
              symbol: `static ${nameTok.text}`,
              message: `[rust:global-mutable-state] Global static ${nameTok.text} wraps interior mutable state (Mutex/RwLock/RefCell/Atomic*)`,
            });
          }
        }
      }
      continue;
    }

    if (
      tok.kind === "ident" &&
      (tok.text === "lazy_static" || tok.text === "thread_local") &&
      tokens[i + 1]?.kind === "punct" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "punct" &&
      (tokens[i + 2]?.text === "{" ||
        tokens[i + 2]?.text === "(" ||
        tokens[i + 2]?.text === "[")
    ) {
      const openCh = tokens[i + 2]?.text ?? "{";
      let closeCh = "]";
      if (openCh === "{") closeCh = "}";
      else if (openCh === "(") closeCh = ")";
      const closeIdx = findMatchingClose(tokens, i + 2, openCh, closeCh);
      if (closeIdx > i + 2) {
        macroRanges.push([i + 2, closeIdx]);
        for (let k = i + 3; k < closeIdx; k += 1) {
          if (tokens[k]?.kind !== "ident" || tokens[k]?.text !== "static")
            continue;
          const afterStatic = tokens[k + 1];
          if (afterStatic?.kind === "ident" && afterStatic.text === "mut") {
            const nm =
              tokens[k + 2]?.kind === "ident" ? tokens[k + 2]?.text : "mut";
            record({
              kind: "global-mutable-state",
              code: "PROOFSEAM_UNSAFE_CODE",
              file: filename,
              line: tokens[k]?.line ?? tok.line,
              column: tokens[k]?.column ?? tok.column,
              symbol: `${tok.text}! static mut ${nm}`,
              message: `[rust:global-mutable-state] Global ${tok.text}! declares mutable static ${nm}`,
            });
            continue;
          }
          let nmIdx = k + 1;
          if (afterStatic?.kind === "ident" && afterStatic.text === "ref")
            nmIdx = k + 2;
          const nmTok = tokens[nmIdx];
          if (
            nmTok?.kind === "ident" &&
            tokens[nmIdx + 1]?.kind === "punct" &&
            tokens[nmIdx + 1]?.text === ":"
          ) {
            const endStmt = Math.min(closeIdx, statementEnd(tokens, nmIdx + 2));
            if (isInteriorMutTokens(tokens, nmIdx + 2, endStmt - 1, ctx)) {
              record({
                kind: "global-mutable-state",
                code: "PROOFSEAM_UNSAFE_CODE",
                file: filename,
                line: tokens[k]?.line ?? tok.line,
                column: tokens[k]?.column ?? tok.column,
                symbol: `${tok.text}! ${nmTok.text}`,
                message: `[rust:global-mutable-state] Global ${tok.text}! ${nmTok.text} holds mutable state (Mutex/RwLock/RefCell/Cell/Atomic*)`,
              });
            }
            k = endStmt;
          }
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "#" &&
      tokens[i + 1]?.text === "["
    ) {
      const attrEnd = findMatchingClose(tokens, i + 1, "[", "]");
      if (attrEnd > i + 1) {
        let hasSerialize = false;
        let inDerive = false;
        for (let k = i + 2; k < attrEnd; k += 1) {
          if (tokens[k]?.kind === "ident" && tokens[k]?.text === "derive")
            inDerive = true;
          if (
            inDerive &&
            tokens[k]?.kind === "ident" &&
            tokens[k]?.text === "Serialize"
          )
            hasSerialize = true;
        }
        if (hasSerialize) {
          let cursor = attrEnd + 1;
          while (
            cursor < tokens.length &&
            tokens[cursor]?.kind === "punct" &&
            tokens[cursor]?.text === "#"
          ) {
            const nextAttrEnd = findMatchingClose(tokens, cursor + 1, "[", "]");
            if (nextAttrEnd < 0) break;
            cursor = nextAttrEnd + 1;
          }
          while (
            cursor < tokens.length &&
            tokens[cursor]?.kind === "ident" &&
            tokens[cursor]?.text !== "struct" &&
            tokens[cursor]?.text !== "enum" &&
            tokens[cursor]?.text !== "fn"
          ) {
            if (
              tokens[cursor]?.text === "pub" &&
              tokens[cursor + 1]?.kind === "punct" &&
              tokens[cursor + 1]?.text === "("
            ) {
              const pEnd = findMatchingClose(tokens, cursor + 1, "(", ")");
              cursor = pEnd >= 0 ? pEnd + 1 : cursor + 1;
            } else cursor += 1;
          }
          if (
            tokens[cursor]?.kind === "ident" &&
            (tokens[cursor]?.text === "struct" ||
              tokens[cursor]?.text === "enum")
          ) {
            let openBrace = cursor + 1;
            while (
              openBrace < tokens.length &&
              !(
                tokens[openBrace]?.kind === "punct" &&
                tokens[openBrace]?.text === "{"
              ) &&
              !(
                tokens[openBrace]?.kind === "punct" &&
                tokens[openBrace]?.text === ";"
              )
            ) {
              openBrace += 1;
            }
            if (tokens[openBrace]?.text === "{") {
              const closeBrace = findMatchingClose(tokens, openBrace, "{", "}");
              if (closeBrace > openBrace) {
                for (let f = openBrace + 1; f < closeBrace; f += 1) {
                  if (tokens[f]?.kind !== "ident") continue;
                  const fp = readPathAt(tokens, f);
                  if (fp === undefined) continue;
                  const fCtx = scopeCtx(scopes, f);
                  const resolved = resolvePath(fp.segments, fCtx);
                  if (isHashTypePath(resolved, fCtx)) {
                    record({
                      kind: "hashmap-nondeterminism",
                      code: "PROOFSEAM_NONDETERMINISM",
                      file: filename,
                      line: fp.line,
                      column: fp.column,
                      symbol: `Serialize:${resolved[resolved.length - 1] ?? "HashMap"}`,
                      message: `[rust:hashmap-nondeterminism] Serializing ${resolved[resolved.length - 1] ?? "HashMap"} emits keys in nondeterministic RandomState order; use BTreeMap/BTreeSet`,
                    });
                    f = fp.end;
                  }
                }
              }
            }
          }
        }
      }
      continue;
    }

    if (tok.kind === "ident" && tok.text === "for") {
      if (tokens[i + 1]?.kind === "punct" && tokens[i + 1]?.text === "<")
        continue;
      let inIdx = i + 1;
      while (
        inIdx < tokens.length &&
        !(tokens[inIdx]?.kind === "ident" && tokens[inIdx]?.text === "in") &&
        !(
          tokens[inIdx]?.kind === "punct" &&
          (tokens[inIdx]?.text === "{" || tokens[inIdx]?.text === ";")
        )
      ) {
        inIdx += 1;
      }
      if (tokens[inIdx]?.kind === "ident" && tokens[inIdx]?.text === "in") {
        let targetIdx = inIdx + 1;
        while (
          targetIdx < tokens.length &&
          ((tokens[targetIdx]?.kind === "punct" &&
            (tokens[targetIdx]?.text === "&" ||
              tokens[targetIdx]?.text === "*")) ||
            (tokens[targetIdx]?.kind === "ident" &&
              tokens[targetIdx]?.text === "mut"))
        ) {
          targetIdx += 1;
        }
        const t0 = tokens[targetIdx];
        let matchedName: string | undefined;
        if (t0?.kind === "ident" && isHashVar(ctx, t0.text)) {
          matchedName = t0.text;
        } else if (
          t0?.kind === "ident" &&
          tokens[targetIdx + 1]?.kind === "punct" &&
          tokens[targetIdx + 1]?.text === "." &&
          tokens[targetIdx + 2]?.kind === "ident" &&
          hasHashField(ctx, tokens[targetIdx + 2]?.text ?? "")
        ) {
          matchedName = `${t0.text}.${tokens[targetIdx + 2]?.text ?? ""}`;
        }
        if (matchedName !== undefined) {
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: tok.line,
            column: tok.column,
            symbol: `for-in:${matchedName}`,
            message: `[rust:hashmap-nondeterminism] Direct iteration over HashMap/HashSet ${matchedName} has nondeterministic RandomState order; use BTreeMap/BTreeSet or sort keys`,
          });
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      tokens[i + 1]?.text === "partial_cmp" &&
      tokens[i + 2]?.kind === "punct" &&
      tokens[i + 2]?.text === "("
    ) {
      const closeArgs = findMatchingClose(tokens, i + 2, "(", ")");
      if (
        closeArgs > i + 2 &&
        tokens[closeArgs + 1]?.kind === "punct" &&
        tokens[closeArgs + 1]?.text === "." &&
        tokens[closeArgs + 2]?.kind === "ident" &&
        (tokens[closeArgs + 2]?.text === "unwrap" ||
          tokens[closeArgs + 2]?.text === "expect") &&
        tokens[closeArgs + 3]?.kind === "punct" &&
        tokens[closeArgs + 3]?.text === "("
      ) {
        const recv = extractLhsOperand(tokens, i);
        if (!isDefiniteNonFloatExpr(recv, ctx, true)) {
          const unwrapName = tokens[closeArgs + 2]?.text ?? "unwrap";
          record({
            kind: "float-equality-or-nan",
            code: "PROOFSEAM_UNSAFE_CODE",
            file: filename,
            line: tokens[i + 1]?.line ?? tok.line,
            column: tokens[i + 1]?.column ?? tok.column,
            symbol: `partial_cmp.${unwrapName}`,
            message: `[rust:float-equality-or-nan] .partial_cmp(...).${unwrapName}() panics on NaN; use .total_cmp(...) or handle None explicitly`,
          });
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      HASH_ITER_METHODS.has(tokens[i + 1]?.text ?? "") &&
      tokens[i + 2]?.kind === "punct" &&
      tokens[i + 2]?.text === "("
    ) {
      const recv = tokens[i - 1];
      if (recv?.kind === "ident" && isHashVar(ctx, recv.text)) {
        const endIdx = statementEnd(tokens, i);
        if (!isCollectedIntoSortedVar(tokens, i, endIdx)) {
          const method = tokens[i + 1]?.text ?? "iter";
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: tokens[i + 1]?.line ?? tok.line,
            column: tokens[i + 1]?.column ?? tok.column,
            symbol: `${recv.text}.${method}`,
            message: `[rust:hashmap-nondeterminism] Unsorted HashMap/HashSet iteration ${recv.text}.${method}() depends on RandomState hash order; use BTreeMap/BTreeSet or sort keys`,
          });
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      tokens[i + 1]?.text === "collect"
    ) {
      if (
        tokens[i + 2]?.kind === "punct" &&
        tokens[i + 2]?.text === "::" &&
        tokens[i + 3]?.kind === "punct" &&
        tokens[i + 3]?.text === "<"
      ) {
        const tp = readPathAt(tokens, i + 4);
        if (tp !== undefined) {
          const resolved = resolvePath(tp.segments, ctx);
          if (isHashTypePath(resolved, ctx)) {
            const container = resolved[resolved.length - 1] ?? "HashMap";
            record({
              kind: "hashmap-nondeterminism",
              code: "PROOFSEAM_NONDETERMINISM",
              file: filename,
              line: tokens[i + 1]?.line ?? tok.line,
              column: tokens[i + 1]?.column ?? tok.column,
              symbol: `collect::<${container}>`,
              message: `[rust:hashmap-nondeterminism] Collecting into ${container} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
            });
          }
        }
      } else if (
        tokens[i + 2]?.kind === "punct" &&
        tokens[i + 2]?.text === "("
      ) {
        const nm = isDirectHashAnnotatedLet(tokens, i, ctx);
        if (nm !== undefined) {
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: tokens[i + 1]?.line ?? tok.line,
            column: tokens[i + 1]?.column ?? tok.column,
            symbol: `collect:${nm}`,
            message: `[rust:hashmap-nondeterminism] Collecting into HashMap/HashSet ${nm} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
          });
        }
      }
      continue;
    }

    if (tok.kind === "punct" && (tok.text === "==" || tok.text === "!=")) {
      const lhs = extractLhsOperand(tokens, i);
      const rhs = extractRhsOperand(tokens, i);
      if (
        !isDefiniteNonFloatExpr(lhs, ctx) &&
        !isDefiniteNonFloatExpr(rhs, ctx) &&
        (classifyFloatExpr(lhs, ctx) || classifyFloatExpr(rhs, ctx))
      ) {
        record({
          kind: "float-equality-or-nan",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: tok.line,
          column: tok.column,
          symbol: `float ${tok.text}`,
          message: `[rust:float-equality-or-nan] Direct floating-point ${tok.text} comparison is NaN-unsafe and precision-fragile; use total_cmp, to_bits, or bounded epsilon`,
        });
      }
      continue;
    }

    if (tok.kind === "punct" && tok.text === "/") {
      const next = tokens[i + 1];
      const zeroTok =
        next?.kind === "punct" && next.text === "-" ? tokens[i + 2] : next;
      if (zeroTok !== undefined && isFloatZeroLiteral(zeroTok)) {
        record({
          kind: "float-equality-or-nan",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: tok.line,
          column: tok.column,
          symbol: "div-by-float-zero",
          message: `[rust:float-equality-or-nan] Division by float zero literal produces NaN or INFINITY`,
        });
      }
      continue;
    }

    if (
      tok.kind === "ident" ||
      (tok.kind === "punct" &&
        tok.text === "::" &&
        tokens[i + 1]?.kind === "ident")
    ) {
      const prev = tokens[i - 1];
      if (prev?.kind === "punct" && (prev.text === "." || prev.text === "::"))
        continue;
      const pathHit = readPathAt(tokens, i);
      if (pathHit === undefined) continue;
      const resolved = resolvePath(pathHit.segments, ctx);
      const joined = A.join(resolved, "::");
      const last = resolved[resolved.length - 1] ?? "";
      const prevSeg = resolved[resolved.length - 2];
      const nextTok = tokens[pathHit.end + 1];
      const isCallOrPath =
        pathHit.segments.length >= 2 ||
        (nextTok?.kind === "punct" &&
          (nextTok.text === "(" || nextTok.text === "::"));

      if (
        last === "partial_cmp" &&
        (prevSeg === "PartialOrd" || prevSeg === "f64" || prevSeg === "f32") &&
        nextTok?.kind === "punct" &&
        nextTok.text === "("
      ) {
        const closeArgs = findMatchingClose(tokens, pathHit.end + 1, "(", ")");
        if (
          closeArgs > pathHit.end + 1 &&
          tokens[closeArgs + 1]?.kind === "punct" &&
          tokens[closeArgs + 1]?.text === "." &&
          tokens[closeArgs + 2]?.kind === "ident" &&
          (tokens[closeArgs + 2]?.text === "unwrap" ||
            tokens[closeArgs + 2]?.text === "expect") &&
          tokens[closeArgs + 3]?.kind === "punct" &&
          tokens[closeArgs + 3]?.text === "("
        ) {
          const args = splitTopLevelCommas(
            tokens.slice(pathHit.end + 2, closeArgs)
          );
          const isKnownNonFloatCall =
            prevSeg === "PartialOrd" &&
            args.length > 0 &&
            A.every(args, (arg) => isDefiniteNonFloatExpr(arg, ctx, true));
          if (!isKnownNonFloatCall) {
            const unwrapName = tokens[closeArgs + 2]?.text ?? "unwrap";
            record({
              kind: "float-equality-or-nan",
              code: "PROOFSEAM_UNSAFE_CODE",
              file: filename,
              line: pathHit.line,
              column: pathHit.column,
              symbol: `${prevSeg}::partial_cmp.${unwrapName}`,
              message: `[rust:float-equality-or-nan] ${prevSeg}::partial_cmp(...).${unwrapName}() panics on NaN; use total_cmp`,
            });
          }
        }
      }

      if (
        (prevSeg === "f64" || prevSeg === "f32") &&
        FLOAT_HAZARD_CONSTS.has(last)
      ) {
        record({
          kind: "float-equality-or-nan",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: pathHit.line,
          column: pathHit.column,
          symbol: `${prevSeg}::${last}`,
          message: `[rust:float-equality-or-nan] Unguarded floating-point ${prevSeg}::${last} constant propagates non-finite values`,
        });
      } else if (
        resolved.length === 1 &&
        FLOAT_HAZARD_CONSTS.has(last) &&
        (hasWildcard(ctx, "std::f64") ||
          hasWildcard(ctx, "std::f32") ||
          hasWildcard(ctx, "core::f64") ||
          hasWildcard(ctx, "core::f32"))
      ) {
        record({
          kind: "float-equality-or-nan",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: pathHit.line,
          column: pathHit.column,
          symbol: last,
          message: `[rust:float-equality-or-nan] Unguarded floating-point ${last} constant propagates non-finite values`,
        });
      }

      const ownerPath = resolved.slice(0, -1);
      if (isHashTypePath(ownerPath, ctx)) {
        const container = ownerPath[ownerPath.length - 1] ?? "HashMap";
        if (HASH_CTORS.has(last)) {
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: pathHit.line,
            column: pathHit.column,
            symbol: `${container}::${last}`,
            message: `[rust:hashmap-nondeterminism] ${container}::${last} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
          });
        } else if (
          HASH_HASHER_CTORS.has(last) &&
          nextTok?.kind === "punct" &&
          nextTok.text === "("
        ) {
          const closeArgs = findMatchingClose(
            tokens,
            pathHit.end + 1,
            "(",
            ")"
          );
          if (
            closeArgs > pathHit.end + 1 &&
            isRandomStateToken(tokens, pathHit.end + 2, closeArgs - 1, ctx)
          ) {
            record({
              kind: "hashmap-nondeterminism",
              code: "PROOFSEAM_NONDETERMINISM",
              file: filename,
              line: pathHit.line,
              column: pathHit.column,
              symbol: `${container}::${last}`,
              message: `[rust:hashmap-nondeterminism] ${container}::${last} with RandomState produces nondeterministic iteration order; use BTreeMap/BTreeSet`,
            });
          }
        }
      }

      if (prevSeg === "Default" && last === "default") {
        const nm = isDirectHashAnnotatedLet(tokens, i, ctx);
        if (nm !== undefined) {
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: pathHit.line,
            column: pathHit.column,
            symbol: `Default::default:${nm}`,
            message: `[rust:hashmap-nondeterminism] Default-initializing HashMap/HashSet ${nm} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
          });
        }
      }

      if (prevSeg === "RandomState" && (last === "new" || last === "default")) {
        record({
          kind: "hashmap-nondeterminism",
          code: "PROOFSEAM_NONDETERMINISM",
          file: filename,
          line: pathHit.line,
          column: pathHit.column,
          symbol: `RandomState::${last}`,
          message: `[rust:hashmap-nondeterminism] RandomState::${last} seeds hashing with OS randomness; use a deterministic hasher or BTreeMap/BTreeSet`,
        });
      }

      if (
        SERIALIZE_FNS.has(last) &&
        nextTok?.kind === "punct" &&
        nextTok.text === "("
      ) {
        const closeArgs = findMatchingClose(tokens, pathHit.end + 1, "(", ")");
        if (closeArgs > pathHit.end + 1) {
          for (let a = pathHit.end + 2; a < closeArgs; a += 1) {
            const at = tokens[a];
            if (at?.kind === "ident" && isHashVar(ctx, at.text)) {
              record({
                kind: "hashmap-nondeterminism",
                code: "PROOFSEAM_NONDETERMINISM",
                file: filename,
                line: pathHit.line,
                column: pathHit.column,
                symbol: `${joined}(${at.text})`,
                message: `[rust:hashmap-nondeterminism] Serializing HashMap/HashSet ${at.text} via ${joined} emits nondeterministic key order; use BTreeMap/BTreeSet`,
              });
              break;
            }
          }
        }
      }

      const isTypeAnnotation =
        prev?.kind === "punct" && (prev.text === "->" || prev.text === ":");
      const isWallClock =
        (last === "SystemTime" &&
          !isTypeAnnotation &&
          (resolved.length === 1 || prevSeg === "time")) ||
        (prevSeg === "SystemTime" &&
          last !== "UNIX_EPOCH" &&
          (resolved.length === 2 ||
            resolved[resolved.length - 3] === "time")) ||
        (last === "Instant" && (resolved.length === 1 || prevSeg === "time")) ||
        (prevSeg === "Instant" &&
          (resolved.length === 2 || resolved[resolved.length - 3] === "time"));

      const isOsRng =
        (last === "thread_rng" && isCallOrPath) ||
        last === "ThreadRng" ||
        last === "OsRng" ||
        prevSeg === "OsRng" ||
        last === "from_entropy" ||
        last === "from_os_rng" ||
        last === "try_from_os_rng" ||
        (prevSeg === "rand" &&
          isCallOrPath &&
          (last === "rng" ||
            last === "random" ||
            last === "random_bool" ||
            last === "random_range" ||
            last === "random_iter")) ||
        (resolved.length === 1 &&
          (last === "rng" ||
            last === "random" ||
            last === "random_bool" ||
            last === "random_range" ||
            last === "random_iter") &&
          hasWildcard(ctx, "rand") &&
          nextTok?.kind === "punct" &&
          (nextTok.text === "(" || nextTok.text === "::")) ||
        (prevSeg === "getrandom" && isCallOrPath) ||
        (last === "getrandom" &&
          nextTok?.kind === "punct" &&
          (nextTok.text === "(" || nextTok.text === "::"));

      if (isWallClock || isOsRng) {
        const prevIdent = tokens[i - 1];
        const isDeclName =
          prevIdent?.kind === "ident" &&
          (prevIdent.text === "fn" ||
            prevIdent.text === "struct" ||
            prevIdent.text === "enum" ||
            prevIdent.text === "trait" ||
            prevIdent.text === "mod");
        if (!isDeclName) {
          record({
            kind: "wall-clock-or-os-rng",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: pathHit.line,
            column: pathHit.column,
            symbol: joined,
            message: `[rust:wall-clock-or-os-rng] Nondeterministic wall-clock or OS RNG source ${joined}; inject deterministic clock or seeded PRNG`,
          });
        }
      }

      if (!inRanges(macroRanges, pathHit.end)) i = pathHit.end;
    }
  }

  return A.sort(byCanonicalFinding)(out);
};

export const collectRustStdDiagnostics = (input: {
  readonly source: string;
  readonly filename: string;
}): ReadonlyArray<C.DiagnosticFinding> =>
  A.map(analyzeRustStdSource(input), (f) => ({
    code: f.code,
    severity: "error" as const,
    file: f.file,
    line: f.line,
    message: f.message,
  }));
