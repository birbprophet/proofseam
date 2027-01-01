import * as A from "effect/Array";
import * as Str from "effect/String";

import type { RustToken } from "./rust-lex.ts";
import type { CoverageExportKind, LocatedExport } from "./schemas.ts";

const isPunct = (tok: RustToken | undefined, val: string): boolean =>
  tok !== undefined && tok.kind === "punct" && tok.value === val;

const isIdent = (tok: RustToken | undefined, val?: string): boolean =>
  tok !== undefined &&
  tok.kind === "ident" &&
  !tok.raw &&
  (val === undefined || tok.value === val);

const skipBalanced = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  let i = start;
  while (i < tokens.length) {
    if (isPunct(tokens[i], open)) depth += 1;
    else if (isPunct(tokens[i], close)) {
      depth -= 1;
      if (depth === 0) return i + 1;
    }
    i += 1;
  }
  return -1;
};

export interface RustAttrSummary {
  readonly wasmBindgen: boolean;
  readonly noMangle: boolean;
  readonly cfgTest: boolean;
}

const isCfgTestTokens = (inner: ReadonlyArray<RustToken>): boolean => {
  if (inner.length === 0) return false;
  if (!isIdent(inner[0], "cfg")) return false;
  if (!isPunct(inner[1], "(")) return false;
  if (inner.length === 4 && isIdent(inner[2], "test") && isPunct(inner[3], ")"))
    return true;
  if (isIdent(inner[2], "all") && isPunct(inner[3], "(")) {
    let depth = 0;
    for (let i = 3; i < inner.length; i += 1) {
      if (isPunct(inner[i], "(")) depth += 1;
      else if (isPunct(inner[i], ")")) {
        depth -= 1;
        if (depth === 0) break;
      } else if (depth === 1 && isIdent(inner[i], "test")) {
        return true;
      }
    }
  }
  return false;
};

const isWasmBindgenAttr = (inner: ReadonlyArray<RustToken>): boolean =>
  isIdent(inner[0], "wasm_bindgen");

const isNoMangleAttr = (inner: ReadonlyArray<RustToken>): boolean =>
  isIdent(inner[0], "no_mangle") ||
  (isIdent(inner[0], "unsafe") &&
    isPunct(inner[1], "(") &&
    isIdent(inner[2], "no_mangle") &&
    isPunct(inner[3], ")"));

interface RustUseTarget {
  readonly name: string;
  readonly line: number;
  readonly col: number;
}

const parseUseTargets = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): ReadonlyArray<RustUseTarget> => {
  const out: Array<RustUseTarget> = [];
  const walkGroup = (
    idx: number,
    end: number,
    parent: string | undefined
  ): void => {
    let i = idx;
    while (i < end) {
      if (isPunct(tokens[i], ",")) {
        i += 1;
        continue;
      }
      let j = i;
      let depth = 0;
      while (j < end) {
        if (isPunct(tokens[j], "{")) depth += 1;
        else if (isPunct(tokens[j], "}")) depth -= 1;
        else if (isPunct(tokens[j], ",") && depth === 0) break;
        j += 1;
      }
      walkItem(i, j, parent);
      i = j + 1;
    }
  };
  const walkItem = (
    idx: number,
    end: number,
    parent: string | undefined
  ): void => {
    let i = idx;
    let lastSegment = parent;
    while (i < end) {
      const tok = tokens[i];
      if (tok?.kind === "ident" && !isIdent(tok, "as")) {
        lastSegment = tok.value;
      }
      if (isPunct(tok, "{")) {
        const closeIdx = skipBalanced(tokens, i, "{", "}");
        if (closeIdx > i && closeIdx - 1 <= end) {
          walkGroup(i + 1, closeIdx - 1, lastSegment);
        }
        return;
      }
      if (isIdent(tok, "as") && i + 1 < end) {
        const alias = tokens[i + 1];
        if (alias?.kind === "ident" && alias.value !== "_")
          out.push({ name: alias.value, line: alias.line, col: alias.col });
        return;
      }
      i += 1;
    }
    const last = tokens[end - 1];
    if (last === undefined) return;
    if (last.kind === "ident") {
      if (last.value === "self" && !last.raw) {
        if (
          parent !== undefined &&
          parent !== "self" &&
          parent !== "super" &&
          parent !== "crate"
        ) {
          out.push({ name: parent, line: last.line, col: last.col });
        }
      } else {
        out.push({ name: last.value, line: last.line, col: last.col });
      }
    } else if (isPunct(last, "*")) {
      out.push({ name: "*", line: last.line, col: last.col });
    }
  };
  let end = start;
  while (end < tokens.length && !isPunct(tokens[end], ";")) end += 1;
  walkItem(start, end, undefined);
  return out;
};

const stepHeaderDelim = (
  stack: Array<string>,
  tok: RustToken | undefined
): void => {
  const top = stack[stack.length - 1];
  if (isPunct(tok, "{")) stack.push("{");
  else if (isPunct(tok, "}")) {
    if (top === "{") stack.pop();
  } else if (isPunct(tok, "(")) stack.push("(");
  else if (isPunct(tok, ")")) {
    if (top === "(") stack.pop();
  } else if (isPunct(tok, "[")) stack.push("[");
  else if (isPunct(tok, "]")) {
    if (top === "[") stack.pop();
  } else if (isPunct(tok, "<") && top !== "{") {
    stack.push("<");
  } else if (isPunct(tok, ">") && top === "<") {
    stack.pop();
  }
};

const findImplBodyOpen = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): number => {
  const delimStack: Array<string> = [];
  for (let k = start; k < tokens.length; k += 1) {
    const tok = tokens[k];
    if (delimStack.length === 0) {
      if (isPunct(tok, "{")) return k;
      if (isPunct(tok, ";")) return -1;
    }
    stepHeaderDelim(delimStack, tok);
  }
  return -1;
};

const skipLeadingImplGenerics = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): number => {
  let idx = start;
  if (isPunct(tokens[idx], "<")) {
    const delimStack: Array<string> = [];
    while (idx < end) {
      stepHeaderDelim(delimStack, tokens[idx]);
      idx += 1;
      if (delimStack.length === 0) break;
    }
  }
  return idx;
};

const tokenText = (tok: RustToken): string => {
  if (tok.kind === "lifetime") return `'${tok.value}`;
  if (tok.kind === "ident") return tok.raw ? `r#${tok.value}` : tok.value;
  if (tok.kind === "string") return `"${tok.value}"`;
  return tok.value;
};

const isWordLikeToken = (tok: RustToken): boolean =>
  tok.kind === "ident" ||
  tok.kind === "number" ||
  tok.kind === "lifetime" ||
  tok.kind === "string";

const needsTokenSpace = (prev: RustToken, cur: RustToken): boolean =>
  isWordLikeToken(prev) && isWordLikeToken(cur);

const formatRustTokens = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): string => {
  let out = "";
  let prev: RustToken | undefined;
  for (let idx = start; idx < end; idx += 1) {
    const tok = tokens[idx];
    if (tok === undefined) continue;
    if (prev !== undefined && needsTokenSpace(prev, tok)) out += " ";
    out += tokenText(tok);
    prev = tok;
  }
  return out;
};

const resolveImplPath = (
  modParts: ReadonlyArray<string>,
  rawPath: string
): string => {
  if (Str.startsWith("crate::")(rawPath)) return Str.slice(7)(rawPath);
  const mods = [...modParts];
  let rest = rawPath;
  while (Str.startsWith("super::")(rest) || Str.startsWith("self::")(rest)) {
    if (Str.startsWith("super::")(rest)) {
      rest = Str.slice(7)(rest);
      if (mods.length > 0) mods.pop();
    } else {
      rest = Str.slice(6)(rest);
    }
  }
  return mods.length === 0 ? rest : `${A.join(mods, "::")}::${rest}`;
};

const extractImplTarget = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  modParts: ReadonlyArray<string>
): string | null => {
  const delimStack: Array<string> = [];
  let forIdx = -1;
  let headerEnd = end;
  for (let idx = start; idx < end; idx += 1) {
    const tok = tokens[idx];
    if (delimStack.length === 0) {
      if (forIdx < 0 && isIdent(tok, "for")) {
        forIdx = idx;
        continue;
      }
      if (isIdent(tok, "where")) {
        headerEnd = idx;
        break;
      }
    }
    stepHeaderDelim(delimStack, tok);
  }
  if (forIdx >= 0) {
    const traitStart = skipLeadingImplGenerics(tokens, start, forIdx);
    const traitText = formatRustTokens(tokens, traitStart, forIdx);
    const targetText = formatRustTokens(tokens, forIdx + 1, headerEnd);
    if (targetText.length === 0) return null;
    const resolvedTarget = resolveImplPath(modParts, targetText);
    if (traitText.length === 0) return resolvedTarget;
    const resolvedTrait =
      Str.startsWith("crate::")(traitText) ||
      Str.startsWith("super::")(traitText) ||
      Str.startsWith("self::")(traitText)
        ? resolveImplPath(modParts, traitText)
        : traitText;
    return `<${resolvedTarget} as ${resolvedTrait}>`;
  }
  const targetStart = skipLeadingImplGenerics(tokens, start, headerEnd);
  const targetText = formatRustTokens(tokens, targetStart, headerEnd);
  if (targetText.length === 0) return null;
  return resolveImplPath(modParts, targetText);
};

export type RustBlockFrame =
  | {
      readonly kind: "mod";
      readonly name: string | null;
      readonly visible: boolean;
    }
  | {
      readonly kind: "impl" | "wasm_impl";
      readonly target: string | null;
      readonly visible: boolean;
    }
  | {
      readonly kind: "skip";
      readonly visible: false;
    };

const currentModParts = (
  stack: ReadonlyArray<RustBlockFrame>
): ReadonlyArray<string> => {
  const parts: Array<string> = [];
  for (const frame of stack) {
    if (frame.kind === "mod" && frame.name !== null) parts.push(frame.name);
  }
  return parts;
};

const qualifyRustSymbol = (
  stack: ReadonlyArray<RustBlockFrame>,
  leaf: string
): string => {
  for (let i = stack.length - 1; i >= 0; i -= 1) {
    const frame = stack[i];
    if (frame?.kind === "impl" || frame?.kind === "wasm_impl") {
      return frame.target !== null ? `${frame.target}::${leaf}` : leaf;
    }
  }
  const parts = currentModParts(stack);
  return parts.length === 0 ? leaf : `${A.join(parts, "::")}::${leaf}`;
};

const recordRustExport = (input: {
  readonly file: string;
  readonly stack: ReadonlyArray<RustBlockFrame>;
  readonly found: Array<LocatedExport>;
  readonly leaf: string;
  readonly baseKind: CoverageExportKind;
  readonly line: number;
  readonly col: number;
  readonly curAttrs: RustAttrSummary;
  readonly effectiveExternalPub: boolean;
  readonly isExternalPub: boolean;
}): void => {
  const tagList: Array<string> = [];
  const frame = input.stack[input.stack.length - 1] ?? {
    kind: "mod",
    name: null,
    visible: true,
  };
  const inWasmImpl = frame.kind === "wasm_impl" && input.isExternalPub;
  if (input.curAttrs.wasmBindgen || inWasmImpl) tagList.push("wasm_bindgen");
  if (input.curAttrs.noMangle) tagList.push("no_mangle");
  let kind: CoverageExportKind = input.baseKind;
  if (!input.effectiveExternalPub) {
    if (tagList.includes("wasm_bindgen")) kind = "rust_wasm_bindgen";
    else if (tagList.includes("no_mangle")) kind = "rust_no_mangle";
  }
  input.found.push({
    export: {
      file: input.file,
      symbol: qualifyRustSymbol(input.stack, input.leaf),
      kind,
      line: input.line,
      attributes: tagList,
    },
    col: input.col,
  });
};

const handleRustItem = (input: {
  readonly file: string;
  readonly tokens: ReadonlyArray<RustToken>;
  readonly j: number;
  readonly stack: Array<RustBlockFrame>;
  readonly found: Array<LocatedExport>;
  readonly curAttrs: RustAttrSummary;
  readonly isExternalPub: boolean;
  readonly isRestrictedPub: boolean;
  readonly effectiveExternalPub: boolean;
  readonly shouldExport: boolean;
}): { readonly nextI: number; readonly atStmtStart: boolean } | undefined => {
  const { tokens, j, stack, found, curAttrs } = input;
  const kw = tokens[j];
  const frame = stack[stack.length - 1] ?? {
    kind: "mod",
    name: null,
    visible: true,
  };
  const emit = (
    leaf: string,
    baseKind: CoverageExportKind,
    line: number,
    col: number,
    effectivePub: boolean,
    extPub: boolean
  ): void => {
    recordRustExport({
      file: input.file,
      stack,
      found,
      leaf,
      baseKind,
      line,
      col,
      curAttrs,
      effectiveExternalPub: effectivePub,
      isExternalPub: extPub,
    });
  };

  if (isIdent(kw, "impl")) {
    const k = findImplBodyOpen(tokens, j + 1);
    if (k >= 0) {
      if (curAttrs.cfgTest) {
        stack.push({ kind: "skip", visible: false });
      } else {
        stack.push({
          kind: curAttrs.wasmBindgen ? "wasm_impl" : "impl",
          target: extractImplTarget(tokens, j + 1, k, currentModParts(stack)),
          visible: true,
        });
      }
      return { nextI: k + 1, atStmtStart: true };
    }
  }

  if (isIdent(kw, "fn")) {
    const nameTok = tokens[j + 1];
    if (input.shouldExport && nameTok?.kind === "ident") {
      emit(
        nameTok.value,
        "rust_pub_fn",
        nameTok.line,
        nameTok.col,
        input.effectiveExternalPub,
        input.isExternalPub
      );
    }
    return { nextI: j + 1, atStmtStart: false };
  }

  if (isIdent(kw, "const")) {
    const nameTok = tokens[j + 1];
    if (
      input.shouldExport &&
      nameTok?.kind === "ident" &&
      nameTok.value !== "_"
    ) {
      emit(
        nameTok.value,
        "rust_pub_const",
        nameTok.line,
        nameTok.col,
        input.effectiveExternalPub,
        input.isExternalPub
      );
    }
    return { nextI: j + 1, atStmtStart: false };
  }

  if (isIdent(kw, "static")) {
    const next = tokens[j + 1];
    const nameTok = isIdent(next, "mut") ? tokens[j + 2] : next;
    if (
      input.shouldExport &&
      nameTok?.kind === "ident" &&
      nameTok.value !== "_"
    ) {
      emit(
        nameTok.value,
        "rust_pub_static",
        nameTok.line,
        nameTok.col,
        input.effectiveExternalPub,
        input.isExternalPub
      );
    }
    return { nextI: j + 1, atStmtStart: false };
  }

  if (
    isIdent(kw, "struct") ||
    isIdent(kw, "enum") ||
    isIdent(kw, "trait") ||
    isIdent(kw, "type")
  ) {
    const nameTok = tokens[j + 1];
    if (
      input.shouldExport &&
      nameTok?.kind === "ident" &&
      frame.kind === "mod"
    ) {
      let baseKind: CoverageExportKind = "rust_pub_type";
      if (isIdent(kw, "struct")) baseKind = "rust_pub_struct";
      else if (isIdent(kw, "enum")) baseKind = "rust_pub_enum";
      else if (isIdent(kw, "trait")) baseKind = "rust_pub_trait";
      emit(
        nameTok.value,
        baseKind,
        nameTok.line,
        nameTok.col,
        input.effectiveExternalPub,
        input.isExternalPub
      );
    }
    return { nextI: j + 1, atStmtStart: false };
  }

  if (isIdent(kw, "use")) {
    if (
      input.effectiveExternalPub &&
      !input.isRestrictedPub &&
      !curAttrs.cfgTest &&
      frame.kind === "mod"
    ) {
      const targets = parseUseTargets(tokens, j + 1);
      for (const t of targets) {
        emit(t.name, "rust_pub_use", t.line, t.col, true, true);
      }
    }
    return { nextI: j + 1, atStmtStart: false };
  }

  return undefined;
};

export const coverageRustParseOps = {
  handleRustItem,
  isCfgTestTokens,
  isIdent,
  isNoMangleAttr,
  isPunct,
  isWasmBindgenAttr,
  skipBalanced,
};
