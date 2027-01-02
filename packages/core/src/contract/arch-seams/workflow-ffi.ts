import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { rustLexOps, type RustToken } from "../config-parity-seam/rust-lex.ts";
import {
  analyzeRustScopes,
  rustScopeOps,
} from "../config-parity-seam/rust-scope.ts";
import type { SeamRec } from "../seam-value.ts";
import { matchesSourceGlob } from "../source-glob.ts";
import { parseStrictJson } from "../strict-json.ts";
import { sha256Digest } from "../text.ts";
import { parseWorkflowYaml } from "../workflow-yaml.ts";
import {
  type ArchSeamFinding,
  AssetManifest,
  FfiManifest,
  type FfiType,
  type ObservedAssetFile,
  type WorkflowFfiSeamDecl,
} from "./schema.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const toProbeSample = (pattern: string): string =>
  Str.replaceAll(
    "**",
    "__ps_dir__/__ps_sub__"
  )(Str.replaceAll("*", "__ps_seg__")(Str.replaceAll("?", "x")(pattern)));

const matchesWorkflowPattern = (
  pattern: string,
  targetPath: string
): boolean => {
  const cleanPattern = Str.endsWith("/")(pattern) ? `${pattern}**` : pattern;
  if (matchesSourceGlob({ glob: cleanPattern, file: targetPath })) return true;
  const sample = toProbeSample(targetPath);
  if (
    sample !== targetPath &&
    matchesSourceGlob({ glob: cleanPattern, file: sample })
  )
    return true;
  return false;
};

const evaluateFilterList = (
  patterns: ReadonlyArray<string>,
  targetPath: string
): boolean => {
  let matched = false;
  for (const raw of patterns) {
    if (Str.startsWith("!")(raw)) {
      const inner = Str.slice(1)(raw);
      if (inner !== "" && matchesWorkflowPattern(inner, targetPath)) {
        matched = false;
      }
    } else if (matchesWorkflowPattern(raw, targetPath)) {
      matched = true;
    }
  }
  return matched;
};

const stringArray = (val: unknown): ReadonlyArray<string> | undefined => {
  if (!Arr.isArray(val)) return undefined;
  const out: Array<string> = [];
  for (const item of val) {
    if (typeof item !== "string") return undefined;
    out.push(item);
  }
  return out;
};

const extractTriggerMap = (
  onNode: unknown
): R.Result<ReadonlyMap<string, SeamRec | null>, string> => {
  const map = new Map<string, SeamRec | null>();
  if (onNode === undefined) {
    return R.fail("Workflow is missing 'on' trigger declaration");
  }
  if (typeof onNode === "string") {
    if (Str.trim(onNode) === "") {
      return R.fail("Workflow 'on' trigger name must be non-empty");
    }
    map.set(onNode, null);
    return R.succeed(map);
  }
  if (Arr.isArray(onNode)) {
    if (onNode.length === 0) {
      return R.fail("Workflow 'on' trigger array must not be empty");
    }
    for (const item of onNode) {
      if (typeof item !== "string" || Str.trim(item) === "") {
        return R.fail(
          "Workflow 'on' trigger array must contain only non-empty strings"
        );
      }
      map.set(item, null);
    }
    return R.succeed(map);
  }
  if (isRec(onNode)) {
    for (const key of Rec.keys(onNode)) {
      const v = onNode[key];
      if (v === null || v === undefined) {
        map.set(key, null);
      } else if (isRec(v)) {
        map.set(key, v);
      } else if (
        key === "schedule" &&
        Arr.isArray(v) &&
        v.length > 0 &&
        Arr.every(v, (item) => isRec(item))
      ) {
        map.set(key, null);
      } else {
        return R.fail(
          `Workflow trigger 'on.${key}' must be a mapping object or null`
        );
      }
    }
    return R.succeed(map);
  }
  return R.fail(
    "Workflow 'on' must be a trigger name, array of trigger names, or trigger mapping"
  );
};

interface ExtractedFfiSignature {
  readonly name: string;
  readonly params: ReadonlyArray<string>;
  readonly returns: string;
}

const mapRustFfiType = (raw: string): string => {
  const t = Str.replace(/\s+/gu, "")(raw);
  if (t === "" || t === "()") return "void";
  if (t === "bool") return "bool";
  if (
    t === "u8" ||
    t === "i8" ||
    t === "u16" ||
    t === "i16" ||
    t === "u32" ||
    t === "i32" ||
    t === "u64" ||
    t === "i64" ||
    t === "usize" ||
    t === "isize" ||
    t === "f32" ||
    t === "f64"
  )
    return t;
  if (t === "*constc_char" || t === "*mutc_char" || t === "&str") return "utf8";
  if (t === "&[u8]" || t === "Vec<u8>") return "bytes";
  if (Str.startsWith("*const")(t) || Str.startsWith("*mut")(t)) return "ptr";
  return t;
};

const isRustSym = (
  tokens: ReadonlyArray<RustToken>,
  idx: number,
  text: string
): boolean => {
  const tok = tokens[idx];
  return tok?.kind === "symbol" && tok.text === text;
};

const isRustIdent = (
  tokens: ReadonlyArray<RustToken>,
  idx: number,
  text?: string
): boolean => {
  const tok = tokens[idx];
  return tok?.kind === "ident" && (text === undefined || tok.text === text);
};

const findBalancedEndInRange = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number,
  end: number
): number | undefined => {
  const found = rustScopeOps.findBalancedRustDelimiterEnd(tokens, openIdx);
  return Num.between(found, { minimum: 0, maximum: end }) ? found : undefined;
};

const validateRustDelimiterBalance = (
  tokens: ReadonlyArray<RustToken>
): R.Result<void, string> => {
  const stack: Array<string> = [];
  for (const tok of tokens) {
    if (tok.kind !== "symbol") continue;
    if (tok.text === "(") stack.push(")");
    else if (tok.text === "[") stack.push("]");
    else if (tok.text === "{") stack.push("}");
    else if (tok.text === ")" || tok.text === "]" || tok.text === "}") {
      const expected = stack.pop();
      if (expected !== tok.text) {
        return R.fail(`Unmatched Rust delimiter '${tok.text}'`);
      }
    }
  }
  if (stack.length > 0) {
    return R.fail(
      `Unterminated Rust delimiter, expected '${stack[stack.length - 1] ?? ""}'`
    );
  }
  return R.void;
};

const parseRustFfiParams = (
  paramTokens: ReadonlyArray<RustToken>,
  fnName: string
): R.Result<ReadonlyArray<string>, string> => {
  if (paramTokens.length === 0) return R.succeed([]);
  const groups: Array<Array<RustToken>> = [];
  let cur: Array<RustToken> = [];
  let depth = 0;
  let angle = 0;
  for (const tok of paramTokens) {
    if (tok.kind === "symbol") {
      if (tok.text === "(" || tok.text === "[" || tok.text === "{") depth += 1;
      else if (
        (tok.text === ")" || tok.text === "]" || tok.text === "}") &&
        depth > 0
      )
        depth -= 1;
      else if (tok.text === "<" && depth === 0) angle += 1;
      else if (tok.text === ">" && depth === 0 && angle > 0) angle -= 1;
      else if (tok.text === "," && depth === 0 && angle === 0) {
        groups.push(cur);
        cur = [];
        continue;
      }
    }
    cur.push(tok);
  }
  if (cur.length > 0) groups.push(cur);

  const params: Array<string> = [];
  for (const group of groups) {
    if (group.length === 0) {
      return R.fail(`Empty Rust FFI parameter in '${fnName}'`);
    }
    let idx = 0;
    while (idx < group.length && isRustSym(group, idx, "#")) {
      if (!isRustSym(group, idx + 1, "[")) {
        return R.fail(
          `Malformed attribute on Rust FFI parameter in '${fnName}'`
        );
      }
      const attrEnd = findBalancedEndInRange(group, idx + 1, group.length);
      if (attrEnd === undefined) {
        return R.fail(
          `Unterminated attribute on Rust FFI parameter in '${fnName}'`
        );
      }
      idx = attrEnd;
    }
    if (isRustIdent(group, idx, "mut")) idx += 1;
    if (!isRustIdent(group, idx)) {
      return R.fail(
        `Unparseable Rust FFI parameter in '${fnName}': ${Arr.join(
          Arr.map(group, (t) => t.text),
          " "
        )}`
      );
    }
    idx += 1;
    if (!isRustSym(group, idx, ":")) {
      return R.fail(
        `Missing type annotation in Rust FFI parameter for '${fnName}'`
      );
    }
    const typeToks = group.slice(idx + 1);
    if (typeToks.length === 0) {
      return R.fail(`Empty parameter type in Rust FFI function '${fnName}'`);
    }
    params.push(
      mapRustFfiType(
        Arr.join(
          Arr.map(typeToks, (t) => t.text),
          ""
        )
      )
    );
  }
  return R.succeed(params);
};

const advanceToItemTerminator = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  allowBrace: boolean
): R.Result<number, string> => {
  let i = start;
  while (i < end) {
    const tok = tokens[i];
    if (tok === undefined) break;
    if (tok.kind === "symbol") {
      if (tok.text === ";") return R.succeed(i + 1);
      if (tok.text === "{") {
        const blockEnd = findBalancedEndInRange(tokens, i, end);
        if (blockEnd === undefined) {
          return R.fail("Unterminated Rust block in FFI binding");
        }
        if (allowBrace) return R.succeed(blockEnd);
        i = blockEnd;
        continue;
      }
      if (tok.text === "(" || tok.text === "[") {
        const grpEnd = findBalancedEndInRange(tokens, i, end);
        if (grpEnd === undefined) {
          return R.fail("Unterminated Rust delimiter group in FFI binding");
        }
        i = grpEnd;
        continue;
      }
    }
    i += 1;
  }
  return R.fail("Unterminated Rust item in FFI binding");
};

const extractRustFfiFunctions = (
  source: string
): R.Result<ReadonlyMap<string, ExtractedFfiSignature>, string> => {
  const tokRes = rustLexOps.tokenizeRust(
    source,
    (c, src, idx) => c === 0x2f && src.charCodeAt(idx + 1) === 0x2a
  );
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure.message);
  const tokens = tokRes.success;
  const balRes = validateRustDelimiterBalance(tokens);
  if (R.isFailure(balRes)) return R.fail(balRes.failure);
  const scopeRes = analyzeRustScopes(tokens);
  if (R.isFailure(scopeRes)) return R.fail(scopeRes.failure.message);
  const scopes = scopeRes.success;

  const map = new Map<string, ExtractedFfiSignature>();

  const parseExternCFn = (
    fnStart: number,
    end: number,
    requireSemicolon: boolean
  ): R.Result<number, string> => {
    let idx = fnStart;
    if (scopes[idx]?.hasCfg === true) {
      return R.fail("Rust FFI function uses conditional compilation #[cfg]");
    }
    const nameTok = tokens[idx];
    if (nameTok === undefined || nameTok.kind !== "ident") {
      return R.fail("Expected function name after 'fn' in Rust FFI binding");
    }
    const fnName = nameTok.text;
    idx += 1;
    if (isRustSym(tokens, idx, "<")) {
      return R.fail(`Generic Rust FFI function '${fnName}' is unsupported`);
    }
    if (!isRustSym(tokens, idx, "(")) {
      return R.fail(
        `Expected parameter list '(' for Rust FFI function '${fnName}'`
      );
    }
    const paramsEnd = findBalancedEndInRange(tokens, idx, end);
    if (paramsEnd === undefined) {
      return R.fail(
        `Unterminated parameter list for Rust FFI function '${fnName}'`
      );
    }
    const paramsRes = parseRustFfiParams(
      tokens.slice(idx + 1, paramsEnd - 1),
      fnName
    );
    if (R.isFailure(paramsRes)) return R.fail(paramsRes.failure);
    idx = paramsEnd;

    const retToks: Array<RustToken> = [];
    if (isRustSym(tokens, idx, "-") && isRustSym(tokens, idx + 1, ">")) {
      idx += 2;
      while (idx < end) {
        if (isRustSym(tokens, idx, "{") || isRustSym(tokens, idx, ";")) break;
        if (isRustIdent(tokens, idx, "where")) {
          return R.fail(
            `Generic where clause unsupported on Rust FFI function '${fnName}'`
          );
        }
        const curTok = tokens[idx];
        if (curTok === undefined) break;
        if (
          curTok.kind === "symbol" &&
          (curTok.text === "(" || curTok.text === "[")
        ) {
          const grpEnd = findBalancedEndInRange(tokens, idx, end);
          if (grpEnd === undefined) {
            return R.fail(
              `Unterminated return type in Rust FFI function '${fnName}'`
            );
          }
          for (let k = idx; k < grpEnd; k += 1) {
            const gTok = tokens[k];
            if (gTok !== undefined) retToks.push(gTok);
          }
          idx = grpEnd;
          continue;
        }
        retToks.push(curTok);
        idx += 1;
      }
      if (retToks.length === 0) {
        return R.fail(
          `Missing return type after '->' in Rust FFI function '${fnName}'`
        );
      }
    }

    let nextIdx: number;
    if (requireSemicolon) {
      if (!isRustSym(tokens, idx, ";")) {
        return R.fail(
          `Expected ';' after extern Rust FFI declaration '${fnName}'`
        );
      }
      nextIdx = idx + 1;
    } else {
      if (!isRustSym(tokens, idx, "{")) {
        return R.fail(`Expected '{' body for Rust FFI function '${fnName}'`);
      }
      const bodyEnd = findBalancedEndInRange(tokens, idx, end);
      if (bodyEnd === undefined) {
        return R.fail(`Unterminated body for Rust FFI function '${fnName}'`);
      }
      nextIdx = bodyEnd;
    }

    if (map.has(fnName)) {
      return R.fail(`Duplicate Rust FFI symbol '${fnName}'`);
    }
    const rawRet = Arr.join(
      Arr.map(retToks, (t) => t.text),
      ""
    );
    map.set(fnName, {
      name: fnName,
      params: paramsRes.success,
      returns: mapRustFfiType(rawRet),
    });
    return R.succeed(nextIdx);
  };

  const parseRegularFn = (
    fnStart: number,
    end: number
  ): R.Result<number, string> => {
    let idx = fnStart;
    if (!isRustIdent(tokens, idx)) {
      return R.fail("Expected function name after 'fn' in Rust FFI binding");
    }
    idx += 1;
    while (idx < end && !isRustSym(tokens, idx, "(")) {
      if (isRustSym(tokens, idx, "{") || isRustSym(tokens, idx, ";")) {
        return R.fail("Malformed Rust function header in FFI binding");
      }
      idx += 1;
    }
    if (!isRustSym(tokens, idx, "(")) {
      return R.fail("Missing parameter list in Rust function");
    }
    const paramsEnd = findBalancedEndInRange(tokens, idx, end);
    if (paramsEnd === undefined) {
      return R.fail("Unterminated parameter list in Rust function");
    }
    idx = paramsEnd;
    while (idx < end && !isRustSym(tokens, idx, "{")) {
      if (isRustSym(tokens, idx, ";")) {
        return R.fail(
          "Unexpected ';' instead of function body in Rust FFI binding"
        );
      }
      if (isRustSym(tokens, idx, "(") || isRustSym(tokens, idx, "[")) {
        const grpEnd = findBalancedEndInRange(tokens, idx, end);
        if (grpEnd === undefined) {
          return R.fail("Unterminated delimiter in Rust function signature");
        }
        idx = grpEnd;
        continue;
      }
      idx += 1;
    }
    if (!isRustSym(tokens, idx, "{")) {
      return R.fail("Missing '{' body in Rust function");
    }
    const bodyEnd = findBalancedEndInRange(tokens, idx, end);
    if (bodyEnd === undefined) {
      return R.fail("Unterminated Rust function body");
    }
    return R.succeed(bodyEnd);
  };

  const parseItems = (
    start: number,
    end: number,
    inExternCBlock: boolean
  ): R.Result<void, string> => {
    let i = start;
    while (i < end) {
      if (isRustSym(tokens, i, ";")) {
        i += 1;
        continue;
      }
      while (i < end && isRustSym(tokens, i, "#")) {
        let j = i + 1;
        if (isRustSym(tokens, j, "!")) j += 1;
        if (!isRustSym(tokens, j, "[")) {
          return R.fail("Malformed Rust attribute in FFI binding");
        }
        const attrEnd = findBalancedEndInRange(tokens, j, end);
        if (attrEnd === undefined) {
          return R.fail("Unterminated Rust attribute in FFI binding");
        }
        i = attrEnd;
      }
      if (i >= end) break;

      if (isRustIdent(tokens, i, "pub")) {
        i += 1;
        if (isRustSym(tokens, i, "(")) {
          const visEnd = findBalancedEndInRange(tokens, i, end);
          if (visEnd === undefined) {
            return R.fail("Unterminated Rust visibility modifier");
          }
          i = visEnd;
        }
      }

      while (i < end) {
        if (
          isRustIdent(tokens, i, "default") ||
          isRustIdent(tokens, i, "async") ||
          isRustIdent(tokens, i, "unsafe")
        ) {
          i += 1;
          continue;
        }
        if (
          isRustIdent(tokens, i, "const") &&
          (isRustIdent(tokens, i + 1, "fn") ||
            isRustIdent(tokens, i + 1, "unsafe") ||
            isRustIdent(tokens, i + 1, "extern"))
        ) {
          i += 1;
          continue;
        }
        break;
      }
      if (i >= end) {
        return R.fail("Dangling Rust item modifiers at end of FFI binding");
      }

      if (inExternCBlock) {
        if (isRustIdent(tokens, i, "fn")) {
          const next = parseExternCFn(i + 1, end, true);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        if (
          isRustIdent(tokens, i, "static") ||
          isRustIdent(tokens, i, "type")
        ) {
          const next = advanceToItemTerminator(tokens, i + 1, end, false);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        return R.fail(
          `Unexpected token '${tokens[i]?.text ?? ""}' inside Rust extern block`
        );
      }

      if (isRustIdent(tokens, i, "extern")) {
        i += 1;
        if (isRustIdent(tokens, i, "crate")) {
          const next = advanceToItemTerminator(tokens, i + 1, end, false);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        let abi = "C";
        const abiTok = tokens[i];
        if (abiTok?.kind === "string") {
          abi = abiTok.text;
          i += 1;
        }
        if (isRustSym(tokens, i, "{")) {
          const blockEnd = findBalancedEndInRange(tokens, i, end);
          if (blockEnd === undefined) {
            return R.fail("Unterminated Rust extern block");
          }
          if (abi === "C") {
            const inner = parseItems(i + 1, blockEnd - 1, true);
            if (R.isFailure(inner)) return inner;
          }
          i = blockEnd;
          continue;
        }
        if (isRustIdent(tokens, i, "fn")) {
          const next =
            abi === "C"
              ? parseExternCFn(i + 1, end, false)
              : parseRegularFn(i + 1, end);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        return R.fail("Invalid Rust extern item in FFI binding");
      }

      if (isRustIdent(tokens, i, "fn")) {
        const next = parseRegularFn(i + 1, end);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (isRustIdent(tokens, i, "mod")) {
        if (!isRustIdent(tokens, i + 1)) {
          return R.fail("Expected module name after 'mod' in Rust FFI binding");
        }
        if (isRustSym(tokens, i + 2, ";")) {
          i += 3;
          continue;
        }
        if (isRustSym(tokens, i + 2, "{")) {
          const modEnd = findBalancedEndInRange(tokens, i + 2, end);
          if (modEnd === undefined) {
            return R.fail("Unterminated Rust module block");
          }
          const inner = parseItems(i + 3, modEnd - 1, false);
          if (R.isFailure(inner)) return inner;
          i = modEnd;
          continue;
        }
        return R.fail("Expected ';' or '{' after Rust module declaration");
      }

      if (
        isRustIdent(tokens, i, "use") ||
        isRustIdent(tokens, i, "type") ||
        isRustIdent(tokens, i, "const") ||
        isRustIdent(tokens, i, "static")
      ) {
        const next = advanceToItemTerminator(tokens, i + 1, end, false);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (
        isRustIdent(tokens, i, "struct") ||
        isRustIdent(tokens, i, "enum") ||
        isRustIdent(tokens, i, "union") ||
        isRustIdent(tokens, i, "trait") ||
        isRustIdent(tokens, i, "impl")
      ) {
        const next = advanceToItemTerminator(tokens, i + 1, end, true);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (
        isRustIdent(tokens, i) &&
        isRustSym(tokens, i + 1, "!") &&
        (isRustSym(tokens, i + 2, "(") ||
          isRustSym(tokens, i + 2, "[") ||
          isRustSym(tokens, i + 2, "{") ||
          (isRustIdent(tokens, i, "macro_rules") &&
            isRustIdent(tokens, i + 2) &&
            (isRustSym(tokens, i + 3, "(") ||
              isRustSym(tokens, i + 3, "[") ||
              isRustSym(tokens, i + 3, "{"))))
      ) {
        const delimIdx =
          isRustIdent(tokens, i, "macro_rules") && isRustIdent(tokens, i + 2)
            ? i + 3
            : i + 2;
        const macEnd = findBalancedEndInRange(tokens, delimIdx, end);
        if (macEnd === undefined) {
          return R.fail("Unterminated Rust macro item in FFI binding");
        }
        if (tokens[delimIdx]?.text !== "{") {
          if (!isRustSym(tokens, macEnd, ";")) {
            return R.fail("Expected ';' after Rust macro invocation");
          }
          i = macEnd + 1;
        } else {
          i = macEnd;
        }
        continue;
      }

      return R.fail(
        `Unexpected top-level Rust token '${tokens[i]?.text ?? ""}' in FFI binding`
      );
    }
    return R.void;
  };

  const parsedItems = parseItems(0, tokens.length, false);
  if (R.isFailure(parsedItems)) return R.fail(parsedItems.failure);
  return R.succeed(map);
};

const mapTsFfiTypeNode = (node: unknown): string => {
  if (!isRec(node)) return "unknown";
  const t = node["type"];
  if (t === "TSVoidKeyword") return "void";
  if (t === "TSBooleanKeyword") return "bool";
  if (t === "TSBigIntKeyword") return "bigint";
  if (t === "TSNumberKeyword") return "number";
  if (t === "TSStringKeyword") return "utf8";
  if (
    t === "TSTypeReference" &&
    isRec(node["typeName"]) &&
    node["typeName"]["type"] === "Identifier" &&
    typeof node["typeName"]["name"] === "string"
  ) {
    const name = node["typeName"]["name"];
    if (name === "Uint8Array" || name === "Buffer") return "bytes";
    if (name === "Pointer" || name === "FfiPtr") return "ptr";
    return name;
  }
  return "unknown";
};

const staticStr = (node: unknown): string | undefined =>
  isRec(node) &&
  node["type"] === "StringLiteral" &&
  typeof node["value"] === "string"
    ? node["value"]
    : undefined;

const extractTsFfiFunctions = (
  source: string
): R.Result<ReadonlyMap<string, ExtractedFfiSignature>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const map = new Map<string, ExtractedFfiSignature>();

  const visitDescriptorObj = (obj: SeamRec): void => {
    if (!Arr.isArray(obj["properties"])) return;
    for (const prop of obj["properties"]) {
      if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
      const k = prop["key"];
      const fnName =
        isRec(k) && k["type"] === "Identifier" && typeof k["name"] === "string"
          ? k["name"]
          : staticStr(k);
      const val = prop["value"];
      if (
        fnName === undefined ||
        !isRec(val) ||
        val["type"] !== "ObjectExpression" ||
        !Arr.isArray(val["properties"])
      )
        continue;
      let args: Array<string> | undefined;
      let ret: string | undefined;
      for (const entry of val["properties"]) {
        if (!isRec(entry) || entry["type"] !== "ObjectProperty") continue;
        const ek = entry["key"];
        const eName =
          isRec(ek) && ek["type"] === "Identifier" ? ek["name"] : staticStr(ek);
        if (
          eName === "args" &&
          isRec(entry["value"]) &&
          entry["value"]["type"] === "ArrayExpression" &&
          Arr.isArray(entry["value"]["elements"])
        ) {
          const collected: Array<string> = [];
          let allStrings = true;
          for (const el of entry["value"]["elements"]) {
            const s = staticStr(el);
            if (s === undefined) allStrings = false;
            else collected.push(s);
          }
          if (allStrings) args = collected;
        } else if (eName === "returns") {
          ret = staticStr(entry["value"]);
        }
      }
      if (args !== undefined && ret !== undefined) {
        map.set(fnName, { name: fnName, params: args, returns: ret });
      }
    }
  };

  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "FunctionDeclaration" &&
      isRec(decl["id"]) &&
      typeof decl["id"]["name"] === "string"
    ) {
      const fnName = decl["id"]["name"];
      const params: Array<string> = [];
      for (const p of Arr.isArray(decl["params"]) ? decl["params"] : []) {
        const ann =
          isRec(p) && isRec(p["typeAnnotation"])
            ? p["typeAnnotation"]["typeAnnotation"]
            : undefined;
        params.push(mapTsFfiTypeNode(ann));
      }
      const retAnn = isRec(decl["returnType"])
        ? decl["returnType"]["typeAnnotation"]
        : undefined;
      map.set(fnName, {
        name: fnName,
        params,
        returns: mapTsFfiTypeNode(retAnn),
      });
    } else if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (!isRec(d) || !isRec(d["init"])) continue;
        const init =
          d["init"]["type"] === "TSAsExpression"
            ? d["init"]["expression"]
            : d["init"];
        if (isRec(init) && init["type"] === "ObjectExpression") {
          visitDescriptorObj(init);
        }
      }
    }
  }
  return R.succeed(map);
};

const compatibleTsFfiType = (expected: FfiType, actual: string): boolean => {
  if (expected === actual) return true;
  if (
    actual === "number" &&
    (expected === "u8" ||
      expected === "i8" ||
      expected === "u16" ||
      expected === "i16" ||
      expected === "u32" ||
      expected === "i32" ||
      expected === "f32" ||
      expected === "f64" ||
      expected === "ptr")
  )
    return true;
  if (
    actual === "bigint" &&
    (expected === "u64" ||
      expected === "i64" ||
      expected === "usize" ||
      expected === "isize")
  )
    return true;
  return false;
};

export const evaluateWorkflowFfiSeam = (input: {
  readonly decl: WorkflowFfiSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly observedAssets: ReadonlyMap<string, ObservedAssetFile>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap, observedAssets } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "workflow-ffi",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  if (decl.workflow_filters !== undefined) {
    const wf = decl.workflow_filters;
    const reqTriggers = wf.required_triggers ?? ["pull_request", "push"];
    for (const wfPath of wf.workflows) {
      const raw = sourceMap.get(wfPath);
      if (raw === undefined || raw === null) {
        push("missing-source", `Missing workflow file: ${wfPath}`, wfPath);
        continue;
      }
      const parsed = parseWorkflowYaml(raw);
      if (R.isFailure(parsed) || !isRec(parsed.success)) {
        push(
          "invalid-workflow-yaml",
          `Invalid workflow YAML ${wfPath}: ${R.isFailure(parsed) ? parsed.failure.message : "expected mapping"}`,
          wfPath
        );
        continue;
      }
      const triggersRes = extractTriggerMap(parsed.success["on"]);
      if (R.isFailure(triggersRes)) {
        push(
          "invalid-workflow-yaml",
          `Invalid workflow triggers in ${wfPath}: ${triggersRes.failure}`,
          wfPath
        );
        continue;
      }
      const triggers = triggersRes.success;
      for (const trigger of reqTriggers) {
        if (!triggers.has(trigger)) {
          push(
            "workflow-trigger-missing",
            `Workflow ${wfPath} is missing required trigger '${trigger}'`,
            wfPath
          );
          continue;
        }
        const cfg = triggers.get(trigger);
        if (cfg === null || cfg === undefined) continue;
        const paths = Rec.has(cfg, "paths")
          ? stringArray(cfg["paths"])
          : undefined;
        const pathsIgnore = Rec.has(cfg, "paths-ignore")
          ? stringArray(cfg["paths-ignore"])
          : undefined;
        if (Rec.has(cfg, "paths") && paths === undefined) {
          push(
            "invalid-workflow-yaml",
            `Workflow ${wfPath} on.${trigger}.paths must be an array of strings`,
            wfPath
          );
          continue;
        }
        if (Rec.has(cfg, "paths-ignore") && pathsIgnore === undefined) {
          push(
            "invalid-workflow-yaml",
            `Workflow ${wfPath} on.${trigger}.paths-ignore must be an array of strings`,
            wfPath
          );
          continue;
        }
        for (const mutPath of wf.seam_mutating_paths) {
          if (paths !== undefined && !evaluateFilterList(paths, mutPath)) {
            push(
              "workflow-path-filter-gap",
              `Workflow ${wfPath} on.${trigger}.paths does not cover seam-mutating path '${mutPath}'`,
              wfPath
            );
          }
          if (
            pathsIgnore !== undefined &&
            evaluateFilterList(pathsIgnore, mutPath)
          ) {
            push(
              "workflow-path-ignored",
              `Workflow ${wfPath} on.${trigger}.paths-ignore excludes seam-mutating path '${mutPath}'`,
              wfPath
            );
          }
        }
        for (const forbidden of wf.forbid_ignored_paths ?? []) {
          if (
            pathsIgnore !== undefined &&
            evaluateFilterList(pathsIgnore, forbidden)
          ) {
            push(
              "workflow-path-ignored",
              `Workflow ${wfPath} on.${trigger}.paths-ignore excludes forbidden path '${forbidden}'`,
              wfPath
            );
          }
        }
      }
    }
  }

  if (decl.ffi !== undefined) {
    const ffiRaw = sourceMap.get(decl.ffi.manifest);
    if (ffiRaw === undefined || ffiRaw === null) {
      push(
        "missing-source",
        `Missing FFI manifest: ${decl.ffi.manifest}`,
        decl.ffi.manifest
      );
    } else {
      const parsedJson = parseStrictJson(ffiRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(FfiManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-ffi-manifest",
          `Invalid FFI manifest ${decl.ffi.manifest}: ${decoded.failure.message}`,
          decl.ffi.manifest
        );
      } else {
        const manifest = decoded.success;
        const seenFnNames = new Set<string>();
        let hasDup = false;
        for (const fn of manifest.functions) {
          if (seenFnNames.has(fn.name)) {
            hasDup = true;
            push(
              "invalid-ffi-manifest",
              `Duplicate FFI function '${fn.name}' in ${decl.ffi.manifest}`,
              decl.ffi.manifest
            );
          }
          seenFnNames.add(fn.name);
        }
        if (!hasDup) {
          for (const binding of decl.ffi.bindings) {
            const bSrc = sourceMap.get(binding.path);
            if (bSrc === undefined || bSrc === null) {
              push(
                "missing-source",
                `Missing FFI binding file: ${binding.path}`,
                binding.path
              );
              continue;
            }
            const extracted =
              binding.lang === "rust"
                ? extractRustFfiFunctions(bSrc)
                : extractTsFfiFunctions(bSrc);
            if (R.isFailure(extracted)) {
              push(
                "invalid-ffi-manifest",
                `Unable to parse ${binding.lang} FFI binding ${binding.path}: ${extracted.failure}`,
                binding.path
              );
              continue;
            }
            for (const fnSpec of manifest.functions) {
              const actual = extracted.success.get(fnSpec.name);
              if (actual === undefined) {
                push(
                  "ffi-missing-symbol",
                  `${binding.lang} binding ${binding.path} is missing FFI symbol '${fnSpec.name}'`,
                  binding.path
                );
                continue;
              }
              if (actual.params.length !== fnSpec.params.length) {
                push(
                  "ffi-arity-mismatch",
                  `FFI symbol '${fnSpec.name}' in ${binding.path} has ${String(actual.params.length)} param(s), expected ${String(fnSpec.params.length)}`,
                  binding.path
                );
                continue;
              }
              for (let i = 0; i < fnSpec.params.length; i += 1) {
                const expectedParam = fnSpec.params[i];
                const actualType = actual.params[i];
                if (expectedParam === undefined || actualType === undefined)
                  continue;
                const expectedType = expectedParam.type;
                const ok =
                  binding.lang === "rust"
                    ? actualType === expectedType
                    : compatibleTsFfiType(expectedType, actualType);
                if (!ok) {
                  push(
                    "ffi-type-mismatch",
                    `FFI symbol '${fnSpec.name}' param ${String(i)} in ${binding.path} has type '${actualType}', expected '${expectedType}'`,
                    binding.path
                  );
                }
              }
              const retOk =
                binding.lang === "rust"
                  ? actual.returns === fnSpec.returns
                  : compatibleTsFfiType(fnSpec.returns, actual.returns);
              if (!retOk) {
                push(
                  "ffi-type-mismatch",
                  `FFI symbol '${fnSpec.name}' return type in ${binding.path} is '${actual.returns}', expected '${fnSpec.returns}'`,
                  binding.path
                );
              }
            }
          }
        }
      }
    }
  }

  if (decl.assets !== undefined) {
    const assetRaw = sourceMap.get(decl.assets.manifest);
    if (assetRaw === undefined || assetRaw === null) {
      push(
        "missing-source",
        `Missing asset manifest: ${decl.assets.manifest}`,
        decl.assets.manifest
      );
    } else {
      const parsedJson = parseStrictJson(assetRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(AssetManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-asset-manifest",
          `Invalid asset manifest ${decl.assets.manifest}: ${decoded.failure.message}`,
          decl.assets.manifest
        );
      } else {
        const seenIds = new Set<string>();
        const seenPaths = new Set<string>();
        for (const asset of decoded.success.assets) {
          if (seenIds.has(asset.id) || seenPaths.has(asset.path)) {
            push(
              "invalid-asset-manifest",
              `Duplicate asset id '${asset.id}' or path '${asset.path}' in ${decl.assets.manifest}`,
              decl.assets.manifest
            );
            continue;
          }
          seenIds.add(asset.id);
          seenPaths.add(asset.path);
          if (decl.assets.verify_files === false) continue;
          const obs = observedAssets.get(asset.path);
          if (obs !== undefined) {
            if (obs.sha256 !== asset.sha256) {
              push(
                "asset-digest-mismatch",
                `Asset '${asset.id}' (${asset.path}) SHA-256 ${obs.sha256} disagrees with manifest ${asset.sha256}`,
                asset.path
              );
            }
            if (
              obs.byteLength !== asset.byteLength ||
              (asset.maxBytes !== undefined && obs.byteLength > asset.maxBytes)
            ) {
              push(
                "asset-size-mismatch",
                `Asset '${asset.id}' (${asset.path}) byteLength ${String(obs.byteLength)} disagrees with manifest ${String(asset.byteLength)}`,
                asset.path
              );
            }
            continue;
          }
          const textAsset = sourceMap.get(asset.path);
          if (textAsset === undefined || textAsset === null) {
            push(
              "asset-missing",
              `Declared asset '${asset.id}' missing at ${asset.path}`,
              asset.path
            );
            continue;
          }
          const actualSha = sha256Digest(textAsset);
          const actualBytes = new TextEncoder().encode(textAsset).byteLength;
          if (actualSha !== asset.sha256) {
            push(
              "asset-digest-mismatch",
              `Asset '${asset.id}' (${asset.path}) SHA-256 ${actualSha} disagrees with manifest ${asset.sha256}`,
              asset.path
            );
          }
          if (
            actualBytes !== asset.byteLength ||
            (asset.maxBytes !== undefined && actualBytes > asset.maxBytes)
          ) {
            push(
              "asset-size-mismatch",
              `Asset '${asset.id}' (${asset.path}) byteLength ${String(actualBytes)} disagrees with manifest ${String(asset.byteLength)}`,
              asset.path
            );
          }
        }
      }
    }
  }

  return findings;
};
