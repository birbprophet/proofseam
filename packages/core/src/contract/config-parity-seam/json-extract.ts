import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { isNonBlankWellFormed } from "../seam-value.ts";
import {
  type ExtractionError,
  isAsciiDigit,
  isWs,
  lexOps,
  validateDecodedString,
} from "./lex-common.ts";
import {
  type ExtractedBinding,
  FORBIDDEN_KEYS,
  MAX_CONFIG_PARITY_JSONPATH_LENGTH,
  MAX_CONFIG_PARITY_SYMBOL_LENGTH,
  MAX_CONFIG_PARITY_TABLE_ENTRIES,
  type ParityScalarValue,
  type ParityTableEntry,
  schOps,
  sortStrings,
} from "./schema.ts";
import { wireFailure } from "./ts-values.ts";
import { canonOps, parseExactDecimalValue } from "./value-canon.ts";

const { extFail } = lexOps;
const { sCode, sIdx, sSlice, sStarts } = schOps;
const { canonicalParityValue, parseExactIntValue } = canonOps;

type ExactJsonNode =
  | { readonly kind: "null" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "int"; readonly value: string }
  | { readonly kind: "decimal"; readonly value: string }
  | { readonly kind: "array"; readonly items: ReadonlyArray<ExactJsonNode> }
  | {
      readonly kind: "object";
      readonly entries: ReadonlyArray<readonly [string, ExactJsonNode]>;
    };

const parseExactJsonDocument = (
  raw: string,
  hooks: {
    readonly isDepthExceeded: (depth: number) => boolean;
    readonly checkDupJsonKey: (
      seen: ReadonlySet<string>,
      key: string
    ) => Result.Result<void, ExtractionError>;
  }
): Result.Result<ExactJsonNode, ExtractionError> => {
  if (!raw.isWellFormed() || Str.includes("\0")(raw))
    return extFail(
      "unparseable-expression",
      "JSON source contains NUL or lone surrogate"
    );
  const len = raw.length;
  let pos = 0;
  const forbiddenKeysFound = new Set<string>();

  const skipWs = () => {
    while (pos < len && isWs(sCode(raw, pos))) pos += 1;
  };

  const parseString = (): Result.Result<string, ExtractionError> => {
    if (raw[pos] !== '"')
      return extFail("unparseable-expression", "Expected JSON string quote");
    pos += 1;
    let out = "";
    while (pos < len) {
      const code = sCode(raw, pos);
      if (code === 0x22) {
        pos += 1;
        if (!out.isWellFormed() || Str.includes("\0")(out))
          return extFail(
            "unparseable-expression",
            "JSON string contains NUL or ill-formed UTF-16"
          );
        return Result.succeed(out);
      }
      if (code < 0x20)
        return extFail(
          "unparseable-expression",
          "Unescaped control character in JSON"
        );
      if (code === 0x5c) {
        pos += 1;
        const esc = raw[pos];
        pos += 1;
        if (esc === '"' || esc === "\\" || esc === "/") out += esc;
        else if (esc === "b") out += "\b";
        else if (esc === "f") out += "\f";
        else if (esc === "n") out += "\n";
        else if (esc === "r") out += "\r";
        else if (esc === "t") out += "\t";
        else if (esc === "u") {
          const hex = sSlice(raw, pos, pos + 4);
          if (!/^[0-9a-fA-F]{4}$/u.test(hex))
            return extFail(
              "unparseable-expression",
              "Invalid \\u escape in JSON"
            );
          pos += 4;
          out += String.fromCharCode(Number.parseInt(hex, 16));
        } else {
          return extFail(
            "unparseable-expression",
            "Invalid escape in JSON string"
          );
        }
        continue;
      }
      out += raw[pos] ?? "";
      pos += 1;
    }
    return extFail("unparseable-expression", "Unterminated JSON string");
  };

  const parseNumber = (): Result.Result<ExactJsonNode, ExtractionError> => {
    const start = pos;
    if (raw[pos] === "-") pos += 1;
    if (pos >= len)
      return extFail("unparseable-expression", "Invalid JSON number");
    if (raw[pos] === "0") {
      pos += 1;
      if (pos < len && isAsciiDigit(sCode(raw, pos)))
        return extFail("unparseable-expression", "Leading zero in JSON number");
    } else if (isAsciiDigit(sCode(raw, pos))) {
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    } else {
      return extFail("unparseable-expression", "Invalid JSON number");
    }
    let isDecimal = false;
    if (raw[pos] === ".") {
      isDecimal = true;
      pos += 1;
      if (pos >= len || !isAsciiDigit(sCode(raw, pos)))
        return extFail(
          "unparseable-expression",
          "Invalid JSON decimal fraction"
        );
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    }
    if (raw[pos] === "e" || raw[pos] === "E") {
      isDecimal = true;
      pos += 1;
      if (raw[pos] === "+" || raw[pos] === "-") pos += 1;
      if (pos >= len || !isAsciiDigit(sCode(raw, pos)))
        return extFail(
          "unparseable-expression",
          "Invalid JSON number exponent"
        );
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    }
    const lexeme = sSlice(raw, start, pos);
    if (isDecimal) {
      const dec = parseExactDecimalValue(lexeme);
      if (Result.isFailure(dec))
        return extFail("unparseable-expression", dec.failure);
      return Result.succeed(dec.success);
    }
    const intRes = parseExactIntValue(lexeme);
    if (Result.isFailure(intRes))
      return extFail("unparseable-expression", intRes.failure);
    return Result.succeed(intRes.success);
  };

  const parseNode = (
    depth: number
  ): Result.Result<ExactJsonNode, ExtractionError> => {
    if (hooks.isDepthExceeded(depth))
      return extFail("unparseable-expression", "JSON nesting depth exceeded");
    skipWs();
    if (pos >= len)
      return extFail("unparseable-expression", "Unexpected end of JSON");
    const ch = raw[pos];
    if (ch === "{") {
      pos += 1;
      skipWs();
      const entries: Array<readonly [string, ExactJsonNode]> = [];
      const seen = new Set<string>();
      if (raw[pos] === "}") {
        pos += 1;
        return Result.succeed({ kind: "object", entries });
      }
      while (pos < len) {
        skipWs();
        const keyRes = parseString();
        if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
        const key = keyRes.success;
        const isForbidden = FORBIDDEN_KEYS.has(key);
        if (isForbidden) forbiddenKeysFound.add(key);
        const dupRes = hooks.checkDupJsonKey(seen, key);
        if (Result.isFailure(dupRes)) return Result.fail(dupRes.failure);
        if (!isForbidden) seen.add(key);
        skipWs();
        if (raw[pos] !== ":")
          return extFail(
            "unparseable-expression",
            "Expected ':' in JSON object"
          );
        pos += 1;
        const valRes = parseNode(depth + 1);
        if (Result.isFailure(valRes)) return valRes;
        if (!isForbidden) entries.push([key, valRes.success]);
        skipWs();
        if (raw[pos] === ",") {
          pos += 1;
          continue;
        }
        if (raw[pos] === "}") {
          pos += 1;
          return Result.succeed({ kind: "object", entries });
        }
        return extFail(
          "unparseable-expression",
          "Expected ',' or '}' in JSON object"
        );
      }
      return extFail("unparseable-expression", "Unterminated JSON object");
    }
    if (ch === "[") {
      pos += 1;
      skipWs();
      const items: Array<ExactJsonNode> = [];
      if (raw[pos] === "]") {
        pos += 1;
        return Result.succeed({ kind: "array", items });
      }
      while (pos < len) {
        const valRes = parseNode(depth + 1);
        if (Result.isFailure(valRes)) return valRes;
        items.push(valRes.success);
        skipWs();
        if (raw[pos] === ",") {
          pos += 1;
          continue;
        }
        if (raw[pos] === "]") {
          pos += 1;
          return Result.succeed({ kind: "array", items });
        }
        return extFail(
          "unparseable-expression",
          "Expected ',' or ']' in JSON array"
        );
      }
      return extFail("unparseable-expression", "Unterminated JSON array");
    }
    if (ch === '"') {
      const strRes = parseString();
      if (Result.isFailure(strRes)) return Result.fail(strRes.failure);
      return Result.succeed({ kind: "string", value: strRes.success });
    }
    if (ch === "-" || (ch !== undefined && isAsciiDigit(sCode(ch, 0))))
      return parseNumber();
    if (sStarts(sSlice(raw, pos), "true")) {
      pos += 4;
      return Result.succeed({ kind: "bool", value: true });
    }
    if (sStarts(sSlice(raw, pos), "false")) {
      pos += 5;
      return Result.succeed({ kind: "bool", value: false });
    }
    if (sStarts(sSlice(raw, pos), "null")) {
      pos += 4;
      return Result.succeed({ kind: "null" });
    }
    return extFail(
      "unparseable-expression",
      `Unexpected JSON token at offset ${String(pos)}`
    );
  };

  skipWs();
  if (pos >= len)
    return extFail("unparseable-expression", "JSON source is empty");
  const root = parseNode(0);
  if (Result.isFailure(root)) return root;
  skipWs();
  if (pos !== len)
    return extFail(
      "unparseable-expression",
      "Trailing characters after JSON value"
    );
  if (forbiddenKeysFound.size > 0) {
    const sorted = sortStrings(Arr.fromIterable(forbiddenKeysFound));
    return extFail(
      "invalid-selector",
      sorted.length === 1
        ? `Forbidden prototype-pollution key in JSON source: ${sorted[0]}`
        : `Forbidden prototype-pollution keys in JSON source: ${Arr.join(sorted, ", ")}`
    );
  }
  return root;
};

export type PathSegment =
  | { readonly kind: "key"; readonly key: string }
  | { readonly kind: "index"; readonly index: number };

type SelectorKeyStep = {
  readonly nextI: number;
  readonly bracket: boolean;
};

const parseJsonPathSelector = (
  selector: string,
  handleSelectorKey: (
    key: string,
    ch: string | undefined,
    segs: Array<PathSegment>,
    i: number
  ) => Result.Result<SelectorKeyStep, ExtractionError>
): Result.Result<ReadonlyArray<PathSegment>, ExtractionError> => {
  if (
    selector.length === 0 ||
    selector.length > MAX_CONFIG_PARITY_JSONPATH_LENGTH
  )
    return extFail(
      "invalid-selector",
      `Invalid JSONPath selector: ${selector}`
    );
  const segs: Array<PathSegment> = [];
  let i = 0;
  if (selector[0] === "$") {
    i = 1;
    if (i === selector.length)
      return extFail(
        "invalid-selector",
        "Root-only '$' selector is not permitted"
      );
  }
  const IDENT_SEG = /^[A-Za-z_][A-Za-z0-9_-]*/u;
  while (i < selector.length) {
    const ch = selector[i];
    if (ch === ".") {
      if (i === 0 && segs.length === 0)
        return extFail(
          "invalid-selector",
          `Leading '.' in selector: ${selector}`
        );
      i += 1;
      if (i >= selector.length || selector[i] === ".")
        return extFail(
          "invalid-selector",
          `Empty or recursive segment in selector: ${selector}`
        );
      const m = IDENT_SEG.exec(sSlice(selector, i));
      if (m === null)
        return extFail(
          "invalid-selector",
          `Invalid JSONPath segment in: ${selector}`
        );
      const key = m[0];
      const keyRes = handleSelectorKey(key, ch, segs, i);
      if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
      i = keyRes.success.nextI;
      continue;
    }
    if (ch === "[") {
      i += 1;
      const quote = selector[i];
      if (quote === '"' || quote === "'") {
        i += 1;
        let key = "";
        let closed = false;
        while (i < selector.length) {
          const cur = selector[i];
          if (cur === undefined) break;
          if (cur === "\\") {
            const next = selector[i + 1];
            if (next === quote || next === "\\") {
              key += next;
              i += 2;
              continue;
            }
            return extFail(
              "invalid-selector",
              `Unsupported escape in selector: ${selector}`
            );
          }
          if (cur === quote) {
            i += 1;
            closed = true;
            break;
          }
          key += cur;
          i += 1;
        }
        if (!closed || selector[i] !== "]")
          return extFail(
            "invalid-selector",
            `Malformed quoted bracket segment in: ${selector}`
          );
        if (
          key.length === 0 ||
          !isNonBlankWellFormed(key) ||
          FORBIDDEN_KEYS.has(key)
        )
          return extFail(
            "invalid-selector",
            `Invalid or forbidden key in selector: ${key}`
          );
        segs.push({ kind: "key", key });
        i += 1;
        continue;
      }
      const close = sIdx(selector, "]", i);
      if (close < 0)
        return extFail(
          "invalid-selector",
          `Unterminated '[' in selector: ${selector}`
        );
      const rawIdx = sSlice(selector, i, close);
      if (!/^(?:0|[1-9][0-9]*)$/u.test(rawIdx))
        return extFail(
          "invalid-selector",
          `Invalid array index in selector: ${selector}`
        );
      const idx = Number.parseInt(rawIdx, 10);
      if (!Number.isSafeInteger(idx))
        return extFail(
          "invalid-selector",
          `Array index out of range: ${selector}`
        );
      segs.push({ kind: "index", index: idx });
      i = close + 1;
      continue;
    }
    if (segs.length === 0 && i === 0) {
      const m = IDENT_SEG.exec(selector);
      if (m === null)
        return extFail(
          "invalid-selector",
          `Invalid JSONPath selector: ${selector}`
        );
      const key = m[0];
      if (FORBIDDEN_KEYS.has(key))
        return extFail(
          "invalid-selector",
          `Forbidden prototype key in selector: ${key}`
        );
      segs.push({ kind: "key", key });
      i += key.length;
      continue;
    }
    return extFail(
      "invalid-selector",
      `Unexpected character in JSONPath selector: ${selector}`
    );
  }
  if (segs.length === 0)
    return extFail("invalid-selector", `Empty JSONPath selector: ${selector}`);
  return Result.succeed(segs);
};

const jsonNodeToScalar = (
  node: ExactJsonNode
): Result.Result<ParityScalarValue, ExtractionError> => {
  switch (node.kind) {
    case "int":
      return Result.succeed({ kind: "int", value: node.value });
    case "decimal":
      return Result.succeed({ kind: "decimal", value: node.value });
    case "bool":
      return Result.succeed({ kind: "bool", value: node.value });
    case "string": {
      const checked = validateDecodedString(node.value);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "string", value: checked.success });
    }
    case "null":
    case "array":
    case "object":
      return extFail(
        "unparseable-expression",
        `JSON value of kind '${node.kind}' is not a supported parity scalar`
      );
  }
};

const extractJsonPath = (
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean,
  hooks: {
    readonly isDepthExceeded: (depth: number) => boolean;
    readonly checkDupJsonKey: (
      seen: ReadonlySet<string>,
      key: string
    ) => Result.Result<void, ExtractionError>;
    readonly handleSelectorKey: (
      key: string,
      ch: string | undefined,
      segs: Array<PathSegment>,
      i: number
    ) => Result.Result<SelectorKeyStep, ExtractionError>;
    readonly stringEnum: (
      resolvedDeclId: string,
      named: boolean,
      members: ReadonlyArray<readonly [string | undefined, string | undefined]>
    ) => Result.Result<ExtractedBinding, ExtractionError>;
  }
): Result.Result<ExtractedBinding, ExtractionError> => {
  const segsRes = parseJsonPathSelector(selector, hooks.handleSelectorKey);
  if (Result.isFailure(segsRes)) return Result.fail(segsRes.failure);
  const resolvedDeclId = `$${Arr.join(
    Arr.map(segsRes.success, (seg) =>
      seg.kind === "key"
        ? `[${canonicalJson(seg.key)}]`
        : `[${String(seg.index)}]`
    ),
    ""
  )}`;
  const docRes = parseExactJsonDocument(source, hooks);
  if (Result.isFailure(docRes)) return Result.fail(docRes.failure);
  let cur: ExactJsonNode = docRes.success;
  for (const seg of segsRes.success) {
    if (seg.kind === "key") {
      if (cur.kind !== "object")
        return extFail(
          "unresolved-symbol",
          `JSONPath segment '${seg.key}' cannot traverse '${cur.kind}'`
        );
      const found = Arr.findFirst(cur.entries, ([k]) => k === seg.key);
      if (found._tag === "None")
        return extFail(
          "unresolved-symbol",
          `JSONPath key not found: ${selector}`
        );
      cur = found.value[1];
    } else {
      if (cur.kind !== "array")
        return extFail(
          "unresolved-symbol",
          `JSONPath index '[${String(seg.index)}]' cannot traverse '${cur.kind}'`
        );
      const item = cur.items[seg.index];
      if (item === undefined)
        return extFail(
          "unresolved-symbol",
          `JSONPath index out of bounds: ${selector}`
        );
      cur = item;
    }
  }
  if (wireEnum) {
    if (cur.kind === "array")
      return hooks.stringEnum(
        resolvedDeclId,
        false,
        Arr.map(
          cur.items,
          (v) => [undefined, v.kind === "string" ? v.value : undefined] as const
        )
      );
    if (cur.kind === "object")
      return hooks.stringEnum(
        resolvedDeclId,
        true,
        Arr.map(
          cur.entries,
          ([name, v]) =>
            [name, v.kind === "string" ? v.value : undefined] as const
        )
      );
    return wireFailure("Expected a JSON string array or member map");
  }
  if (cur.kind === "object") {
    if (cur.entries.length > MAX_CONFIG_PARITY_TABLE_ENTRIES)
      return extFail(
        "unparseable-expression",
        "JSON table exceeds entry limit"
      );
    const entries: Array<ParityTableEntry> = [];
    for (const [k, v] of cur.entries) {
      if (
        !isNonBlankWellFormed(k) ||
        Str.trim(k) !== k ||
        k.length > MAX_CONFIG_PARITY_SYMBOL_LENGTH ||
        FORBIDDEN_KEYS.has(k)
      )
        return extFail(
          "unparseable-expression",
          `Invalid JSON table key: ${k}`
        );
      const scalar = jsonNodeToScalar(v);
      if (Result.isFailure(scalar)) return Result.fail(scalar.failure);
      entries.push({ key: k, value: scalar.success });
    }
    return Result.succeed({
      value: canonicalParityValue({ kind: "table", entries }, ordered),
      resolvedDeclId,
    });
  }
  const scalarRes = jsonNodeToScalar(cur);
  if (Result.isFailure(scalarRes)) return Result.fail(scalarRes.failure);
  return Result.succeed({ value: scalarRes.success, resolvedDeclId });
};

export const jsonOps = {
  extractJsonPath,
  parseExactJsonDocument,
  parseJsonPathSelector,
};
