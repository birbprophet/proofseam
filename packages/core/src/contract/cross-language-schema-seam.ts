import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import {
  Language,
  type Node as RustNode,
  Parser,
  type Tree,
} from "web-tree-sitter";

import {
  canonicalSchemaFailureMessage,
  decodeCommonEscapeAt,
  type ExactJsonNode,
  formatBigInt,
  isDecimalLike,
  parseExactDecimalValue,
  parseExactIntBigIntWith,
  parseExactJsonDocument,
  parseJsonPathSelector,
  type PathSegment,
  RUST_FLOAT_SUFFIXES,
  RUST_INT_BOUNDS,
  RUST_INT_SUFFIXES,
  validateDecodedString,
  validateExactF32Decimal,
  validateExactFloatDecimal,
} from "./config-parity-seam.ts";
import { startParserRuntime } from "./parser-runtime.ts";
import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
  strict,
} from "./text.ts";

export const CROSS_LANGUAGE_SCHEMA_VERSION =
  "cross-language-schema-seam/1" as const;

export const MAX_XLS_ITEMS = 256;
export const MAX_XLS_BINDINGS_PER_ITEM = 32;
export const MAX_XLS_CONTROLS = 256;
export const MAX_XLS_SOURCES = 256;
export const MAX_XLS_SOURCE_CHARS = 262_144;
export const MAX_XLS_PATH_LENGTH = 512;
export const MAX_XLS_SYMBOL_LENGTH = 256;
export const MAX_XLS_SELECTOR_LENGTH = 512;
export const MAX_XLS_DEPTH = 32;
export const MAX_XLS_VARIANTS = 256;
export const MAX_XLS_FIELDS = 256;
export const MAX_XLS_BYTES = 16_384;

const MAX_SAFE_INT_BIG = 9007199254740991n;
const MIN_SAFE_INT_BIG = -9007199254740991n;
const MAX_SCAN_NODES = 100_000;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const sCode = (s: string, idx: number): number =>
  Option.getOrElse(Str.charCodeAt(idx)(s), () => -1);
const sSlice = (s: string, start: number, end?: number): string =>
  Str.slice(start, end)(s);
const sStarts = (s: string, prefix: string): boolean =>
  Str.startsWith(prefix)(s);
const sEnds = (s: string, suffix: string): boolean => Str.endsWith(suffix)(s);
const sInc = (s: string, sub: string): boolean => Str.includes(sub)(s);
const sIdx = (s: string, sub: string, from?: number): number => {
  const slice = from === undefined ? s : Str.slice(from)(s);
  const found = Str.indexOf(sub)(slice);
  if (Option.isNone(found)) return -1;
  return (from ?? 0) + found.value;
};

const WellFormedNoNulText = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && !Str.includes("\0")(s)) ||
      "text must be well-formed UTF-16 without NUL"
  )
);

export const CrossLanguageIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_XLS_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type CrossLanguageIdent = typeof CrossLanguageIdent.Type;

export const CrossLanguageSelector = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s && s.length <= MAX_XLS_SELECTOR_LENGTH) ||
      "selector must be trimmed and within length limit"
  )
);
export type CrossLanguageSelector = typeof CrossLanguageSelector.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const CrossLanguageRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_XLS_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type CrossLanguageRepoPath = typeof CrossLanguageRepoPath.Type;

export const CrossLanguageKind = Lit(["rust", "typescript", "json", "yaml"]);
export type CrossLanguageKind = typeof CrossLanguageKind.Type;

export const CrossLanguageItemKind = Lit(["constant", "enum", "schema"]);
export type CrossLanguageItemKind = typeof CrossLanguageItemKind.Type;

export const CONSTANT_RULES = [
  "constant-value-mismatch",
  "constant-type-mismatch",
] as const;

export const ENUM_RULES = [
  "enum-missing-variant",
  "enum-extra-variant",
  "enum-renamed-variant",
  "enum-renumbered-variant",
  "enum-duplicate-variant",
  "enum-tagging-mismatch",
] as const;

export const SCHEMA_RULES = [
  "schema-missing-field",
  "schema-extra-field",
  "schema-field-order-mismatch",
  "schema-field-type-mismatch",
  "schema-optional-nullable-mismatch",
  "schema-default-mismatch",
] as const;

export const CrossLanguageRuleCode = Lit([
  ...CONSTANT_RULES,
  ...ENUM_RULES,
  ...SCHEMA_RULES,
  "strict-format-violation",
  "unevaluable-source",
]);
export type CrossLanguageRuleCode = typeof CrossLanguageRuleCode.Type;

export const CrossLanguageViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "zero-checked-items",
  "duplicate-item",
  "duplicate-source-path",
  "duplicate-binding",
  "insufficient-bindings",
  "unresolved-source",
  "oversized-source",
  "parser-unavailable",
  "strict-format-violation",
  "unevaluable-source",
  ...CONSTANT_RULES,
  ...ENUM_RULES,
  ...SCHEMA_RULES,
  "missing-control",
  "duplicate-control",
  "noop-control",
  "unnoticed-control",
  "control-wrong-rule",
]);
export type CrossLanguageViolationCode = typeof CrossLanguageViolationCode.Type;

export const CrossLanguageBinding = St({
  id: Opt(CrossLanguageIdent),
  language: CrossLanguageKind,
  sourcePath: CrossLanguageRepoPath,
  selector: CrossLanguageSelector,
});
export type CrossLanguageBinding = typeof CrossLanguageBinding.Type;

export const CrossLanguageSchemaItem = St({
  itemId: CrossLanguageIdent,
  kind: CrossLanguageItemKind,
  ordered: Opt(S.Boolean),
  strictTypeWidth: Opt(S.Boolean),
  bindings: A(CrossLanguageBinding).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_XLS_BINDINGS_PER_ITEM ||
        `bindings count must not exceed ${String(MAX_XLS_BINDINGS_PER_ITEM)}`
    )
  ),
});
export type CrossLanguageSchemaItem = typeof CrossLanguageSchemaItem.Type;

export const CrossLanguageInlineSource = St({
  path: CrossLanguageRepoPath,
  content: WellFormedNoNulText.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_XLS_SOURCE_CHARS ||
        `source content exceeds ${String(MAX_XLS_SOURCE_CHARS)} characters`
    )
  ),
});
export type CrossLanguageInlineSource = typeof CrossLanguageInlineSource.Type;

export interface CrossLanguageSource {
  readonly path: string;
  readonly content: string | null;
}

export const CrossLanguagePlantedControl = St({
  id: CrossLanguageIdent,
  rule: CrossLanguageRuleCode,
  itemId: CrossLanguageIdent,
  sourceOverrides: A(CrossLanguageInlineSource).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_XLS_SOURCES ||
        `sourceOverrides count must not exceed ${String(MAX_XLS_SOURCES)}`
    )
  ),
});
export type CrossLanguagePlantedControl =
  typeof CrossLanguagePlantedControl.Type;

export const CrossLanguageSchemaInput = St({
  schemaVersion: L(CROSS_LANGUAGE_SCHEMA_VERSION),
  seamId: CrossLanguageIdent,
  items: A(CrossLanguageSchemaItem).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_XLS_ITEMS ||
        `items count must not exceed ${String(MAX_XLS_ITEMS)}`
    )
  ),
  controls: A(CrossLanguagePlantedControl).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_XLS_CONTROLS ||
        `controls count must not exceed ${String(MAX_XLS_CONTROLS)}`
    )
  ),
  sources: Opt(
    A(CrossLanguageInlineSource).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_XLS_SOURCES ||
          `sources count must not exceed ${String(MAX_XLS_SOURCES)}`
      )
    )
  ),
});
export type CrossLanguageSchemaInput = typeof CrossLanguageSchemaInput.Type;

export const CrossLanguageSchemaFinding = St({
  code: CrossLanguageViolationCode,
  itemId: NB,
  language: Opt(CrossLanguageKind),
  sourcePath: Opt(NB),
  selector: Opt(NB),
  fieldPath: Opt(NB),
  message: NB,
});
export type CrossLanguageSchemaFinding = typeof CrossLanguageSchemaFinding.Type;

export const CrossLanguageUncheckedItem = St({
  itemId: NB,
  sourcePath: Opt(NB),
  reason: NB,
});
export type CrossLanguageUncheckedItem = typeof CrossLanguageUncheckedItem.Type;

export const CrossLanguageControlResult = St({
  id: NB,
  rule: CrossLanguageRuleCode,
  itemId: NB,
  ok: S.Boolean,
  observedCodes: A(CrossLanguageViolationCode),
});
export type CrossLanguageControlResult = typeof CrossLanguageControlResult.Type;

export const CrossLanguageSchemaTotals = St({
  items: StrictNat,
  checkedItems: StrictNat,
  uncheckedItems: StrictNat,
  bindings: StrictNat,
  resolvedBindings: StrictNat,
  checkedSources: StrictNat,
  controls: StrictNat,
  passedControls: StrictNat,
  constants: StrictNat,
  enums: StrictNat,
  schemas: StrictNat,
});
export type CrossLanguageSchemaTotals = typeof CrossLanguageSchemaTotals.Type;

export const CrossLanguageSchemaVerdict = St({
  schemaVersion: L(CROSS_LANGUAGE_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedItems: A(NB),
  checkedSources: A(NB),
  uncheckedItems: A(CrossLanguageUncheckedItem),
  checkedControls: A(CrossLanguageControlResult),
  requiredRules: A(CrossLanguageRuleCode),
  totals: CrossLanguageSchemaTotals,
  violations: A(CrossLanguageSchemaFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted ===
    (v.violations.length === 0 &&
      v.totals.checkedItems > 0 &&
      v.totals.uncheckedItems === 0)
      ? undefined
      : "accepted iff zero violations, checkedItems > 0, and zero uncheckedItems"
  )
);
export type CrossLanguageSchemaVerdict = typeof CrossLanguageSchemaVerdict.Type;

type ConstantValue =
  | { readonly kind: "int"; readonly value: string }
  | { readonly kind: "float"; readonly value: string }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "bytes"; readonly hex: string }
  | { readonly kind: "null" };

type DeclaredTypeTag =
  | {
      readonly kind: "int";
      readonly signed: boolean;
      readonly width: number | "any";
      readonly raw: string;
    }
  | { readonly kind: "float"; readonly width: 32 | 64; readonly raw: string }
  | { readonly kind: "number"; readonly raw: string }
  | { readonly kind: "bool"; readonly raw: string }
  | { readonly kind: "string"; readonly raw: string }
  | { readonly kind: "bytes"; readonly length?: number; readonly raw: string }
  | { readonly kind: "null"; readonly raw: string }
  | { readonly kind: "inferred"; readonly raw: string };

type EnumTagging =
  | { readonly kind: "unit" }
  | { readonly kind: "external" }
  | { readonly kind: "internal"; readonly tag: string }
  | {
      readonly kind: "adjacent";
      readonly tag: string;
      readonly content: string;
    }
  | { readonly kind: "untagged" };

type SchemaType =
  | {
      readonly kind: "int";
      readonly signed: boolean;
      readonly width: number | "any";
    }
  | { readonly kind: "float"; readonly width: 32 | 64 }
  | { readonly kind: "number" }
  | { readonly kind: "bool" }
  | { readonly kind: "string" }
  | { readonly kind: "bytes"; readonly length?: number }
  | { readonly kind: "null" }
  | { readonly kind: "array"; readonly element: SchemaType }
  | {
      readonly kind: "fixed-array";
      readonly element: SchemaType;
      readonly length: number;
    }
  | { readonly kind: "tuple"; readonly elements: ReadonlyArray<SchemaType> }
  | {
      readonly kind: "map";
      readonly key: SchemaType;
      readonly value: SchemaType;
    }
  | { readonly kind: "literal"; readonly value: ConstantValue }
  | {
      readonly kind: "object";
      readonly name?: string;
      readonly fields: ReadonlyArray<SchemaField>;
    }
  | {
      readonly kind: "enum";
      readonly name?: string;
      readonly tagging: EnumTagging;
      readonly variants: ReadonlyArray<EnumVariant>;
    }
  | { readonly kind: "union"; readonly members: ReadonlyArray<SchemaType> };

interface SchemaField {
  readonly wireName: string;
  readonly sourceName: string;
  readonly type: SchemaType;
  readonly optional: boolean;
  readonly nullable: boolean;
  readonly hasDefault: boolean;
  readonly defaultValue?: ConstantValue;
}

interface EnumVariant {
  readonly sourceName: string;
  readonly wireKey: string;
  readonly valueKind: "wire-name" | "int" | "string" | "payload";
  readonly discriminant?: string;
  readonly stringValue?: string;
  readonly payload?: SchemaType;
  readonly payloadKind?: "unit" | "tuple" | "struct";
}

type ExtractedItem =
  | {
      readonly kind: "constant";
      readonly value: ConstantValue;
      readonly declaredType: DeclaredTypeTag;
      readonly declId: string;
    }
  | {
      readonly kind: "enum";
      readonly tagging: EnumTagging;
      readonly variants: ReadonlyArray<EnumVariant>;
      readonly duplicateNotes: ReadonlyArray<string>;
      readonly declId: string;
    }
  | {
      readonly kind: "schema";
      readonly schema: SchemaType;
      readonly declId: string;
    };

type ExtractErr = {
  readonly code:
    | "strict-format-violation"
    | "unevaluable-source"
    | "parser-unavailable"
    | "enum-duplicate-variant";
  readonly message: string;
};

const eFail = (
  code: ExtractErr["code"],
  message: string
): Result.Result<never, ExtractErr> => Result.fail({ code, message });

const findForbiddenKeys = (
  root: unknown
): { readonly keys: ReadonlyArray<string>; readonly truncated: boolean } => {
  const seen = new Set<object>();
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    if (found.size === FORBIDDEN_KEYS.size) break;
    const cur = stack.pop();
    if (typeof cur !== "object" || cur === null) continue;
    if (seen.has(cur)) continue;
    visited += 1;
    if (visited > MAX_SCAN_NODES) return { keys: [], truncated: true };
    seen.add(cur);
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    for (const key of Object.getOwnPropertyNames(cur)) {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
      const desc = Object.getOwnPropertyDescriptor(cur, key);
      if (desc !== undefined && "value" in desc) stack.push(desc.value);
    }
  }
  return { keys: sortStrings(Arr.fromIterable(found)), truncated: false };
};

export const decodeCrossLanguageSchemaInput = (
  raw: unknown
): Result.Result<CrossLanguageSchemaInput, { readonly message: string }> => {
  const forbidden = findForbiddenKeys(raw);
  if (forbidden.truncated)
    return Result.fail({ message: "Input exceeded forbidden-key scan limit" });
  if (forbidden.keys.length > 0)
    return Result.fail({
      message:
        forbidden.keys.length === 1
          ? `Forbidden prototype-pollution key: ${forbidden.keys[0]}`
          : `Forbidden prototype-pollution keys: ${Arr.join(forbidden.keys, ", ")}`,
    });
  return Result.mapError(
    S.decodeUnknownResult(CrossLanguageSchemaInput)(raw, {
      ...strict,
      errors: "all",
    }),
    (err) => ({ message: canonicalSchemaFailureMessage(err.issue) })
  );
};

export const decodeCrossLanguageSchemaInputJson = (
  raw: string
): Result.Result<CrossLanguageSchemaInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeCrossLanguageSchemaInput(parsed.success),
    (e) => `Invalid cross-language-schema input: ${e.message}`
  );
};

export const crossLanguageSchemaSourcePaths = (
  input: CrossLanguageSchemaInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe([
      ...Arr.flatMap(input.items, (item) =>
        Arr.map(item.bindings, (b) => b.sourcePath)
      ),
      ...Arr.flatMap(input.controls, (c) =>
        Arr.map(c.sourceOverrides, (s) => s.path)
      ),
    ])
  );

export const applicableCrossLanguageRules = (
  items: ReadonlyArray<Pick<CrossLanguageSchemaItem, "kind">>
): ReadonlyArray<CrossLanguageRuleCode> => {
  const rules: Array<CrossLanguageRuleCode> = [];
  if (Arr.some(items, (i) => i.kind === "constant"))
    rules.push(...CONSTANT_RULES);
  if (Arr.some(items, (i) => i.kind === "enum")) rules.push(...ENUM_RULES);
  if (Arr.some(items, (i) => i.kind === "schema")) rules.push(...SCHEMA_RULES);
  return rules;
};

const bytesToHex = (bytes: ReadonlyArray<number>): string =>
  Arr.join(
    Arr.map(bytes, (b) => Str.padStart(2, "0")(b.toString(16))),
    ""
  );

const decodeBase64Strict = (
  raw: string
): Result.Result<ReadonlyArray<number>, string> => {
  const clean = Str.replaceAll(/\s+/gu, "")(raw);
  if (clean.length === 0) return Result.succeed([]);
  if (clean.length % 4 !== 0 || !/^[A-Za-z0-9+/]*={0,2}$/u.test(clean))
    return Result.fail("Invalid base64 byte literal");
  const alphabet =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const out: Array<number> = [];
  for (let i = 0; i < clean.length; i += 4) {
    const c0 = sIdx(alphabet, clean[i] ?? "");
    const c1 = sIdx(alphabet, clean[i + 1] ?? "");
    const ch2 = clean[i + 2] ?? "";
    const ch3 = clean[i + 3] ?? "";
    if (c0 < 0 || c1 < 0) return Result.fail("Invalid base64 character");
    const pad2 = ch2 === "=";
    const pad3 = ch3 === "=";
    if (pad2 && !pad3) return Result.fail("Invalid base64 padding");
    if ((pad2 || pad3) && i + 4 !== clean.length)
      return Result.fail("Unexpected base64 padding before end");
    const c2 = pad2 ? 0 : sIdx(alphabet, ch2);
    const c3 = pad3 ? 0 : sIdx(alphabet, ch3);
    if (c2 < 0 || c3 < 0) return Result.fail("Invalid base64 character");
    const n = (c0 << 18) | (c1 << 12) | (c2 << 6) | c3;
    out.push((n >> 16) & 0xff);
    if (!pad2) out.push((n >> 8) & 0xff);
    if (!pad3) out.push(n & 0xff);
    if (out.length > MAX_XLS_BYTES)
      return Result.fail(`Byte literal exceeds ${String(MAX_XLS_BYTES)} bytes`);
  }
  return Result.succeed(out);
};

const decodeRustByteString = (
  lit: string
): Result.Result<ReadonlyArray<number>, string> => {
  if (sStarts(lit, "br")) {
    let j = 2;
    let hashes = 0;
    while (j < lit.length && lit[j] === "#") {
      hashes += 1;
      j += 1;
    }
    const closer = `"${Str.repeat(hashes)("#")}`;
    if (lit[j] !== '"' || !sEnds(lit, closer))
      return Result.fail("Malformed Rust raw byte string");
    const body = sSlice(lit, j + 1, lit.length - closer.length);
    const out: Array<number> = [];
    for (let i = 0; i < body.length; i += 1) {
      const code = sCode(body, i);
      if (code > 0x7f)
        return Result.fail("Non-ASCII byte in Rust raw byte string");
      out.push(code);
    }
    return Result.succeed(out);
  }
  if (!sStarts(lit, 'b"') || !sEnds(lit, '"'))
    return Result.fail("Malformed Rust byte string literal");
  const body = sSlice(lit, 2, lit.length - 1);
  const out: Array<number> = [];
  let i = 0;
  while (i < body.length) {
    const ch = body[i];
    if (ch === "\\") {
      if (body[i + 1] === "\n") {
        i += 2;
        while (
          i < body.length &&
          (body[i] === " " ||
            body[i] === "\t" ||
            body[i] === "\r" ||
            body[i] === "\n")
        )
          i += 1;
        continue;
      }
      if (body[i + 1] === "x") {
        const hex = sSlice(body, i + 2, i + 4);
        if (!/^[0-9a-fA-F]{2}$/u.test(hex))
          return Result.fail("Invalid \\x escape in Rust byte string");
        out.push(Number.parseInt(hex, 16));
        i += 4;
        continue;
      }
      if (body[i + 1] === "n") {
        out.push(0x0a);
        i += 2;
        continue;
      }
      if (body[i + 1] === "r") {
        out.push(0x0d);
        i += 2;
        continue;
      }
      if (body[i + 1] === "t") {
        out.push(0x09);
        i += 2;
        continue;
      }
      if (body[i + 1] === "\\") {
        out.push(0x5c);
        i += 2;
        continue;
      }
      if (body[i + 1] === "0") {
        out.push(0x00);
        i += 2;
        continue;
      }
      if (body[i + 1] === '"') {
        out.push(0x22);
        i += 2;
        continue;
      }
      if (body[i + 1] === "'") {
        out.push(0x27);
        i += 2;
        continue;
      }
      return Result.fail("Unsupported escape in Rust byte string");
    }
    const code = sCode(body, i);
    if (code > 0x7f) return Result.fail("Non-ASCII byte in Rust byte string");
    out.push(code);
    i += 1;
  }
  if (out.length > MAX_XLS_BYTES)
    return Result.fail(`Byte literal exceeds ${String(MAX_XLS_BYTES)} bytes`);
  return Result.succeed(out);
};

const decodeRustStringLiteral = (
  raw: string
): Result.Result<string, string> => {
  if (sStarts(raw, "r")) {
    let j = 1;
    let hashes = 0;
    while (j < raw.length && raw[j] === "#") {
      hashes += 1;
      j += 1;
    }
    const closer = `"${Str.repeat(hashes)("#")}`;
    if (raw[j] !== '"' || !sEnds(raw, closer))
      return Result.fail("Malformed Rust raw string");
    return validateDecodedString(
      sSlice(raw, j + 1, raw.length - closer.length)
    );
  }
  if (!sStarts(raw, '"') || !sEnds(raw, '"'))
    return Result.fail("Malformed Rust string literal");
  const body = sSlice(raw, 1, raw.length - 1);
  let out = "";
  let i = 0;
  while (i < body.length) {
    if (body[i] === "\\") {
      if (body[i + 1] === "\n") {
        i += 2;
        while (
          i < body.length &&
          (body[i] === " " ||
            body[i] === "\t" ||
            body[i] === "\r" ||
            body[i] === "\n")
        )
          i += 1;
        continue;
      }
      const esc = decodeCommonEscapeAt({ src: body, pos: i + 1 });
      if (Result.isFailure(esc)) return Result.fail(esc.failure);
      out += esc.success[0];
      i = esc.success[1];
      continue;
    }
    out += body[i] ?? "";
    i += 1;
  }
  return validateDecodedString(out);
};

const RUST_INT_INFO = new Map<
  string,
  {
    readonly signed: boolean;
    readonly width: number;
    readonly min: bigint;
    readonly max: bigint;
  }
>([
  ["u8", { signed: false, width: 8, min: 0n, max: 255n }],
  ["u16", { signed: false, width: 16, min: 0n, max: 65535n }],
  ["u32", { signed: false, width: 32, min: 0n, max: 4294967295n }],
  ["u64", { signed: false, width: 64, min: 0n, max: 18446744073709551615n }],
  [
    "u128",
    {
      signed: false,
      width: 128,
      min: 0n,
      max: 340282366920938463463374607431768211455n,
    },
  ],
  ["usize", { signed: false, width: 32, min: 0n, max: 4294967295n }],
  ["i8", { signed: true, width: 8, min: -128n, max: 127n }],
  ["i16", { signed: true, width: 16, min: -32768n, max: 32767n }],
  ["i32", { signed: true, width: 32, min: -2147483648n, max: 2147483647n }],
  [
    "i64",
    {
      signed: true,
      width: 64,
      min: -9223372036854775808n,
      max: 9223372036854775807n,
    },
  ],
  [
    "i128",
    {
      signed: true,
      width: 128,
      min: -170141183460469231731687303715884105728n,
      max: 170141183460469231731687303715884105727n,
    },
  ],
  ["isize", { signed: true, width: 32, min: -2147483648n, max: 2147483647n }],
]);

const castBigIntToRustType = (
  value: bigint,
  target: string
): Result.Result<bigint, string> => {
  const info = RUST_INT_INFO.get(target);
  if (info === undefined)
    return Result.fail(`Unsupported integer cast target '${target}'`);
  const bits = BigInt(info.width);
  const mod = 1n << bits;
  const masked = ((value % mod) + mod) % mod;
  if (!info.signed) return Result.succeed(masked);
  const signBit = 1n << (bits - 1n);
  return Result.succeed(masked >= signBit ? masked - mod : masked);
};

const SERDE_RENAME_CASES = new Set([
  "lowercase",
  "UPPERCASE",
  "PascalCase",
  "camelCase",
  "snake_case",
  "SCREAMING_SNAKE_CASE",
  "kebab-case",
  "SCREAMING-KEBAB-CASE",
]);

const splitWords = (ident: string): ReadonlyArray<string> => {
  const words: Array<string> = [];
  let cur = "";
  for (let i = 0; i < ident.length; i += 1) {
    const ch = ident[i] ?? "";
    const prev = i > 0 ? (ident[i - 1] ?? "") : "";
    const next = i + 1 < ident.length ? (ident[i + 1] ?? "") : "";
    if (ch === "_" || ch === "-") {
      if (cur.length > 0) {
        words.push(cur);
        cur = "";
      }
      continue;
    }
    const isUpper = ch >= "A" && ch <= "Z";
    const prevLower = prev >= "a" && prev <= "z";
    const prevDigit = prev >= "0" && prev <= "9";
    const prevUpper = prev >= "A" && prev <= "Z";
    const nextLower = next >= "a" && next <= "z";
    if (
      cur.length > 0 &&
      isUpper &&
      (prevLower || prevDigit || (prevUpper && nextLower))
    ) {
      words.push(cur);
      cur = ch;
    } else {
      cur += ch;
    }
  }
  if (cur.length > 0) words.push(cur);
  return words;
};

const applySerdeRenameAll = (name: string, rule: string): string => {
  const words = splitWords(name);
  switch (rule) {
    case "lowercase":
      return Str.toLowerCase(name);
    case "UPPERCASE":
      return Str.toUpperCase(name);
    case "snake_case":
      return Arr.join(Arr.map(words, Str.toLowerCase), "_");
    case "SCREAMING_SNAKE_CASE":
      return Arr.join(Arr.map(words, Str.toUpperCase), "_");
    case "kebab-case":
      return Arr.join(Arr.map(words, Str.toLowerCase), "-");
    case "SCREAMING-KEBAB-CASE":
      return Arr.join(Arr.map(words, Str.toUpperCase), "-");
    case "PascalCase":
      return Arr.join(
        Arr.map(words, (w) =>
          w.length === 0
            ? ""
            : `${Str.toUpperCase(sSlice(w, 0, 1))}${Str.toLowerCase(sSlice(w, 1))}`
        ),
        ""
      );
    case "camelCase":
      return Arr.join(
        Arr.map(words, (w, i) => {
          if (w.length === 0) return "";
          const lower = Str.toLowerCase(w);
          return i === 0
            ? lower
            : `${Str.toUpperCase(sSlice(lower, 0, 1))}${sSlice(lower, 1)}`;
        }),
        ""
      );
    default:
      return name;
  }
};

interface EmbeddedFile extends Blob {
  readonly name?: string;
}

declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;

type LoadWasmAsset = (pkg: string, file: string) => Promise<Uint8Array>;

const embeddedAsset = (file: string): EmbeddedFile | undefined => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === file ||
      (f.name !== undefined && Str.endsWith(`/${file}`)(f.name))
    )
      return f;
  }
  return undefined;
};

const defaultLoadWasm: LoadWasmAsset = async (pkg, file) => {
  const embedded = embeddedAsset(file);
  if (embedded !== undefined)
    return new Uint8Array(await embedded.arrayBuffer());
  for (let cur = dirname(fileURLToPath(import.meta.url)); ;) {
    const p = join(cur, "node_modules", pkg, file);
    if (existsSync(p)) return readFileSync(p);
    const par = dirname(cur);
    if (par === cur) throw new Error(`Missing WASM asset ${pkg}/${file}`);
    cur = par;
  }
};

let rustParserInstance: Parser | undefined;
let rustParserPending: Promise<Result.Result<void, string>> | undefined;

const isRustRuntimeReady = (): boolean =>
  Result.isSuccess(
    Result.try(() => {
      new Parser().delete();
    })
  );

const initRustParser = async (
  load: LoadWasmAsset
): Promise<Result.Result<void, string>> => {
  try {
    const grammar = await load("tree-sitter-rust", "tree-sitter-rust.wasm");
    if (!isRustRuntimeReady()) {
      const runtime = await load("web-tree-sitter", "web-tree-sitter.wasm");
      await startParserRuntime(async () => {
        if (!isRustRuntimeReady()) await Parser.init({ wasmBinary: runtime });
      });
    }
    const parser = new Parser();
    parser.setLanguage(await Language.load(grammar));
    rustParserInstance = parser;
    return Result.succeed(undefined);
  } catch (err) {
    return Result.fail(err instanceof Error ? err.message : String(err));
  }
};

export const prepareCrossLanguageSchemaParser = (
  load: LoadWasmAsset = defaultLoadWasm
): Promise<Result.Result<void, string>> => {
  if (rustParserInstance !== undefined)
    return Promise.resolve(Result.succeed(undefined));
  rustParserPending ??= initRustParser(load).finally(() => {
    rustParserPending = undefined;
  });
  return rustParserPending;
};

const isTriviaNode = (n: RustNode): boolean =>
  n.type === "line_comment" || n.type === "block_comment";

const unrawRust = (raw: string): string =>
  sStarts(raw, "r#") ? sSlice(raw, 2) : raw;

const precedingAttrs = (node: RustNode): ReadonlyArray<RustNode> => {
  const out: Array<RustNode> = [];
  for (let p = node.previousNamedSibling; p; p = p.previousNamedSibling) {
    if (isTriviaNode(p)) continue;
    if (p.type === "attribute_item") {
      out.push(p);
      continue;
    }
    break;
  }
  return Arr.reverse(out);
};

interface SerdeItem {
  readonly key: string;
  readonly value?: string;
  readonly nested?: ReadonlyArray<SerdeItem>;
}

const parseSerdeTokenList = (
  tokens: ReadonlyArray<RustNode>,
  sourcePath: string
): Result.Result<ReadonlyArray<SerdeItem>, ExtractErr> => {
  const inner =
    tokens[0]?.text === "(" && tokens[tokens.length - 1]?.text === ")"
      ? tokens.slice(1, tokens.length - 1)
      : tokens;
  const items: Array<SerdeItem> = [];
  let i = 0;
  while (i < inner.length) {
    const cur = inner[i];
    if (cur === undefined || isTriviaNode(cur)) {
      i += 1;
      continue;
    }
    if (cur.text === ",") {
      i += 1;
      continue;
    }
    if (cur.type !== "identifier" && cur.type !== "default")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: unsupported serde attribute token '${cur.text}'`
      );
    const key = unrawRust(cur.text);
    i += 1;
    const next = inner[i];
    if (next?.text === "=") {
      i += 1;
      const valNode = inner[i];
      if (valNode === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: missing value for serde attribute '${key}'`
        );
      if (
        valNode.type !== "string_literal" &&
        valNode.type !== "raw_string_literal"
      )
        return eFail(
          "unevaluable-source",
          `${sourcePath}: non-string value for serde attribute '${key}'`
        );
      const decoded = decodeRustStringLiteral(valNode.text);
      if (Result.isFailure(decoded))
        return eFail("unevaluable-source", `${sourcePath}: ${decoded.failure}`);
      items.push({ key, value: decoded.success });
      i += 1;
    } else if (next?.type === "token_tree") {
      const nestedRes = parseSerdeTokenList(next.children, sourcePath);
      if (Result.isFailure(nestedRes)) return Result.fail(nestedRes.failure);
      items.push({ key, nested: nestedRes.success });
      i += 1;
    } else {
      items.push({ key });
    }
  }
  return Result.succeed(items);
};

interface ParsedSerdeAttrs {
  readonly rename?: string;
  readonly renameAll?: string;
  readonly tag?: string;
  readonly content?: string;
  readonly untagged: boolean;
  readonly denyUnknownFields: boolean;
  readonly transparent: boolean;
  readonly hasDefault: boolean;
  readonly skip: boolean;
  readonly skipSerializingIf: boolean;
  readonly repr?: string;
}

const parseRustAttrs = (
  attrs: ReadonlyArray<RustNode>,
  scope: "container" | "variant" | "field",
  sourcePath: string
): Result.Result<ParsedSerdeAttrs, ExtractErr> => {
  let rename: string | undefined;
  let renameAll: string | undefined;
  let tag: string | undefined;
  let content: string | undefined;
  let untagged = false;
  let denyUnknownFields = false;
  let transparent = false;
  let hasDefault = false;
  let skip = false;
  let skipSerializingIf = false;
  let repr: string | undefined;

  for (const attrItem of attrs) {
    const attr = Arr.findFirst(
      attrItem.namedChildren,
      (c) => c.type === "attribute"
    );
    if (Option.isNone(attr)) continue;
    const attrNode = attr.value;
    const head = Arr.findFirst(attrNode.namedChildren, (c) => !isTriviaNode(c));
    if (Option.isNone(head)) continue;
    const attrName = head.value.text;
    if (attrName === "cfg" || attrName === "cfg_attr")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: conditional compilation attribute '#[${attrName}(...)]' cannot be evaluated statically`
      );
    if (attrName === "repr") {
      const args = attrNode.childForFieldName("arguments");
      if (args !== null) {
        const inner = Arr.filter(
          args.children,
          (c) =>
            c.text !== "(" &&
            c.text !== ")" &&
            c.text !== "," &&
            !isTriviaNode(c)
        );
        if (inner.length === 1 && RUST_INT_INFO.has(inner[0]?.text ?? "")) {
          repr = inner[0]?.text;
        } else if (
          inner.length === 1 &&
          (inner[0]?.text === "C" || inner[0]?.text === "transparent")
        ) {
          if (inner[0].text === "transparent") transparent = true;
        } else {
          return eFail(
            "unevaluable-source",
            `${sourcePath}: unsupported repr attribute '${attrNode.text}'`
          );
        }
      }
      continue;
    }
    if (attrName !== "serde") continue;
    const args = attrNode.childForFieldName("arguments");
    if (args === null)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: empty #[serde] attribute`
      );
    const itemsRes = parseSerdeTokenList(args.children, sourcePath);
    if (Result.isFailure(itemsRes)) return Result.fail(itemsRes.failure);
    for (const item of itemsRes.success) {
      if (item.key === "rename") {
        if (item.value !== undefined) {
          rename = item.value;
        } else if (item.nested !== undefined) {
          let ser: string | undefined;
          let de: string | undefined;
          for (const sub of item.nested) {
            if (sub.key === "serialize" && sub.value !== undefined)
              ser = sub.value;
            else if (sub.key === "deserialize" && sub.value !== undefined)
              de = sub.value;
            else
              return eFail(
                "unevaluable-source",
                `${sourcePath}: unsupported serde rename sub-attribute '${sub.key}'`
              );
          }
          if (ser === undefined || de === undefined || ser !== de)
            return eFail(
              "unevaluable-source",
              `${sourcePath}: asymmetric serde rename(serialize/deserialize) is ambiguous on the wire`
            );
          rename = ser;
        } else {
          return eFail(
            "unevaluable-source",
            `${sourcePath}: malformed serde rename attribute`
          );
        }
      } else if (item.key === "rename_all" && scope === "container") {
        if (item.value === undefined || !SERDE_RENAME_CASES.has(item.value))
          return eFail(
            "unevaluable-source",
            `${sourcePath}: unsupported serde rename_all '${item.value ?? ""}'`
          );
        renameAll = item.value;
      } else if (item.key === "tag" && scope === "container") {
        if (item.value === undefined)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: serde tag requires a string value`
          );
        tag = item.value;
      } else if (item.key === "content" && scope === "container") {
        if (item.value === undefined)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: serde content requires a string value`
          );
        content = item.value;
      } else if (item.key === "untagged" && scope === "container") {
        untagged = true;
      } else if (item.key === "deny_unknown_fields" && scope === "container") {
        denyUnknownFields = true;
      } else if (item.key === "transparent" && scope === "container") {
        transparent = true;
      } else if (item.key === "default" && scope === "field") {
        if (item.value !== undefined)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: serde(default = "${item.value}") references a function that cannot be evaluated statically`
          );
        hasDefault = true;
      } else if (item.key === "skip" && scope === "field") {
        skip = true;
      } else if (item.key === "skip_serializing_if" && scope === "field") {
        skipSerializingIf = true;
      } else {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: unsupported serde ${scope} attribute '${item.key}'`
        );
      }
    }
  }
  if (content !== undefined && tag === undefined)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: serde content requires tag`
    );
  if (untagged && (tag !== undefined || content !== undefined))
    return eFail(
      "unevaluable-source",
      `${sourcePath}: serde untagged cannot be combined with tag/content`
    );
  return Result.succeed({
    ...(rename === undefined ? {} : { rename }),
    ...(renameAll === undefined ? {} : { renameAll }),
    ...(tag === undefined ? {} : { tag }),
    ...(content === undefined ? {} : { content }),
    untagged,
    denyUnknownFields,
    transparent,
    hasDefault,
    skip,
    skipSerializingIf,
    ...(repr === undefined ? {} : { repr }),
  });
};

const parseRustNumericLiteralText = (
  rawText: string,
  sign: "" | "-" | "+",
  sourcePath: string
): Result.Result<
  {
    readonly value: ConstantValue;
    readonly suffix: string | undefined;
  },
  ExtractErr
> => {
  let body = rawText;
  const isRadix =
    sStarts(body, "0x") ||
    sStarts(body, "0X") ||
    sStarts(body, "0b") ||
    sStarts(body, "0B") ||
    sStarts(body, "0o") ||
    sStarts(body, "0O");
  let suffix: string | undefined;
  let forceFloat = false;
  if (!isRadix) {
    for (const c of RUST_FLOAT_SUFFIXES) {
      if (sEnds(body, c)) {
        body = sSlice(body, 0, body.length - c.length);
        if (sEnds(body, "_")) body = sSlice(body, 0, body.length - 1);
        suffix = c;
        forceFloat = true;
        break;
      }
    }
  }
  if (!forceFloat) {
    for (const c of RUST_INT_SUFFIXES) {
      if (sEnds(body, c)) {
        body = sSlice(body, 0, body.length - c.length);
        if (sEnds(body, "_")) body = sSlice(body, 0, body.length - 1);
        suffix = c;
        break;
      }
    }
  }
  const combined = `${sign}${body}`;
  if (forceFloat || isDecimalLike(body)) {
    const dec = parseExactDecimalValue(combined);
    if (Result.isFailure(dec))
      return eFail("unevaluable-source", `${sourcePath}: ${dec.failure}`);
    return Result.succeed({
      value: { kind: "float", value: dec.success.value },
      suffix,
    });
  }
  const big = parseExactIntBigIntWith({
    rawInput: combined,
    allowLeadingZeroDecimal: false,
  });
  if (Result.isFailure(big))
    return eFail("unevaluable-source", `${sourcePath}: ${big.failure}`);
  return Result.succeed({
    value: { kind: "int", value: formatBigInt(big.success) },
    suffix,
  });
};

const evalRustIntExpr = (
  node: RustNode,
  sourcePath: string
): Result.Result<bigint, ExtractErr> => {
  if (node.type === "parenthesized_expression") {
    const inner = Arr.findFirst(node.namedChildren, (c) => !isTriviaNode(c));
    if (Option.isNone(inner))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: empty parenthesized expression`
      );
    return evalRustIntExpr(inner.value, sourcePath);
  }
  if (node.type === "integer_literal") {
    const parsed = parseRustNumericLiteralText(node.text, "", sourcePath);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
    if (parsed.success.value.kind !== "int")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: expected integer discriminant`
      );
    return Result.succeed(BigInt(parsed.success.value.value));
  }
  if (node.type === "unary_expression") {
    const op = node.children[0]?.text;
    const val =
      node.childForFieldName("value") ??
      node.childForFieldName("argument") ??
      node.namedChildren[0] ??
      null;
    if ((op === "-" || op === "+") && val !== null) {
      const inner = evalRustIntExpr(val, sourcePath);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed(op === "-" ? -inner.success : inner.success);
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: unsupported unary expression '${node.text}'`
    );
  }
  if (node.type === "type_cast_expression") {
    const valNode = node.childForFieldName("value");
    const typeNode = node.childForFieldName("type");
    if (valNode === null || typeNode === null)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: malformed cast expression`
      );
    const inner = evalRustIntExpr(valNode, sourcePath);
    if (Result.isFailure(inner)) return Result.fail(inner.failure);
    const target = typeNode.text;
    const casted = castBigIntToRustType(inner.success, target);
    if (Result.isFailure(casted))
      return eFail("unevaluable-source", `${sourcePath}: ${casted.failure}`);
    return Result.succeed(casted.success);
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: cannot statically evaluate Rust discriminant '${node.text}' (${node.type})`
  );
};

const evalRustConstExpr = (
  node: RustNode,
  sourcePath: string
): Result.Result<
  { readonly value: ConstantValue; readonly suffix: string | undefined },
  ExtractErr
> => {
  if (node.type === "parenthesized_expression") {
    const inner = Arr.findFirst(node.namedChildren, (c) => !isTriviaNode(c));
    if (Option.isNone(inner))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: empty parenthesized expression`
      );
    return evalRustConstExpr(inner.value, sourcePath);
  }
  if (node.type === "macro_invocation")
    return eFail(
      "unevaluable-source",
      `${sourcePath}: macro invocation '${node.text}' cannot be evaluated statically`
    );
  if (node.type === "boolean_literal")
    return Result.succeed({
      value: { kind: "bool", value: node.text === "true" },
      suffix: undefined,
    });
  if (node.type === "string_literal" || node.type === "raw_string_literal") {
    if (sStarts(node.text, "b")) {
      const bytes = decodeRustByteString(node.text);
      if (Result.isFailure(bytes))
        return eFail("unevaluable-source", `${sourcePath}: ${bytes.failure}`);
      return Result.succeed({
        value: { kind: "bytes", hex: bytesToHex(bytes.success) },
        suffix: undefined,
      });
    }
    const str = decodeRustStringLiteral(node.text);
    if (Result.isFailure(str))
      return eFail("unevaluable-source", `${sourcePath}: ${str.failure}`);
    return Result.succeed({
      value: { kind: "string", value: str.success },
      suffix: undefined,
    });
  }
  if (node.type === "integer_literal" || node.type === "float_literal")
    return parseRustNumericLiteralText(node.text, "", sourcePath);
  if (node.type === "unary_expression") {
    const op = node.children[0]?.text;
    const val =
      node.childForFieldName("value") ??
      node.childForFieldName("argument") ??
      node.namedChildren[0] ??
      null;
    if ((op === "-" || op === "+") && val !== null) {
      if (val.type === "integer_literal" || val.type === "float_literal")
        return parseRustNumericLiteralText(val.text, op, sourcePath);
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: computed expression '${node.text}' cannot be evaluated statically`
    );
  }
  if (node.type === "array_expression") {
    const bytes: Array<number> = [];
    for (const child of node.namedChildren) {
      if (isTriviaNode(child)) continue;
      if (child.type !== "integer_literal")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: non-literal element '${child.text}' in byte array`
        );
      const parsed = parseRustNumericLiteralText(child.text, "", sourcePath);
      if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
      if (parsed.success.value.kind !== "int")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: byte array element must be an integer`
        );
      const n = BigInt(parsed.success.value.value);
      if (n < 0n || n > 255n)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: byte array element ${formatBigInt(n)} out of u8 range`
        );
      bytes.push(Number(n));
      if (bytes.length > MAX_XLS_BYTES)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: byte array exceeds limit`
        );
    }
    return Result.succeed({
      value: { kind: "bytes", hex: bytesToHex(bytes) },
      suffix: undefined,
    });
  }
  if (node.type === "reference_expression") {
    const inner = node.childForFieldName("value");
    if (inner !== null && inner.type === "array_expression")
      return evalRustConstExpr(inner, sourcePath);
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: cannot statically evaluate Rust expression '${node.text}' (${node.type})`
  );
};

const parseRustConstTypeNode = (
  node: RustNode,
  sourcePath: string
): Result.Result<DeclaredTypeTag, ExtractErr> => {
  if (node.type === "primitive_type") {
    const name = node.text;
    const intInfo = RUST_INT_INFO.get(name);
    if (intInfo !== undefined)
      return Result.succeed({
        kind: "int",
        signed: intInfo.signed,
        width: intInfo.width,
        raw: name,
      });
    if (name === "f32" || name === "f64")
      return Result.succeed({
        kind: "float",
        width: name === "f32" ? 32 : 64,
        raw: name,
      });
    if (name === "bool") return Result.succeed({ kind: "bool", raw: name });
    return eFail(
      "unevaluable-source",
      `${sourcePath}: unsupported Rust const primitive type '${name}'`
    );
  }
  if (node.type === "reference_type") {
    const inner = node.childForFieldName("type");
    if (
      inner !== null &&
      inner.type === "primitive_type" &&
      inner.text === "str"
    )
      return Result.succeed({ kind: "string", raw: node.text });
    if (inner !== null && inner.type === "array_type") {
      const elem = inner.childForFieldName("element");
      const lenNode = inner.childForFieldName("length");
      if (
        elem !== null &&
        elem.type === "primitive_type" &&
        elem.text === "u8"
      ) {
        if (lenNode === null)
          return Result.succeed({ kind: "bytes", raw: node.text });
        const lenRes = evalRustIntExpr(lenNode, sourcePath);
        if (Result.isFailure(lenRes)) return Result.fail(lenRes.failure);
        return Result.succeed({
          kind: "bytes",
          length: Number(lenRes.success),
          raw: node.text,
        });
      }
    }
  }
  if (node.type === "array_type") {
    const elem = node.childForFieldName("element");
    const lenNode = node.childForFieldName("length");
    if (
      elem !== null &&
      elem.type === "primitive_type" &&
      elem.text === "u8" &&
      lenNode !== null
    ) {
      const lenRes = evalRustIntExpr(lenNode, sourcePath);
      if (Result.isFailure(lenRes)) return Result.fail(lenRes.failure);
      return Result.succeed({
        kind: "bytes",
        length: Number(lenRes.success),
        raw: node.text,
      });
    }
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: unsupported Rust const type '${node.text}'`
  );
};

interface RustTypeCtx {
  readonly structs: ReadonlyMap<string, RustNode>;
  readonly enums: ReadonlyMap<string, RustNode>;
  readonly visiting: Set<string>;
  readonly sourcePath: string;
}

const parseRustSchemaType = (
  node: RustNode,
  ctx: RustTypeCtx,
  depth: number
): Result.Result<
  { readonly type: SchemaType; readonly nullable: boolean },
  ExtractErr
> => {
  if (depth > MAX_XLS_DEPTH)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: type nesting depth exceeded`
    );
  if (node.type === "primitive_type") {
    const name = node.text;
    const intInfo = RUST_INT_INFO.get(name);
    if (intInfo !== undefined)
      return Result.succeed({
        type: { kind: "int", signed: intInfo.signed, width: intInfo.width },
        nullable: false,
      });
    if (name === "f32" || name === "f64")
      return Result.succeed({
        type: { kind: "float", width: name === "f32" ? 32 : 64 },
        nullable: false,
      });
    if (name === "bool")
      return Result.succeed({ type: { kind: "bool" }, nullable: false });
    if (name === "str")
      return Result.succeed({ type: { kind: "string" }, nullable: false });
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: unsupported Rust type '${name}'`
    );
  }
  if (node.type === "unit_type")
    return Result.succeed({ type: { kind: "null" }, nullable: false });
  if (node.type === "reference_type") {
    const inner = node.childForFieldName("type");
    if (inner === null)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: malformed reference type`
      );
    if (inner.type === "array_type") {
      const elem = inner.childForFieldName("element");
      const lenNode = inner.childForFieldName("length");
      if (
        elem !== null &&
        elem.type === "primitive_type" &&
        elem.text === "u8" &&
        lenNode === null
      )
        return Result.succeed({ type: { kind: "bytes" }, nullable: false });
    }
    return parseRustSchemaType(inner, ctx, depth + 1);
  }
  if (node.type === "array_type") {
    const elem = node.childForFieldName("element");
    const lenNode = node.childForFieldName("length");
    if (elem === null)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: malformed array type`
      );
    if (lenNode === null) {
      if (elem.type === "primitive_type" && elem.text === "u8")
        return Result.succeed({ type: { kind: "bytes" }, nullable: false });
      const elemRes = parseRustSchemaType(elem, ctx, depth + 1);
      if (Result.isFailure(elemRes)) return Result.fail(elemRes.failure);
      return Result.succeed({
        type: { kind: "array", element: elemRes.success.type },
        nullable: false,
      });
    }
    const lenRes = evalRustIntExpr(lenNode, ctx.sourcePath);
    if (Result.isFailure(lenRes)) return Result.fail(lenRes.failure);
    const lenNum = Number(lenRes.success);
    if (!Number.isSafeInteger(lenNum) || lenNum < 0)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: invalid array length`
      );
    if (elem.type === "primitive_type" && elem.text === "u8")
      return Result.succeed({
        type: { kind: "bytes", length: lenNum },
        nullable: false,
      });
    const elemRes = parseRustSchemaType(elem, ctx, depth + 1);
    if (Result.isFailure(elemRes)) return Result.fail(elemRes.failure);
    return Result.succeed({
      type: {
        kind: "fixed-array",
        element: elemRes.success.type,
        length: lenNum,
      },
      nullable: false,
    });
  }
  if (node.type === "tuple_type") {
    const elements: Array<SchemaType> = [];
    for (const child of node.namedChildren) {
      if (isTriviaNode(child)) continue;
      const el = parseRustSchemaType(child, ctx, depth + 1);
      if (Result.isFailure(el)) return Result.fail(el.failure);
      elements.push(el.success.type);
    }
    return Result.succeed({
      type: { kind: "tuple", elements },
      nullable: false,
    });
  }
  if (node.type === "generic_type") {
    const typeName = node.childForFieldName("type");
    const typeArgs = node.childForFieldName("type_arguments");
    if (typeName === null || typeArgs === null)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: malformed generic type`
      );
    let baseName = typeName.text;
    if (
      baseName === "std::option::Option" ||
      baseName === "core::option::Option"
    )
      baseName = "Option";
    else if (baseName === "std::vec::Vec" || baseName === "alloc::vec::Vec")
      baseName = "Vec";
    else if (
      baseName === "std::borrow::Cow" ||
      baseName === "alloc::borrow::Cow"
    )
      baseName = "Cow";
    else if (baseName === "std::boxed::Box" || baseName === "alloc::boxed::Box")
      baseName = "Box";
    else if (baseName === "std::sync::Arc" || baseName === "alloc::sync::Arc")
      baseName = "Arc";
    else if (baseName === "std::rc::Rc" || baseName === "alloc::rc::Rc")
      baseName = "Rc";
    else if (baseName === "std::collections::HashMap") baseName = "HashMap";
    else if (
      baseName === "std::collections::BTreeMap" ||
      baseName === "alloc::collections::BTreeMap"
    )
      baseName = "BTreeMap";
    const args = Arr.filter(
      typeArgs.namedChildren,
      (c) => !isTriviaNode(c) && c.type !== "lifetime"
    );
    if (baseName === "Option" && args.length === 1 && args[0] !== undefined) {
      const inner = parseRustSchemaType(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({ type: inner.success.type, nullable: true });
    }
    if (baseName === "Vec" && args.length === 1 && args[0] !== undefined) {
      if (args[0].type === "primitive_type" && args[0].text === "u8")
        return Result.succeed({ type: { kind: "bytes" }, nullable: false });
      const inner = parseRustSchemaType(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({
        type: { kind: "array", element: inner.success.type },
        nullable: false,
      });
    }
    if (baseName === "Cow" && args.length === 1 && args[0] !== undefined) {
      return parseRustSchemaType(args[0], ctx, depth + 1);
    }
    if (
      (baseName === "Box" || baseName === "Arc" || baseName === "Rc") &&
      args.length === 1 &&
      args[0] !== undefined
    ) {
      return parseRustSchemaType(args[0], ctx, depth + 1);
    }
    if (
      (baseName === "HashMap" || baseName === "BTreeMap") &&
      args.length === 2 &&
      args[0] !== undefined &&
      args[1] !== undefined
    ) {
      const k = parseRustSchemaType(args[0], ctx, depth + 1);
      if (Result.isFailure(k)) return Result.fail(k.failure);
      const v = parseRustSchemaType(args[1], ctx, depth + 1);
      if (Result.isFailure(v)) return Result.fail(v.failure);
      return Result.succeed({
        type: { kind: "map", key: k.success.type, value: v.success.type },
        nullable: false,
      });
    }
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: generic type '${node.text}' cannot be resolved statically`
    );
  }
  if (
    node.type === "type_identifier" ||
    node.type === "scoped_type_identifier"
  ) {
    const name = node.text;
    if (name === "String")
      return Result.succeed({ type: { kind: "string" }, nullable: false });
    if (name === "Bytes" || name === "bytes::Bytes")
      return Result.succeed({ type: { kind: "bytes" }, nullable: false });
    if (ctx.visiting.has(name))
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: recursive type cycle at '${name}'`
      );
    const localStruct = ctx.structs.get(name);
    if (localStruct !== undefined) {
      ctx.visiting.add(name);
      const res = extractRustStructNode(localStruct, name, ctx, depth + 1);
      ctx.visiting.delete(name);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({ type: res.success, nullable: false });
    }
    const localEnum = ctx.enums.get(name);
    if (localEnum !== undefined) {
      ctx.visiting.add(name);
      const res = extractRustEnumNode(localEnum, name, ctx, depth + 1);
      ctx.visiting.delete(name);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({
        type: {
          kind: "enum",
          name,
          tagging: res.success.tagging,
          variants: res.success.variants,
        },
        nullable: false,
      });
    }
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: unresolved Rust type reference '${name}'`
    );
  }
  return eFail(
    "unevaluable-source",
    `${ctx.sourcePath}: unsupported Rust schema type '${node.text}' (${node.type})`
  );
};

const extractRustStructNode = (
  structNode: RustNode,
  name: string,
  ctx: RustTypeCtx,
  depth: number
): Result.Result<SchemaType, ExtractErr> => {
  if (structNode.childForFieldName("type_parameters") !== null)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: generic struct '${name}' cannot be verified statically`
    );
  const attrs = parseRustAttrs(
    precedingAttrs(structNode),
    "container",
    ctx.sourcePath
  );
  if (Result.isFailure(attrs)) return Result.fail(attrs.failure);
  const renameAll = attrs.success.renameAll;
  const body = structNode.childForFieldName("body");
  if (body === null) {
    return Result.succeed({ kind: "object", name, fields: [] });
  }
  if (body.type === "ordered_field_declaration_list") {
    const elems: Array<SchemaType> = [];
    for (const child of body.namedChildren) {
      if (
        isTriviaNode(child) ||
        child.type === "attribute_item" ||
        child.type === "visibility_modifier"
      )
        continue;
      const t = parseRustSchemaType(child, ctx, depth + 1);
      if (Result.isFailure(t)) return Result.fail(t.failure);
      elems.push(t.success.type);
    }
    if (
      attrs.success.transparent &&
      elems.length === 1 &&
      elems[0] !== undefined
    )
      return Result.succeed(elems[0]);
    return Result.succeed({ kind: "tuple", elements: elems });
  }
  if (body.type !== "field_declaration_list")
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: unsupported struct body for '${name}'`
    );
  const fields: Array<SchemaField> = [];
  for (const child of body.namedChildren) {
    if (isTriviaNode(child) || child.type === "attribute_item") continue;
    if (child.type !== "field_declaration")
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: unsupported item '${child.type}' in struct '${name}'`
      );
    const fAttrs = parseRustAttrs(
      precedingAttrs(child),
      "field",
      ctx.sourcePath
    );
    if (Result.isFailure(fAttrs)) return Result.fail(fAttrs.failure);
    if (fAttrs.success.skip) continue;
    const fNameNode = child.childForFieldName("name");
    const fTypeNode = child.childForFieldName("type");
    if (fNameNode === null || fTypeNode === null)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: malformed field in struct '${name}'`
      );
    const sourceName = unrawRust(fNameNode.text);
    const wireName =
      fAttrs.success.rename ??
      (renameAll !== undefined
        ? applySerdeRenameAll(sourceName, renameAll)
        : sourceName);
    const fTypeRes = parseRustSchemaType(fTypeNode, ctx, depth + 1);
    if (Result.isFailure(fTypeRes)) return Result.fail(fTypeRes.failure);
    const optional =
      fAttrs.success.hasDefault || fAttrs.success.skipSerializingIf;
    fields.push({
      wireName,
      sourceName,
      type: fTypeRes.success.type,
      optional,
      nullable: fTypeRes.success.nullable,
      hasDefault: false,
    });
    if (fields.length > MAX_XLS_FIELDS)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: struct '${name}' exceeds field limit`
      );
  }
  if (
    attrs.success.transparent &&
    fields.length === 1 &&
    fields[0] !== undefined
  )
    return Result.succeed(fields[0].type);
  return Result.succeed({ kind: "object", name, fields });
};

const extractRustEnumNode = (
  enumNode: RustNode,
  name: string,
  ctx: RustTypeCtx,
  depth: number
): Result.Result<
  {
    readonly tagging: EnumTagging;
    readonly variants: ReadonlyArray<EnumVariant>;
    readonly duplicateNotes: ReadonlyArray<string>;
  },
  ExtractErr
> => {
  if (enumNode.childForFieldName("type_parameters") !== null)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: generic enum '${name}' cannot be verified statically`
    );
  const attrs = parseRustAttrs(
    precedingAttrs(enumNode),
    "container",
    ctx.sourcePath
  );
  if (Result.isFailure(attrs)) return Result.fail(attrs.failure);
  const body = enumNode.childForFieldName("body");
  if (body === null || body.type !== "enum_variant_list")
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: enum '${name}' missing variant list`
    );
  const hasPayloadVariant = Arr.some(
    body.namedChildren,
    (c) => c.type === "enum_variant" && c.childForFieldName("body") !== null
  );
  let tagging: EnumTagging = hasPayloadVariant
    ? { kind: "external" }
    : { kind: "unit" };
  if (attrs.success.untagged) tagging = { kind: "untagged" };
  else if (
    attrs.success.tag !== undefined &&
    attrs.success.content !== undefined
  )
    tagging = {
      kind: "adjacent",
      tag: attrs.success.tag,
      content: attrs.success.content,
    };
  else if (attrs.success.tag !== undefined)
    tagging = { kind: "internal", tag: attrs.success.tag };
  const renameAll = attrs.success.renameAll;
  const reprBounds =
    attrs.success.repr !== undefined
      ? RUST_INT_INFO.get(attrs.success.repr)
      : undefined;
  const variants: Array<EnumVariant> = [];
  const duplicateNotes: Array<string> = [];
  const seenNames = new Set<string>();
  const seenWire = new Set<string>();
  const seenDisc = new Set<string>();
  let nextDisc = 0n;
  let anyExplicitDisc = false;

  for (const child of body.namedChildren) {
    if (isTriviaNode(child) || child.type === "attribute_item") continue;
    if (child.type !== "enum_variant")
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: unexpected node '${child.type}' in enum '${name}'`
      );
    const vAttrs = parseRustAttrs(
      precedingAttrs(child),
      "variant",
      ctx.sourcePath
    );
    if (Result.isFailure(vAttrs)) return Result.fail(vAttrs.failure);
    const vNameNode = child.childForFieldName("name");
    if (vNameNode === null)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: enum variant missing name`
      );
    const sourceName = unrawRust(vNameNode.text);
    const wireKey =
      vAttrs.success.rename ??
      (renameAll !== undefined
        ? applySerdeRenameAll(sourceName, renameAll)
        : sourceName);
    if (seenNames.has(sourceName))
      duplicateNotes.push(`duplicate variant name '${sourceName}'`);
    seenNames.add(sourceName);
    if (seenWire.has(wireKey))
      duplicateNotes.push(`duplicate variant wire name '${wireKey}'`);
    seenWire.add(wireKey);

    const vBody = child.childForFieldName("body");
    const vVal = child.childForFieldName("value");
    if (vBody !== null) {
      if (vBody.type === "field_declaration_list") {
        const fields: Array<SchemaField> = [];
        for (const fc of vBody.namedChildren) {
          if (isTriviaNode(fc) || fc.type === "attribute_item") continue;
          if (fc.type !== "field_declaration")
            return eFail(
              "unevaluable-source",
              `${ctx.sourcePath}: unsupported node '${fc.type}' in variant '${sourceName}'`
            );
          const fAttrs = parseRustAttrs(
            precedingAttrs(fc),
            "field",
            ctx.sourcePath
          );
          if (Result.isFailure(fAttrs)) return Result.fail(fAttrs.failure);
          if (fAttrs.success.skip) continue;
          const fnNode = fc.childForFieldName("name");
          const ftNode = fc.childForFieldName("type");
          if (fnNode === null || ftNode === null)
            return eFail(
              "unevaluable-source",
              `${ctx.sourcePath}: malformed field in variant '${sourceName}'`
            );
          const fSource = unrawRust(fnNode.text);
          const fWire = fAttrs.success.rename ?? fSource;
          const ftRes = parseRustSchemaType(ftNode, ctx, depth + 1);
          if (Result.isFailure(ftRes)) return Result.fail(ftRes.failure);
          fields.push({
            wireName: fWire,
            sourceName: fSource,
            type: ftRes.success.type,
            optional:
              fAttrs.success.hasDefault || fAttrs.success.skipSerializingIf,
            nullable: ftRes.success.nullable,
            hasDefault: false,
          });
        }
        variants.push({
          sourceName,
          wireKey,
          valueKind: "payload",
          payloadKind: "struct",
          payload: { kind: "object", name: sourceName, fields },
        });
      } else if (vBody.type === "ordered_field_declaration_list") {
        const elems: Array<SchemaType> = [];
        for (const tc of vBody.namedChildren) {
          if (isTriviaNode(tc) || tc.type === "attribute_item") continue;
          const ttRes = parseRustSchemaType(tc, ctx, depth + 1);
          if (Result.isFailure(ttRes)) return Result.fail(ttRes.failure);
          elems.push(ttRes.success.type);
        }
        variants.push({
          sourceName,
          wireKey,
          valueKind: "payload",
          payloadKind: "tuple",
          payload:
            elems.length === 1 && elems[0] !== undefined
              ? elems[0]
              : { kind: "tuple", elements: elems },
        });
      }
      continue;
    }

    let disc = nextDisc;
    if (vVal !== null) {
      anyExplicitDisc = true;
      const evalRes = evalRustIntExpr(vVal, ctx.sourcePath);
      if (Result.isFailure(evalRes)) return Result.fail(evalRes.failure);
      disc = evalRes.success;
    }
    if (
      reprBounds !== undefined &&
      (disc < reprBounds.min || disc > reprBounds.max)
    )
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: discriminant ${formatBigInt(disc)} for '${sourceName}' overflows #[repr(${attrs.success.repr})]`
      );
    const discStr = formatBigInt(disc);
    if (seenDisc.has(discStr))
      duplicateNotes.push(
        `duplicate discriminant ${discStr} on variant '${sourceName}'`
      );
    seenDisc.add(discStr);
    nextDisc = disc + 1n;
    variants.push({
      sourceName,
      wireKey,
      valueKind:
        anyExplicitDisc || reprBounds !== undefined ? "int" : "wire-name",
      discriminant: discStr,
      payloadKind: "unit",
    });
    if (variants.length > MAX_XLS_VARIANTS)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: enum '${name}' exceeds variant limit`
      );
  }
  if (variants.length === 0)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: enum '${name}' has no variants`
    );
  const finalized = Arr.map(variants, (v) =>
    v.valueKind === "wire-name" && (anyExplicitDisc || reprBounds !== undefined)
      ? { ...v, valueKind: "int" as const }
      : v
  );
  return Result.succeed({ tagging, variants: finalized, duplicateNotes });
};

const extractRustItem = (
  source: string,
  sourcePath: string,
  selector: string,
  kind: CrossLanguageItemKind
): Result.Result<ExtractedItem, ExtractErr> => {
  if (rustParserInstance === undefined)
    return eFail(
      "parser-unavailable",
      `${sourcePath}: Rust tree-sitter parser is not initialized; call prepareCrossLanguageSchemaParser() first`
    );
  const segs: ReadonlyArray<string> = Str.split("::")(Str.trim(selector));
  if (
    segs.length === 0 ||
    Arr.some(segs, (s) => !/^[A-Za-z_][A-Za-z0-9_]*$/u.test(s))
  )
    return eFail(
      "unevaluable-source",
      `${sourcePath}: invalid Rust selector '${selector}'`
    );
  const tree: Tree | null = rustParserInstance.parse(source);
  if (tree === null)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: failed to parse Rust source`
    );
  try {
    if (tree.rootNode.hasError)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: Rust source contains syntax errors`
      );
    const consts = new Map<string, RustNode>();
    const enums = new Map<string, RustNode>();
    const structs = new Map<string, RustNode>();
    const reexports = new Set<string>();
    const duplicateDecls = new Set<string>();
    const cfgContainers = new Set<string>();
    const targetName = Arr.join(segs, "::");
    const lastSeg = segs[segs.length - 1] ?? "";

    const collect = (
      container: RustNode,
      modPath: ReadonlyArray<string>,
      hasCfg: boolean
    ): void => {
      for (const child of container.namedChildren) {
        if (isTriviaNode(child) || child.type === "attribute_item") continue;
        const attrs = precedingAttrs(child);
        const childHasCfg =
          hasCfg ||
          Arr.some(attrs, (a) => {
            const attrNode = Arr.findFirst(
              a.namedChildren,
              (c) => c.type === "attribute"
            );
            if (Option.isNone(attrNode)) return false;
            const head = Arr.findFirst(
              attrNode.value.namedChildren,
              (c) => !isTriviaNode(c)
            );
            return (
              Option.isSome(head) &&
              (head.value.text === "cfg" || head.value.text === "cfg_attr")
            );
          });
        if (child.type === "mod_item") {
          const mName = child.childForFieldName("name");
          const mBody = child.childForFieldName("body");
          if (mName !== null && mBody !== null) {
            collect(mBody, [...modPath, unrawRust(mName.text)], childHasCfg);
          }
          continue;
        }
        if (child.type === "use_declaration") {
          const isMatch = (n: RustNode): boolean => {
            if (n.type === "use_wildcard") return true;
            if (n.type === "use_as_clause") {
              const alias = n.childForFieldName("alias");
              return alias !== null && unrawRust(alias.text) === lastSeg;
            }
            if (
              n.type === "identifier" &&
              n.parent?.type !== "scoped_use_list" &&
              n.parent?.type !== "scoped_identifier"
            ) {
              return unrawRust(n.text) === lastSeg;
            }
            if (n.type === "scoped_identifier") {
              const name = n.childForFieldName("name");
              return name !== null && unrawRust(name.text) === lastSeg;
            }
            for (const c of n.namedChildren) {
              if (isMatch(c)) return true;
            }
            return false;
          };
          if (isMatch(child)) reexports.add(targetName);
          continue;
        }
        const nameNode = child.childForFieldName("name");
        if (nameNode === null) continue;
        const fq =
          modPath.length > 0
            ? `${Arr.join(modPath, "::")}::${unrawRust(nameNode.text)}`
            : unrawRust(nameNode.text);
        if (child.type === "const_item") {
          if (consts.has(fq)) duplicateDecls.add(fq);
          consts.set(fq, child);
          if (childHasCfg) cfgContainers.add(fq);
        } else if (child.type === "enum_item") {
          if (enums.has(fq)) duplicateDecls.add(fq);
          enums.set(fq, child);
          if (childHasCfg) cfgContainers.add(fq);
        } else if (child.type === "struct_item") {
          if (structs.has(fq)) duplicateDecls.add(fq);
          structs.set(fq, child);
          if (childHasCfg) cfgContainers.add(fq);
        }
      }
    };

    collect(tree.rootNode, [], false);

    if (duplicateDecls.has(targetName))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: ambiguous duplicate Rust declaration '${targetName}'`
      );
    if (cfgContainers.has(targetName))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: Rust item '${targetName}' is gated by #[cfg]/#[cfg_attr]`
      );

    if (kind === "constant") {
      const node = consts.get(targetName);
      if (node === undefined) {
        if (reexports.has(targetName))
          return eFail(
            "unevaluable-source",
            `${sourcePath}: Rust re-export '${targetName}' cannot be followed statically`
          );
        return eFail(
          "unevaluable-source",
          `${sourcePath}: Rust const '${targetName}' not found`
        );
      }
      const attrsRes = parseRustAttrs(
        precedingAttrs(node),
        "container",
        sourcePath
      );
      if (Result.isFailure(attrsRes)) return Result.fail(attrsRes.failure);
      const typeNode = node.childForFieldName("type");
      const valNode = node.childForFieldName("value");
      if (typeNode === null || valNode === null)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: malformed Rust const '${targetName}'`
        );
      const typeRes = parseRustConstTypeNode(typeNode, sourcePath);
      if (Result.isFailure(typeRes)) return Result.fail(typeRes.failure);
      const valRes = evalRustConstExpr(valNode, sourcePath);
      if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
      const dt = typeRes.success;
      const val = valRes.success.value;
      const suffix = valRes.success.suffix;
      if (dt.kind === "int") {
        if (val.kind !== "int")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' value kind '${val.kind}' disagrees with type '${dt.raw}'`
          );
        if (suffix !== undefined && suffix !== dt.raw)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' suffix '${suffix}' disagrees with type '${dt.raw}'`
          );
        const bounds = RUST_INT_BOUNDS.get(dt.raw);
        if (bounds !== undefined) {
          const big = BigInt(val.value);
          if (big < bounds[0] || big > bounds[1])
            return eFail(
              "unevaluable-source",
              `${sourcePath}: const '${targetName}' value ${val.value} out of range for ${dt.raw}`
            );
        }
      } else if (dt.kind === "float") {
        if (val.kind !== "float")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' value kind '${val.kind}' disagrees with type '${dt.raw}'`
          );
        if (suffix !== undefined && suffix !== dt.raw)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' suffix '${suffix}' disagrees with type '${dt.raw}'`
          );
        const checked =
          dt.width === 32
            ? validateExactF32Decimal(val.value)
            : validateExactFloatDecimal(val.value);
        if (Result.isFailure(checked))
          return eFail(
            "unevaluable-source",
            `${sourcePath}: ${checked.failure}`
          );
      } else if (dt.kind === "bool" && val.kind !== "bool") {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: const '${targetName}' value kind '${val.kind}' disagrees with type bool`
        );
      } else if (dt.kind === "string" && val.kind !== "string") {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: const '${targetName}' value kind '${val.kind}' disagrees with type ${dt.raw}`
        );
      } else if (dt.kind === "bytes") {
        if (val.kind !== "bytes")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' value kind '${val.kind}' disagrees with type ${dt.raw}`
          );
        if (dt.length !== undefined && val.hex.length / 2 !== dt.length)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: const '${targetName}' byte length ${String(val.hex.length / 2)} does not match ${dt.raw}`
          );
      }
      return Result.succeed({
        kind: "constant",
        value: val,
        declaredType: dt,
        declId: `${targetName}@${String(node.startIndex)}`,
      });
    }

    const ctx: RustTypeCtx = {
      structs,
      enums,
      visiting: new Set([targetName]),
      sourcePath,
    };

    if (kind === "enum") {
      const node = enums.get(targetName);
      if (node === undefined) {
        if (reexports.has(targetName))
          return eFail(
            "unevaluable-source",
            `${sourcePath}: Rust re-export '${targetName}' cannot be followed statically`
          );
        return eFail(
          "unevaluable-source",
          `${sourcePath}: Rust enum '${targetName}' not found`
        );
      }
      const res = extractRustEnumNode(node, targetName, ctx, 0);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({
        kind: "enum",
        tagging: res.success.tagging,
        variants: res.success.variants,
        duplicateNotes: res.success.duplicateNotes,
        declId: `${targetName}@${String(node.startIndex)}`,
      });
    }

    const node = structs.get(targetName);
    if (node === undefined) {
      if (enums.has(targetName)) {
        const enumNode = enums.get(targetName);
        if (enumNode !== undefined) {
          const res = extractRustEnumNode(enumNode, targetName, ctx, 0);
          if (Result.isFailure(res)) return Result.fail(res.failure);
          return Result.succeed({
            kind: "schema",
            schema: {
              kind: "enum",
              name: targetName,
              tagging: res.success.tagging,
              variants: res.success.variants,
            },
            declId: `${targetName}@${String(enumNode.startIndex)}`,
          });
        }
      }
      if (reexports.has(targetName))
        return eFail(
          "unevaluable-source",
          `${sourcePath}: Rust re-export '${targetName}' cannot be followed statically`
        );
      return eFail(
        "unevaluable-source",
        `${sourcePath}: Rust struct '${targetName}' not found`
      );
    }
    const res = extractRustStructNode(node, targetName, ctx, 0);
    if (Result.isFailure(res)) return Result.fail(res.failure);
    return Result.succeed({
      kind: "schema",
      schema: res.success,
      declId: `${targetName}@${String(node.startIndex)}`,
    });
  } finally {
    tree.delete();
  }
};

const TS_PARSER_OPTIONS: ParserOptions = {
  sourceType: "module",
  plugins: ["typescript", "jsx"] as Array<ParserPlugin>,
  allowReturnOutsideFunction: false,
  errorRecovery: false,
};

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const unwrapTsExpr = (raw: unknown): unknown => {
  let cur = raw;
  let guard = 0;
  while (isRec(cur) && guard < 32) {
    guard += 1;
    const t = cur["type"];
    if (t === "ParenthesizedExpression" || t === "TSSatisfiesExpression") {
      cur = cur["expression"];
      continue;
    }
    if (t === "TSAsExpression") {
      const ta = cur["typeAnnotation"];
      if (
        isRec(ta) &&
        ta["type"] === "TSTypeReference" &&
        isRec(ta["typeName"]) &&
        ta["typeName"]["type"] === "Identifier" &&
        ta["typeName"]["name"] === "const"
      ) {
        cur = cur["expression"];
        continue;
      }
      break;
    }
    if (
      t === "CallExpression" &&
      isRec(cur["callee"]) &&
      cur["callee"]["type"] === "MemberExpression" &&
      cur["callee"]["computed"] === false &&
      isRec(cur["callee"]["object"]) &&
      cur["callee"]["object"]["type"] === "Identifier" &&
      cur["callee"]["object"]["name"] === "Object" &&
      isRec(cur["callee"]["property"]) &&
      cur["callee"]["property"]["type"] === "Identifier" &&
      cur["callee"]["property"]["name"] === "freeze" &&
      Arr.isArray(cur["arguments"]) &&
      cur["arguments"].length === 1
    ) {
      cur = cur["arguments"][0];
      continue;
    }
    break;
  }
  return cur;
};

interface TsScopeCtx {
  readonly sourcePath: string;
  readonly schemaNamespaces: ReadonlySet<string>;
  readonly schemaNamed: ReadonlyMap<string, string>;
  readonly typeDecls: ReadonlyMap<string, Record<string, unknown>>;
  readonly constDecls: ReadonlyMap<string, Record<string, unknown>>;
  readonly enumDecls: ReadonlyMap<string, Record<string, unknown>>;
  readonly visiting: Set<string>;
}

const getEffectSchemaMethod = (
  callee: unknown,
  ctx: TsScopeCtx
): string | undefined => {
  if (!isRec(callee)) return undefined;
  if (callee["type"] === "Identifier" && typeof callee["name"] === "string") {
    return ctx.schemaNamed.get(callee["name"]);
  }
  if (
    callee["type"] === "MemberExpression" &&
    callee["computed"] === false &&
    isRec(callee["object"]) &&
    callee["object"]["type"] === "Identifier" &&
    typeof callee["object"]["name"] === "string" &&
    ctx.schemaNamespaces.has(callee["object"]["name"]) &&
    isRec(callee["property"]) &&
    callee["property"]["type"] === "Identifier" &&
    typeof callee["property"]["name"] === "string"
  ) {
    return callee["property"]["name"];
  }
  return undefined;
};

const parseTsLiteralConst = (
  raw: unknown,
  sourcePath: string
): Result.Result<
  { readonly value: ConstantValue; readonly declaredType: DeclaredTypeTag },
  ExtractErr
> => {
  const node = unwrapTsExpr(raw);
  if (!isRec(node))
    return eFail("unevaluable-source", `${sourcePath}: invalid TS expression`);
  const t = node["type"];
  if (t === "NullLiteral")
    return Result.succeed({
      value: { kind: "null" },
      declaredType: { kind: "null", raw: "null" },
    });
  if (t === "BooleanLiteral" && typeof node["value"] === "boolean")
    return Result.succeed({
      value: { kind: "bool", value: node["value"] },
      declaredType: { kind: "bool", raw: "boolean" },
    });
  if (t === "StringLiteral" && typeof node["value"] === "string") {
    const checked = validateDecodedString(node["value"]);
    if (Result.isFailure(checked))
      return eFail("unevaluable-source", `${sourcePath}: ${checked.failure}`);
    return Result.succeed({
      value: { kind: "string", value: checked.success },
      declaredType: { kind: "string", raw: "string" },
    });
  }
  if (t === "TemplateLiteral") {
    const exprs = node["expressions"];
    const quasis = node["quasis"];
    if (
      Arr.isArray(exprs) &&
      exprs.length === 0 &&
      Arr.isArray(quasis) &&
      quasis.length === 1 &&
      isRec(quasis[0]) &&
      isRec(quasis[0]["value"]) &&
      typeof quasis[0]["value"]["cooked"] === "string"
    ) {
      const checked = validateDecodedString(quasis[0]["value"]["cooked"]);
      if (Result.isFailure(checked))
        return eFail("unevaluable-source", `${sourcePath}: ${checked.failure}`);
      return Result.succeed({
        value: { kind: "string", value: checked.success },
        declaredType: { kind: "string", raw: "string" },
      });
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: interpolated template literal cannot be evaluated statically`
    );
  }
  if (t === "BigIntLiteral") {
    const extra = isRec(node["extra"]) ? node["extra"] : undefined;
    let rawBig: string | undefined;
    if (typeof node["value"] === "bigint") rawBig = node["value"].toString(10);
    else if (typeof node["value"] === "string") rawBig = node["value"];
    else if (typeof extra?.["raw"] === "string")
      rawBig = Str.replace(/n$/u, "")(extra["raw"]);
    if (rawBig === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: invalid TS bigint literal`
      );
    const big = parseExactIntBigIntWith({
      rawInput: rawBig,
      allowLeadingZeroDecimal: false,
    });
    if (Result.isFailure(big))
      return eFail("unevaluable-source", `${sourcePath}: ${big.failure}`);
    return Result.succeed({
      value: { kind: "int", value: formatBigInt(big.success) },
      declaredType: { kind: "int", signed: true, width: "any", raw: "bigint" },
    });
  }
  if (t === "NumericLiteral") {
    const extra = isRec(node["extra"]) ? node["extra"] : undefined;
    let rawNum: string | undefined;
    if (typeof extra?.["raw"] === "string") rawNum = extra["raw"];
    else if (typeof node["value"] === "number") rawNum = String(node["value"]);
    if (rawNum === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: invalid TS numeric literal`
      );
    if (isDecimalLike(rawNum)) {
      const dec = parseExactDecimalValue(rawNum);
      if (Result.isFailure(dec))
        return eFail("unevaluable-source", `${sourcePath}: ${dec.failure}`);
      const checked = validateExactFloatDecimal(dec.success.value);
      if (Result.isFailure(checked))
        return eFail("unevaluable-source", `${sourcePath}: ${checked.failure}`);
      return Result.succeed({
        value: { kind: "float", value: dec.success.value },
        declaredType: { kind: "float", width: 64, raw: "number" },
      });
    }
    const big = parseExactIntBigIntWith({
      rawInput: rawNum,
      allowLeadingZeroDecimal: false,
    });
    if (Result.isFailure(big))
      return eFail("unevaluable-source", `${sourcePath}: ${big.failure}`);
    return Result.succeed({
      value: { kind: "int", value: formatBigInt(big.success) },
      declaredType: { kind: "number", raw: "number" },
    });
  }
  if (
    t === "UnaryExpression" &&
    (node["operator"] === "-" || node["operator"] === "+") &&
    node["prefix"] === true
  ) {
    const arg = unwrapTsExpr(node["argument"]);
    if (!isRec(arg))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: invalid TS unary operand`
      );
    const sign = node["operator"] === "-" ? "-" : "";
    if (arg["type"] === "BigIntLiteral") {
      if (node["operator"] === "+")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: unary '+' invalid on bigint`
        );
      const extra = isRec(arg["extra"]) ? arg["extra"] : undefined;
      let rawBig: string | undefined;
      if (typeof arg["value"] === "bigint") rawBig = arg["value"].toString(10);
      else if (typeof extra?.["raw"] === "string")
        rawBig = Str.replace(/n$/u, "")(extra["raw"]);
      if (rawBig === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: invalid TS bigint literal`
        );
      const big = parseExactIntBigIntWith({
        rawInput: `${sign}${rawBig}`,
        allowLeadingZeroDecimal: false,
      });
      if (Result.isFailure(big))
        return eFail("unevaluable-source", `${sourcePath}: ${big.failure}`);
      return Result.succeed({
        value: { kind: "int", value: formatBigInt(big.success) },
        declaredType: {
          kind: "int",
          signed: true,
          width: "any",
          raw: "bigint",
        },
      });
    }
    if (arg["type"] === "NumericLiteral") {
      const extra = isRec(arg["extra"]) ? arg["extra"] : undefined;
      let rawNum: string | undefined;
      if (typeof extra?.["raw"] === "string") rawNum = extra["raw"];
      else if (typeof arg["value"] === "number") rawNum = String(arg["value"]);
      if (rawNum === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: invalid TS numeric literal`
        );
      if (isDecimalLike(rawNum)) {
        const dec = parseExactDecimalValue(`${sign}${rawNum}`);
        if (Result.isFailure(dec))
          return eFail("unevaluable-source", `${sourcePath}: ${dec.failure}`);
        const checked = validateExactFloatDecimal(dec.success.value);
        if (Result.isFailure(checked))
          return eFail(
            "unevaluable-source",
            `${sourcePath}: ${checked.failure}`
          );
        return Result.succeed({
          value: { kind: "float", value: dec.success.value },
          declaredType: { kind: "float", width: 64, raw: "number" },
        });
      }
      const big = parseExactIntBigIntWith({
        rawInput: `${sign}${rawNum}`,
        allowLeadingZeroDecimal: false,
      });
      if (Result.isFailure(big))
        return eFail("unevaluable-source", `${sourcePath}: ${big.failure}`);
      return Result.succeed({
        value: { kind: "int", value: formatBigInt(big.success) },
        declaredType: { kind: "number", raw: "number" },
      });
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: computed unary TS expression cannot be evaluated statically`
    );
  }
  if (
    t === "NewExpression" &&
    isRec(node["callee"]) &&
    node["callee"]["type"] === "Identifier" &&
    node["callee"]["name"] === "Uint8Array" &&
    Arr.isArray(node["arguments"]) &&
    node["arguments"].length === 1
  ) {
    return parseTsByteArrayExpr(node["arguments"][0], sourcePath);
  }
  if (
    t === "CallExpression" &&
    isRec(node["callee"]) &&
    node["callee"]["type"] === "MemberExpression" &&
    node["callee"]["computed"] === false &&
    isRec(node["callee"]["object"]) &&
    node["callee"]["object"]["type"] === "Identifier" &&
    node["callee"]["object"]["name"] === "Uint8Array" &&
    isRec(node["callee"]["property"]) &&
    node["callee"]["property"]["type"] === "Identifier" &&
    node["callee"]["property"]["name"] === "from" &&
    Arr.isArray(node["arguments"]) &&
    node["arguments"].length === 1
  ) {
    return parseTsByteArrayExpr(node["arguments"][0], sourcePath);
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: unsupported TS constant expression '${String(t)}'`
  );
};

const parseTsByteArrayExpr = (
  raw: unknown,
  sourcePath: string
): Result.Result<
  { readonly value: ConstantValue; readonly declaredType: DeclaredTypeTag },
  ExtractErr
> => {
  const arr = unwrapTsExpr(raw);
  if (
    !isRec(arr) ||
    arr["type"] !== "ArrayExpression" ||
    !Arr.isArray(arr["elements"])
  )
    return eFail(
      "unevaluable-source",
      `${sourcePath}: Uint8Array initializer must be an array literal of byte values`
    );
  const bytes: Array<number> = [];
  for (const el of arr["elements"]) {
    const parsed = parseTsLiteralConst(el, sourcePath);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
    if (parsed.success.value.kind !== "int")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: byte element must be an integer`
      );
    const big = BigInt(parsed.success.value.value);
    if (big < 0n || big > 255n)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: byte element ${formatBigInt(big)} out of 0..255 range`
      );
    bytes.push(Number(big));
    if (bytes.length > MAX_XLS_BYTES)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: byte literal exceeds limit`
      );
  }
  return Result.succeed({
    value: { kind: "bytes", hex: bytesToHex(bytes) },
    declaredType: { kind: "bytes", length: bytes.length, raw: "Uint8Array" },
  });
};

const parseTsTypeAnnotation = (
  raw: unknown,
  ctx: TsScopeCtx,
  depth: number
): Result.Result<
  {
    readonly type: SchemaType;
    readonly nullable: boolean;
    readonly optional: boolean;
  },
  ExtractErr
> => {
  if (depth > MAX_XLS_DEPTH)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: TS type nesting depth exceeded`
    );
  if (!isRec(raw))
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: invalid TS type node`
    );
  const t = raw["type"];
  if (t === "TSParenthesizedType")
    return parseTsTypeAnnotation(raw["typeAnnotation"], ctx, depth + 1);
  if (t === "TSStringKeyword")
    return Result.succeed({
      type: { kind: "string" },
      nullable: false,
      optional: false,
    });
  if (t === "TSBooleanKeyword")
    return Result.succeed({
      type: { kind: "bool" },
      nullable: false,
      optional: false,
    });
  if (t === "TSNumberKeyword")
    return Result.succeed({
      type: { kind: "number" },
      nullable: false,
      optional: false,
    });
  if (t === "TSBigIntKeyword")
    return Result.succeed({
      type: { kind: "int", signed: true, width: "any" },
      nullable: false,
      optional: false,
    });
  if (t === "TSNullKeyword")
    return Result.succeed({
      type: { kind: "null" },
      nullable: true,
      optional: false,
    });
  if (t === "TSUndefinedKeyword")
    return Result.succeed({
      type: { kind: "null" },
      nullable: false,
      optional: true,
    });
  if (t === "TSLiteralType") {
    const lit = parseTsLiteralConst(raw["literal"], ctx.sourcePath);
    if (Result.isFailure(lit)) return Result.fail(lit.failure);
    return Result.succeed({
      type: { kind: "literal", value: lit.success.value },
      nullable: lit.success.value.kind === "null",
      optional: false,
    });
  }
  if (t === "TSArrayType") {
    const el = parseTsTypeAnnotation(raw["elementType"], ctx, depth + 1);
    if (Result.isFailure(el)) return Result.fail(el.failure);
    return Result.succeed({
      type: { kind: "array", element: el.success.type },
      nullable: false,
      optional: false,
    });
  }
  if (t === "TSTupleType" && Arr.isArray(raw["elementTypes"])) {
    const elems: Array<SchemaType> = [];
    for (const et of raw["elementTypes"]) {
      const node =
        isRec(et) && et["type"] === "TSNamedTupleMember"
          ? et["elementType"]
          : et;
      const el = parseTsTypeAnnotation(node, ctx, depth + 1);
      if (Result.isFailure(el)) return Result.fail(el.failure);
      elems.push(el.success.type);
    }
    return Result.succeed({
      type: { kind: "tuple", elements: elems },
      nullable: false,
      optional: false,
    });
  }
  if (t === "TSTypeLiteral" && Arr.isArray(raw["members"])) {
    const fields: Array<SchemaField> = [];
    for (const m of raw["members"]) {
      if (!isRec(m) || m["type"] !== "TSPropertySignature")
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: unsupported TS object type member '${String(isRec(m) ? m["type"] : m)}'`
        );
      if (m["computed"] === true)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: computed TS property key unsupported`
        );
      const k = propKeyName(m["key"]);
      if (k === undefined)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: invalid TS property key`
        );
      const ta = isRec(m["typeAnnotation"])
        ? m["typeAnnotation"]["typeAnnotation"]
        : undefined;
      const ft = parseTsTypeAnnotation(ta, ctx, depth + 1);
      if (Result.isFailure(ft)) return Result.fail(ft.failure);
      fields.push({
        wireName: k,
        sourceName: k,
        type: ft.success.type,
        optional: m["optional"] === true || ft.success.optional,
        nullable: ft.success.nullable,
        hasDefault: false,
      });
    }
    return Result.succeed({
      type: { kind: "object", fields },
      nullable: false,
      optional: false,
    });
  }
  if (t === "TSUnionType" && Arr.isArray(raw["types"])) {
    let nullable = false;
    let optional = false;
    const members: Array<SchemaType> = [];
    for (const m of raw["types"]) {
      if (isRec(m) && m["type"] === "TSNullKeyword") {
        nullable = true;
        continue;
      }
      if (isRec(m) && m["type"] === "TSUndefinedKeyword") {
        optional = true;
        continue;
      }
      const mr = parseTsTypeAnnotation(m, ctx, depth + 1);
      if (Result.isFailure(mr)) return Result.fail(mr.failure);
      if (mr.success.nullable) nullable = true;
      if (mr.success.optional) optional = true;
      members.push(mr.success.type);
    }
    if (members.length === 1 && members[0] !== undefined)
      return Result.succeed({ type: members[0], nullable, optional });
    if (members.length === 0)
      return Result.succeed({
        type: { kind: "null" },
        nullable: true,
        optional,
      });
    return Result.succeed({
      type: { kind: "union", members },
      nullable,
      optional,
    });
  }
  if (t === "TSTypeReference") {
    const tn = raw["typeName"];
    if (
      !isRec(tn) ||
      tn["type"] !== "Identifier" ||
      typeof tn["name"] !== "string"
    )
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: unsupported TS type reference`
      );
    const name = tn["name"];
    const tParams =
      isRec(raw["typeParameters"]) &&
      Arr.isArray(raw["typeParameters"]["params"])
        ? raw["typeParameters"]["params"]
        : [];
    if (name === "Uint8Array" && tParams.length === 0)
      return Result.succeed({
        type: { kind: "bytes" },
        nullable: false,
        optional: false,
      });
    if (
      (name === "Array" || name === "ReadonlyArray") &&
      tParams.length === 1
    ) {
      const el = parseTsTypeAnnotation(tParams[0], ctx, depth + 1);
      if (Result.isFailure(el)) return Result.fail(el.failure);
      return Result.succeed({
        type: { kind: "array", element: el.success.type },
        nullable: false,
        optional: false,
      });
    }
    if (name === "Record" && tParams.length === 2) {
      const k = parseTsTypeAnnotation(tParams[0], ctx, depth + 1);
      if (Result.isFailure(k)) return Result.fail(k.failure);
      const v = parseTsTypeAnnotation(tParams[1], ctx, depth + 1);
      if (Result.isFailure(v)) return Result.fail(v.failure);
      return Result.succeed({
        type: { kind: "map", key: k.success.type, value: v.success.type },
        nullable: false,
        optional: false,
      });
    }
    if (name === "Readonly" && tParams.length === 1)
      return parseTsTypeAnnotation(tParams[0], ctx, depth + 1);
    if (tParams.length > 0)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: generic TS type '${name}<...>' cannot be verified statically`
      );
    if (ctx.visiting.has(name))
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: recursive TS type cycle at '${name}'`
      );
    const localType = ctx.typeDecls.get(name);
    if (localType !== undefined) {
      ctx.visiting.add(name);
      const res = extractTsTypeDeclAsSchema(localType, name, ctx, depth + 1);
      ctx.visiting.delete(name);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({
        type: res.success,
        nullable: false,
        optional: false,
      });
    }
    const localEnum = ctx.enumDecls.get(name);
    if (localEnum !== undefined) {
      const res = parseTsEnumDecl(localEnum, name, ctx.sourcePath);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({
        type: {
          kind: "enum",
          name,
          tagging: res.success.tagging,
          variants: res.success.variants,
        },
        nullable: false,
        optional: false,
      });
    }
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: unresolved TS type reference '${name}'`
    );
  }
  return eFail(
    "unevaluable-source",
    `${ctx.sourcePath}: unsupported TS type construct '${String(t)}'`
  );
};

const propKeyName = (keyNode: unknown): string | undefined => {
  if (!isRec(keyNode)) return undefined;
  if (keyNode["type"] === "Identifier" && typeof keyNode["name"] === "string")
    return keyNode["name"];
  if (
    keyNode["type"] === "StringLiteral" &&
    typeof keyNode["value"] === "string"
  )
    return keyNode["value"];
  return undefined;
};

const parseEffectSchemaExpr = (
  raw: unknown,
  ctx: TsScopeCtx,
  depth: number
): Result.Result<
  {
    readonly type: SchemaType;
    readonly optional: boolean;
    readonly nullable: boolean;
    readonly hasDefault: boolean;
    readonly defaultValue?: ConstantValue;
  },
  ExtractErr
> => {
  if (depth > MAX_XLS_DEPTH)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: Effect Schema nesting depth exceeded`
    );
  const node = unwrapTsExpr(raw);
  if (!isRec(node))
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: invalid Effect Schema expression`
    );
  if (node["type"] === "Identifier" && typeof node["name"] === "string") {
    const localConst = ctx.constDecls.get(node["name"]);
    if (localConst !== undefined && !ctx.visiting.has(node["name"])) {
      ctx.visiting.add(node["name"]);
      const res = parseEffectSchemaExpr(localConst["init"], ctx, depth + 1);
      ctx.visiting.delete(node["name"]);
      return res;
    }
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: unresolved Effect Schema identifier '${node["name"]}'`
    );
  }
  if (node["type"] === "MemberExpression" && node["computed"] === false) {
    const method = getEffectSchemaMethod(node, ctx);
    if (method === "String")
      return Result.succeed({
        type: { kind: "string" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    if (method === "Number")
      return Result.succeed({
        type: { kind: "number" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    if (method === "Int")
      return Result.succeed({
        type: { kind: "int", signed: true, width: "any" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    if (method === "BigInt" || method === "BigIntFromSelf")
      return Result.succeed({
        type: { kind: "int", signed: true, width: "any" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    if (method === "Boolean")
      return Result.succeed({
        type: { kind: "bool" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    if (method === "Null")
      return Result.succeed({
        type: { kind: "null" },
        optional: false,
        nullable: true,
        hasDefault: false,
      });
    if (method === "Uint8Array" || method === "Uint8ArrayFromSelf")
      return Result.succeed({
        type: { kind: "bytes" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
  }
  if (node["type"] === "CallExpression") {
    const callee = node["callee"];
    const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
    const method = getEffectSchemaMethod(callee, ctx);
    if (method === "optional" || method === "optionalKey") {
      if (args.length !== 1)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.${method} expects 1 argument`
        );
      const inner = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({ ...inner.success, optional: true });
    }
    if (method === "NullOr") {
      if (args.length !== 1)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.NullOr expects 1 argument`
        );
      const inner = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({ ...inner.success, nullable: true });
    }
    if (method === "NullishOr") {
      if (args.length !== 1)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.NullishOr expects 1 argument`
        );
      const inner = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({
        ...inner.success,
        nullable: true,
        optional: true,
      });
    }
    if (method === "UndefinedOr") {
      if (args.length !== 1)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.UndefinedOr expects 1 argument`
        );
      const inner = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      return Result.succeed({ ...inner.success, optional: true });
    }
    if (method === "withDecodingDefault" || method === "optionalWith") {
      if (args.length !== 2)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.${method} expects 2 arguments`
        );
      const inner = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(inner)) return Result.fail(inner.failure);
      const optNode = args[1];
      let defaultVal: ConstantValue | undefined;
      if (
        isRec(optNode) &&
        optNode["type"] === "ObjectExpression" &&
        Arr.isArray(optNode["properties"])
      ) {
        for (const p of optNode["properties"]) {
          if (
            isRec(p) &&
            p["type"] === "ObjectProperty" &&
            propKeyName(p["key"]) === "default"
          ) {
            const valNode = p["value"];
            if (
              isRec(valNode) &&
              (valNode["type"] === "ArrowFunctionExpression" ||
                valNode["type"] === "FunctionExpression")
            ) {
              if (valNode["expression"] !== true)
                return eFail(
                  "unevaluable-source",
                  `${ctx.sourcePath}: non-literal default function cannot be evaluated statically`
                );
              const lit = parseTsLiteralConst(valNode["body"], ctx.sourcePath);
              if (Result.isFailure(lit)) return Result.fail(lit.failure);
              defaultVal = lit.success.value;
            } else {
              const lit = parseTsLiteralConst(valNode, ctx.sourcePath);
              if (Result.isFailure(lit)) return Result.fail(lit.failure);
              defaultVal = lit.success.value;
            }
          }
        }
      }
      if (defaultVal === undefined)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.${method} default value cannot be evaluated statically`
        );
      return Result.succeed({
        ...inner.success,
        optional: true,
        hasDefault: true,
        defaultValue: defaultVal,
      });
    }
    if (method === "Literal") {
      if (args.length === 0)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.Literal requires at least 1 argument`
        );
      const members: Array<SchemaType> = [];
      for (const a of args) {
        const lit = parseTsLiteralConst(a, ctx.sourcePath);
        if (Result.isFailure(lit)) return Result.fail(lit.failure);
        members.push({ kind: "literal", value: lit.success.value });
      }
      return Result.succeed({
        type:
          members.length === 1 && members[0] !== undefined
            ? members[0]
            : { kind: "union", members },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (method === "Literals") {
      if (
        args.length !== 1 ||
        !isRec(args[0]) ||
        args[0]["type"] !== "ArrayExpression" ||
        !Arr.isArray(args[0]["elements"])
      )
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.Literals expects an array literal`
        );
      const members: Array<SchemaType> = [];
      for (const a of args[0]["elements"]) {
        const lit = parseTsLiteralConst(a, ctx.sourcePath);
        if (Result.isFailure(lit)) return Result.fail(lit.failure);
        members.push({ kind: "literal", value: lit.success.value });
      }
      return Result.succeed({
        type:
          members.length === 1 && members[0] !== undefined
            ? members[0]
            : { kind: "union", members },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (method === "Array") {
      if (args.length !== 1)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.Array expects 1 argument`
        );
      const el = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(el)) return Result.fail(el.failure);
      return Result.succeed({
        type: { kind: "array", element: el.success.type },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (method === "Tuple") {
      const argArr =
        args.length === 1 &&
        isRec(args[0]) &&
        args[0]["type"] === "ArrayExpression" &&
        Arr.isArray(args[0]["elements"])
          ? args[0]["elements"]
          : args;
      const elems: Array<SchemaType> = [];
      for (const a of argArr) {
        const el = parseEffectSchemaExpr(a, ctx, depth + 1);
        if (Result.isFailure(el)) return Result.fail(el.failure);
        elems.push(el.success.type);
      }
      return Result.succeed({
        type: { kind: "tuple", elements: elems },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (method === "Record") {
      if (args.length !== 2)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.Record expects 2 arguments`
        );
      const k = parseEffectSchemaExpr(args[0], ctx, depth + 1);
      if (Result.isFailure(k)) return Result.fail(k.failure);
      const v = parseEffectSchemaExpr(args[1], ctx, depth + 1);
      if (Result.isFailure(v)) return Result.fail(v.failure);
      return Result.succeed({
        type: { kind: "map", key: k.success.type, value: v.success.type },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (method === "Union") {
      const argArr =
        args.length === 1 &&
        isRec(args[0]) &&
        args[0]["type"] === "ArrayExpression" &&
        Arr.isArray(args[0]["elements"])
          ? args[0]["elements"]
          : args;
      const members: Array<SchemaType> = [];
      let nullable = false;
      let optional = false;
      for (const a of argArr) {
        const m = parseEffectSchemaExpr(a, ctx, depth + 1);
        if (Result.isFailure(m)) return Result.fail(m.failure);
        if (m.success.type.kind === "null") {
          if (m.success.nullable) nullable = true;
          if (m.success.optional) optional = true;
          continue;
        }
        members.push(m.success.type);
      }
      return Result.succeed({
        type:
          members.length === 1 && members[0] !== undefined
            ? members[0]
            : { kind: "union", members },
        optional,
        nullable,
        hasDefault: false,
      });
    }
    if (method === "Struct" || method === "TaggedStruct") {
      const fields: Array<SchemaField> = [];
      let fieldObj: unknown;
      if (method === "TaggedStruct") {
        if (args.length !== 2)
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: S.TaggedStruct expects 2 arguments`
          );
        const tagLit = parseTsLiteralConst(args[0], ctx.sourcePath);
        if (Result.isFailure(tagLit)) return Result.fail(tagLit.failure);
        fields.push({
          wireName: "_tag",
          sourceName: "_tag",
          type: { kind: "literal", value: tagLit.success.value },
          optional: false,
          nullable: false,
          hasDefault: false,
        });
        fieldObj = args[1];
      } else {
        if (args.length !== 1)
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: S.Struct expects 1 argument`
          );
        fieldObj = args[0];
      }
      const obj = unwrapTsExpr(fieldObj);
      if (
        !isRec(obj) ||
        obj["type"] !== "ObjectExpression" ||
        !Arr.isArray(obj["properties"])
      )
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: S.${method} expects an object literal`
        );
      for (const prop of obj["properties"]) {
        if (!isRec(prop) || prop["type"] !== "ObjectProperty")
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: S.${method} contains non-property member`
          );
        if (prop["computed"] === true)
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: S.${method} contains computed key`
          );
        const k = propKeyName(prop["key"]);
        if (k === undefined)
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: invalid key in S.${method}`
          );
        const ft = parseEffectSchemaExpr(prop["value"], ctx, depth + 1);
        if (Result.isFailure(ft)) return Result.fail(ft.failure);
        fields.push({
          wireName: k,
          sourceName: k,
          type: ft.success.type,
          optional: ft.success.optional,
          nullable: ft.success.nullable,
          hasDefault: ft.success.hasDefault,
          ...(ft.success.defaultValue === undefined
            ? {}
            : { defaultValue: ft.success.defaultValue }),
        });
      }
      return Result.succeed({
        type: { kind: "object", fields },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (
      method === "instanceOf" &&
      args.length === 1 &&
      isRec(args[0]) &&
      args[0]["type"] === "Identifier" &&
      args[0]["name"] === "Uint8Array"
    ) {
      return Result.succeed({
        type: { kind: "bytes" },
        optional: false,
        nullable: false,
        hasDefault: false,
      });
    }
    if (
      isRec(callee) &&
      callee["type"] === "MemberExpression" &&
      callee["computed"] === false &&
      isRec(callee["property"]) &&
      callee["property"]["type"] === "Identifier" &&
      callee["property"]["name"] === "pipe"
    ) {
      const base = parseEffectSchemaExpr(callee["object"], ctx, depth + 1);
      if (Result.isFailure(base)) return Result.fail(base.failure);
      let cur = base.success;
      for (const pArg of args) {
        if (!isRec(pArg) || pArg["type"] !== "CallExpression")
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: unsupported .pipe(...) combinator in Effect Schema`
          );
        const pm = getEffectSchemaMethod(pArg["callee"], ctx);
        const pArgs = Arr.isArray(pArg["arguments"]) ? pArg["arguments"] : [];
        if (pm === "withDecodingDefault" && pArgs.length === 1) {
          const valNode = pArgs[0];
          let defVal: ConstantValue | undefined;
          if (
            isRec(valNode) &&
            valNode["type"] === "ArrowFunctionExpression" &&
            valNode["expression"] === true
          ) {
            const lit = parseTsLiteralConst(valNode["body"], ctx.sourcePath);
            if (Result.isFailure(lit)) return Result.fail(lit.failure);
            defVal = lit.success.value;
          } else {
            const lit = parseTsLiteralConst(valNode, ctx.sourcePath);
            if (Result.isFailure(lit)) return Result.fail(lit.failure);
            defVal = lit.success.value;
          }
          cur = {
            ...cur,
            optional: true,
            hasDefault: true,
            defaultValue: defVal,
          };
        } else {
          return eFail(
            "unevaluable-source",
            `${ctx.sourcePath}: unsupported Effect Schema pipe combinator '${pm ?? "unknown"}'`
          );
        }
      }
      return Result.succeed(cur);
    }
  }
  return eFail(
    "unevaluable-source",
    `${ctx.sourcePath}: unsupported Effect Schema expression '${String(node["type"])}'`
  );
};

const extractTsTypeDeclAsSchema = (
  decl: Record<string, unknown>,
  name: string,
  ctx: TsScopeCtx,
  depth: number
): Result.Result<SchemaType, ExtractErr> => {
  if (decl["typeParameters"] !== undefined && decl["typeParameters"] !== null)
    return eFail(
      "unevaluable-source",
      `${ctx.sourcePath}: generic TS type '${name}' cannot be verified statically`
    );
  if (decl["type"] === "TSInterfaceDeclaration") {
    const body = decl["body"];
    if (!isRec(body) || !Arr.isArray(body["body"]))
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: invalid TS interface '${name}'`
      );
    if (Arr.isArray(decl["extends"]) && decl["extends"].length > 0)
      return eFail(
        "unevaluable-source",
        `${ctx.sourcePath}: TS interface '${name}' uses extends which cannot be resolved statically`
      );
    const fields: Array<SchemaField> = [];
    for (const m of body["body"]) {
      if (!isRec(m) || m["type"] !== "TSPropertySignature")
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: unsupported interface member in '${name}'`
        );
      if (m["computed"] === true)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: computed key in interface '${name}'`
        );
      const k = propKeyName(m["key"]);
      if (k === undefined)
        return eFail(
          "unevaluable-source",
          `${ctx.sourcePath}: invalid key in interface '${name}'`
        );
      const ta = isRec(m["typeAnnotation"])
        ? m["typeAnnotation"]["typeAnnotation"]
        : undefined;
      const ft = parseTsTypeAnnotation(ta, ctx, depth + 1);
      if (Result.isFailure(ft)) return Result.fail(ft.failure);
      fields.push({
        wireName: k,
        sourceName: k,
        type: ft.success.type,
        optional: m["optional"] === true || ft.success.optional,
        nullable: ft.success.nullable,
        hasDefault: false,
      });
    }
    return Result.succeed({ kind: "object", name, fields });
  }
  if (decl["type"] === "TSTypeAliasDeclaration") {
    const res = parseTsTypeAnnotation(decl["typeAnnotation"], ctx, depth + 1);
    if (Result.isFailure(res)) return Result.fail(res.failure);
    return Result.succeed(res.success.type);
  }
  return eFail(
    "unevaluable-source",
    `${ctx.sourcePath}: unsupported TS declaration for '${name}'`
  );
};

const parseTsEnumDecl = (
  enumNode: Record<string, unknown>,
  name: string,
  sourcePath: string
): Result.Result<
  {
    readonly tagging: EnumTagging;
    readonly variants: ReadonlyArray<EnumVariant>;
    readonly duplicateNotes: ReadonlyArray<string>;
  },
  ExtractErr
> => {
  if (enumNode["declare"] === true)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: ambient declare enum '${name}' has no runtime value`
    );
  const body = isRec(enumNode["body"])
    ? enumNode["body"]["members"]
    : enumNode["members"];
  if (!Arr.isArray(body) || body.length === 0)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: TS enum '${name}' has no members`
    );
  const variants: Array<EnumVariant> = [];
  const duplicateNotes: Array<string> = [];
  const seenNames = new Set<string>();
  const seenValues = new Set<string>();
  let nextVal: bigint | null = 0n;
  let valueKind: "int" | "string" | undefined;
  for (const member of body) {
    if (!isRec(member))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: malformed TS enum member in '${name}'`
      );
    const vName = propKeyName(member["id"]);
    if (vName === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: invalid TS enum member name in '${name}'`
      );
    if (seenNames.has(vName))
      duplicateNotes.push(`duplicate enum member '${vName}'`);
    seenNames.add(vName);
    const init = member["initializer"];
    if (init !== null && init !== undefined) {
      const lit = parseTsLiteralConst(init, sourcePath);
      if (Result.isFailure(lit)) return Result.fail(lit.failure);
      const v = lit.success.value;
      if (v.kind === "int") {
        const big = BigInt(v.value);
        if (big < MIN_SAFE_INT_BIG || big > MAX_SAFE_INT_BIG)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: TS enum member '${vName}' overflows safe integer`
          );
        if (valueKind === "string")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: heterogeneous TS enum '${name}' not supported`
          );
        valueKind = "int";
        const discStr = formatBigInt(big);
        if (seenValues.has(`i:${discStr}`))
          duplicateNotes.push(`duplicate enum value ${discStr} on '${vName}'`);
        seenValues.add(`i:${discStr}`);
        variants.push({
          sourceName: vName,
          wireKey: vName,
          valueKind: "int",
          discriminant: discStr,
          payloadKind: "unit",
        });
        nextVal = big + 1n;
      } else if (v.kind === "string") {
        if (valueKind === "int")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: heterogeneous TS enum '${name}' not supported`
          );
        valueKind = "string";
        if (seenValues.has(`s:${v.value}`))
          duplicateNotes.push(
            `duplicate enum string value '${v.value}' on '${vName}'`
          );
        seenValues.add(`s:${v.value}`);
        variants.push({
          sourceName: vName,
          wireKey: v.value,
          valueKind: "string",
          stringValue: v.value,
          payloadKind: "unit",
        });
        nextVal = null;
      } else {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: TS enum member '${vName}' must be int or string`
        );
      }
    } else {
      if (nextVal === null)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: TS enum member '${vName}' requires initializer after string member`
        );
      if (nextVal < MIN_SAFE_INT_BIG || nextVal > MAX_SAFE_INT_BIG)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: TS enum member '${vName}' implicit value overflows safe integer`
        );
      valueKind = "int";
      const discStr = formatBigInt(nextVal);
      if (seenValues.has(`i:${discStr}`))
        duplicateNotes.push(`duplicate enum value ${discStr} on '${vName}'`);
      seenValues.add(`i:${discStr}`);
      variants.push({
        sourceName: vName,
        wireKey: vName,
        valueKind: "int",
        discriminant: discStr,
        payloadKind: "unit",
      });
      nextVal += 1n;
    }
  }
  return Result.succeed({
    tagging: { kind: "unit" },
    variants,
    duplicateNotes,
  });
};

const extractTsEnumFromTypeOrSchema = (
  schema: SchemaType,
  name: string,
  sourcePath: string
): Result.Result<
  {
    readonly tagging: EnumTagging;
    readonly variants: ReadonlyArray<EnumVariant>;
    readonly duplicateNotes: ReadonlyArray<string>;
  },
  ExtractErr
> => {
  const members = schema.kind === "union" ? schema.members : [schema];
  const variants: Array<EnumVariant> = [];
  const duplicateNotes: Array<string> = [];
  const seenWire = new Set<string>();
  const seenDisc = new Set<string>();
  let hasObject = false;
  for (const m of members) {
    if (m.kind === "literal") {
      if (m.value.kind === "string") {
        if (seenWire.has(m.value.value))
          duplicateNotes.push(`duplicate literal variant '${m.value.value}'`);
        seenWire.add(m.value.value);
        variants.push({
          sourceName: m.value.value,
          wireKey: m.value.value,
          valueKind: "wire-name",
          stringValue: m.value.value,
          payloadKind: "unit",
        });
      } else if (m.value.kind === "int") {
        if (seenDisc.has(m.value.value))
          duplicateNotes.push(
            `duplicate numeric literal variant ${m.value.value}`
          );
        seenDisc.add(m.value.value);
        variants.push({
          sourceName: m.value.value,
          wireKey: m.value.value,
          valueKind: "int",
          discriminant: m.value.value,
          payloadKind: "unit",
        });
      } else {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: unsupported literal variant kind '${m.value.kind}' in '${name}'`
        );
      }
      continue;
    }
    if (m.kind === "object") {
      hasObject = true;
      const tagField = Arr.findFirst(
        m.fields,
        (f) =>
          f.type.kind === "literal" &&
          f.type.value.kind === "string" &&
          !f.optional &&
          !f.nullable
      );
      if (
        Option.isSome(tagField) &&
        tagField.value.type.kind === "literal" &&
        tagField.value.type.value.kind === "string"
      ) {
        const wireKey = tagField.value.type.value.value;
        if (seenWire.has(wireKey))
          duplicateNotes.push(`duplicate discriminated variant '${wireKey}'`);
        seenWire.add(wireKey);
        const rest = Arr.filter(
          m.fields,
          (f) => f.wireName !== tagField.value.wireName
        );
        variants.push({
          sourceName: wireKey,
          wireKey,
          valueKind: "payload",
          payloadKind: "struct",
          payload: { kind: "object", fields: rest },
        });
        continue;
      }
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: union member in '${name}' is not a literal or tagged object`
    );
  }
  if (variants.length === 0)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: enum '${name}' has no variants`
    );
  if (!hasObject)
    return Result.succeed({
      tagging: { kind: "unit" },
      variants,
      duplicateNotes,
    });
  const tagNames = Arr.dedupe(
    Arr.flatMap(members, (m) => {
      if (m.kind !== "object") return [];
      const f = Arr.findFirst(
        m.fields,
        (fld) =>
          fld.type.kind === "literal" &&
          fld.type.value.kind === "string" &&
          !fld.optional &&
          !fld.nullable
      );
      return Option.isSome(f) ? [f.value.wireName] : [];
    })
  );
  if (tagNames.length !== 1 || tagNames[0] === undefined)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: discriminated union '${name}' has inconsistent tag field names`
    );
  return Result.succeed({
    tagging: { kind: "internal", tag: tagNames[0] },
    variants,
    duplicateNotes,
  });
};

const extractTsItem = (
  source: string,
  sourcePath: string,
  selector: string,
  kind: CrossLanguageItemKind
): Result.Result<ExtractedItem, ExtractErr> => {
  if (
    !/^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(selector) ||
    FORBIDDEN_KEYS.has(selector)
  )
    return eFail(
      "unevaluable-source",
      `${sourcePath}: invalid TS export selector '${selector}'`
    );
  let ast: unknown;
  try {
    ast = parse(source, TS_PARSER_OPTIONS);
  } catch (err) {
    return eFail(
      "unevaluable-source",
      `${sourcePath}: failed to parse TypeScript: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (
    !isRec(ast) ||
    !isRec(ast["program"]) ||
    !Arr.isArray(ast["program"]["body"])
  )
    return eFail("unevaluable-source", `${sourcePath}: invalid TypeScript AST`);
  if (Arr.isArray(ast["errors"]) && ast["errors"].length > 0)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: TypeScript source contains syntax errors`
    );
  const body = ast["program"]["body"];
  const schemaNamespaces = new Set<string>();
  const schemaNamed = new Map<string, string>();
  const typeDecls = new Map<string, Record<string, unknown>>();
  const constDecls = new Map<string, Record<string, unknown>>();
  const enumDecls = new Map<string, Record<string, unknown>>();
  const exportedNames = new Set<string>();
  const reexports = new Set<string>();
  const dupExports = new Set<string>();

  const registerExport = (n: string) => {
    if (exportedNames.has(n)) dupExports.add(n);
    exportedNames.add(n);
  };

  for (const stmt of body) {
    if (!isRec(stmt)) continue;
    if (
      stmt["type"] === "ImportDeclaration" &&
      typeof stmt["source"] === "object" &&
      isRec(stmt["source"])
    ) {
      const mod = stmt["source"]["value"];
      const specs = stmt["specifiers"];
      if (Arr.isArray(specs) && mod === "effect/Schema") {
        for (const sp of specs) {
          if (
            !isRec(sp) ||
            !isRec(sp["local"]) ||
            typeof sp["local"]["name"] !== "string"
          )
            continue;
          if (sp["type"] === "ImportNamespaceSpecifier")
            schemaNamespaces.add(sp["local"]["name"]);
          if (sp["type"] === "ImportSpecifier" && isRec(sp["imported"])) {
            const imp =
              typeof sp["imported"]["name"] === "string"
                ? sp["imported"]["name"]
                : undefined;
            if (imp !== undefined) schemaNamed.set(sp["local"]["name"], imp);
          }
        }
      } else if (Arr.isArray(specs) && mod === "effect") {
        for (const sp of specs) {
          if (
            isRec(sp) &&
            sp["type"] === "ImportSpecifier" &&
            isRec(sp["imported"]) &&
            sp["imported"]["name"] === "Schema" &&
            isRec(sp["local"]) &&
            typeof sp["local"]["name"] === "string"
          ) {
            schemaNamespaces.add(sp["local"]["name"]);
          }
        }
      }
      continue;
    }
    const isExport = stmt["type"] === "ExportNamedDeclaration";
    const decl = isExport ? stmt["declaration"] : stmt;
    if (isExport && !isRec(decl) && Arr.isArray(stmt["specifiers"])) {
      for (const sp of stmt["specifiers"]) {
        if (isRec(sp) && sp["type"] === "ExportSpecifier") {
          const en = propKeyName(sp["exported"]);
          if (en !== undefined) reexports.add(en);
        }
      }
      continue;
    }
    if (isExport && stmt["source"] !== null && stmt["source"] !== undefined) {
      reexports.add(selector);
      continue;
    }
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (
          isRec(d) &&
          isRec(d["id"]) &&
          d["id"]["type"] === "Identifier" &&
          typeof d["id"]["name"] === "string"
        ) {
          const n = d["id"]["name"];
          constDecls.set(n, {
            ...d,
            _kind: decl["kind"],
            _declare: decl["declare"],
          });
          if (isExport) registerExport(n);
        }
      }
    } else if (
      decl["type"] === "TSEnumDeclaration" &&
      isRec(decl["id"]) &&
      typeof decl["id"]["name"] === "string"
    ) {
      const n = decl["id"]["name"];
      enumDecls.set(n, decl);
      if (isExport) registerExport(n);
    } else if (
      (decl["type"] === "TSInterfaceDeclaration" ||
        decl["type"] === "TSTypeAliasDeclaration") &&
      isRec(decl["id"]) &&
      typeof decl["id"]["name"] === "string"
    ) {
      const n = decl["id"]["name"];
      typeDecls.set(n, decl);
      if (isExport) registerExport(n);
    }
  }

  if (dupExports.has(selector))
    return eFail(
      "unevaluable-source",
      `${sourcePath}: ambiguous duplicate TS export '${selector}'`
    );
  if (!exportedNames.has(selector)) {
    if (reexports.has(selector))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: TS re-export '${selector}' cannot be followed statically`
      );
    return eFail(
      "unevaluable-source",
      `${sourcePath}: TS export '${selector}' not found`
    );
  }

  const ctx: TsScopeCtx = {
    sourcePath,
    schemaNamespaces,
    schemaNamed,
    typeDecls,
    constDecls,
    enumDecls,
    visiting: new Set([selector]),
  };

  if (kind === "constant") {
    const d = constDecls.get(selector);
    if (d === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: TS export '${selector}' is not a const declaration`
      );
    if (d["_kind"] !== "const")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: TS export '${selector}' must be const, not '${String(d["_kind"])}'`
      );
    if (d["_declare"] === true)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: ambient declare const '${selector}' has no value`
      );
    const litRes = parseTsLiteralConst(d["init"], sourcePath);
    if (Result.isFailure(litRes)) return Result.fail(litRes.failure);
    let declaredType = litRes.success.declaredType;
    const idNode = d["id"];
    const ta =
      isRec(idNode) && isRec(idNode["typeAnnotation"])
        ? idNode["typeAnnotation"]["typeAnnotation"]
        : undefined;
    if (isRec(ta)) {
      if (ta["type"] === "TSNumberKeyword")
        declaredType = { kind: "number", raw: "number" };
      else if (ta["type"] === "TSBigIntKeyword")
        declaredType = {
          kind: "int",
          signed: true,
          width: "any",
          raw: "bigint",
        };
      else if (ta["type"] === "TSStringKeyword")
        declaredType = { kind: "string", raw: "string" };
      else if (ta["type"] === "TSBooleanKeyword")
        declaredType = { kind: "bool", raw: "boolean" };
      else if (
        ta["type"] === "TSTypeReference" &&
        isRec(ta["typeName"]) &&
        ta["typeName"]["name"] === "Uint8Array"
      )
        declaredType = {
          kind: "bytes",
          ...(litRes.success.declaredType.kind === "bytes" &&
          litRes.success.declaredType.length !== undefined
            ? { length: litRes.success.declaredType.length }
            : {}),
          raw: "Uint8Array",
        };
    }
    return Result.succeed({
      kind: "constant",
      value: litRes.success.value,
      declaredType,
      declId: `${selector}@${String(typeof d["start"] === "number" ? d["start"] : 0)}`,
    });
  }

  if (kind === "enum") {
    const enumDecl = enumDecls.get(selector);
    if (enumDecl !== undefined) {
      const res = parseTsEnumDecl(enumDecl, selector, sourcePath);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      return Result.succeed({
        kind: "enum",
        tagging: res.success.tagging,
        variants: res.success.variants,
        duplicateNotes: res.success.duplicateNotes,
        declId: `${selector}@${String(typeof enumDecl["start"] === "number" ? enumDecl["start"] : 0)}`,
      });
    }
    const typeDecl = typeDecls.get(selector);
    if (typeDecl !== undefined) {
      const sRes = extractTsTypeDeclAsSchema(typeDecl, selector, ctx, 0);
      if (Result.isFailure(sRes)) return Result.fail(sRes.failure);
      const eRes = extractTsEnumFromTypeOrSchema(
        sRes.success,
        selector,
        sourcePath
      );
      if (Result.isFailure(eRes)) return Result.fail(eRes.failure);
      return Result.succeed({
        kind: "enum",
        tagging: eRes.success.tagging,
        variants: eRes.success.variants,
        duplicateNotes: eRes.success.duplicateNotes,
        declId: `${selector}@${String(typeof typeDecl["start"] === "number" ? typeDecl["start"] : 0)}`,
      });
    }
    const cDecl = constDecls.get(selector);
    if (cDecl !== undefined) {
      if (cDecl["_kind"] !== "const" || cDecl["_declare"] === true)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: TS export '${selector}' is not an evaluable const`
        );
      const init = unwrapTsExpr(cDecl["init"]);
      if (
        isRec(init) &&
        init["type"] === "ObjectExpression" &&
        Arr.isArray(init["properties"])
      ) {
        const variants: Array<EnumVariant> = [];
        const duplicateNotes: Array<string> = [];
        const seenKeys = new Set<string>();
        const seenVals = new Set<string>();
        let mode: "int" | "string" | undefined;
        for (const p of init["properties"]) {
          if (
            !isRec(p) ||
            p["type"] !== "ObjectProperty" ||
            p["computed"] === true
          )
            return eFail(
              "unevaluable-source",
              `${sourcePath}: TS const object enum '${selector}' has non-static property`
            );
          const k = propKeyName(p["key"]);
          if (k === undefined)
            return eFail(
              "unevaluable-source",
              `${sourcePath}: invalid key in TS const object enum '${selector}'`
            );
          if (seenKeys.has(k)) duplicateNotes.push(`duplicate key '${k}'`);
          seenKeys.add(k);
          const lit = parseTsLiteralConst(p["value"], sourcePath);
          if (Result.isFailure(lit)) return Result.fail(lit.failure);
          const v = lit.success.value;
          if (v.kind === "int") {
            if (mode === "string")
              return eFail(
                "unevaluable-source",
                `${sourcePath}: heterogeneous TS const object enum '${selector}'`
              );
            mode = "int";
            if (seenVals.has(`i:${v.value}`))
              duplicateNotes.push(`duplicate value ${v.value} on '${k}'`);
            seenVals.add(`i:${v.value}`);
            variants.push({
              sourceName: k,
              wireKey: k,
              valueKind: "int",
              discriminant: v.value,
              payloadKind: "unit",
            });
          } else if (v.kind === "string") {
            if (mode === "int")
              return eFail(
                "unevaluable-source",
                `${sourcePath}: heterogeneous TS const object enum '${selector}'`
              );
            mode = "string";
            if (seenVals.has(`s:${v.value}`))
              duplicateNotes.push(`duplicate value '${v.value}' on '${k}'`);
            seenVals.add(`s:${v.value}`);
            variants.push({
              sourceName: k,
              wireKey: v.value,
              valueKind: "string",
              stringValue: v.value,
              payloadKind: "unit",
            });
          } else {
            return eFail(
              "unevaluable-source",
              `${sourcePath}: unsupported value kind '${v.kind}' in TS const object enum '${selector}'`
            );
          }
        }
        if (variants.length === 0)
          return eFail(
            "unevaluable-source",
            `${sourcePath}: TS const object enum '${selector}' is empty`
          );
        return Result.succeed({
          kind: "enum",
          tagging: { kind: "unit" },
          variants,
          duplicateNotes,
          declId: `${selector}@${String(typeof cDecl["start"] === "number" ? cDecl["start"] : 0)}`,
        });
      }
      const effRes = parseEffectSchemaExpr(cDecl["init"], ctx, 0);
      if (Result.isFailure(effRes)) return Result.fail(effRes.failure);
      const eRes = extractTsEnumFromTypeOrSchema(
        effRes.success.type,
        selector,
        sourcePath
      );
      if (Result.isFailure(eRes)) return Result.fail(eRes.failure);
      return Result.succeed({
        kind: "enum",
        tagging: eRes.success.tagging,
        variants: eRes.success.variants,
        duplicateNotes: eRes.success.duplicateNotes,
        declId: `${selector}@${String(typeof cDecl["start"] === "number" ? cDecl["start"] : 0)}`,
      });
    }
    return eFail(
      "unevaluable-source",
      `${sourcePath}: TS export '${selector}' is not an enum`
    );
  }

  const typeDecl = typeDecls.get(selector);
  if (typeDecl !== undefined) {
    const sRes = extractTsTypeDeclAsSchema(typeDecl, selector, ctx, 0);
    if (Result.isFailure(sRes)) return Result.fail(sRes.failure);
    return Result.succeed({
      kind: "schema",
      schema: sRes.success,
      declId: `${selector}@${String(typeof typeDecl["start"] === "number" ? typeDecl["start"] : 0)}`,
    });
  }
  const cDecl = constDecls.get(selector);
  if (cDecl !== undefined) {
    if (cDecl["_kind"] !== "const" || cDecl["_declare"] === true)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: TS export '${selector}' is not an evaluable const`
      );
    const effRes = parseEffectSchemaExpr(cDecl["init"], ctx, 0);
    if (Result.isFailure(effRes)) return Result.fail(effRes.failure);
    return Result.succeed({
      kind: "schema",
      schema: effRes.success.type,
      declId: `${selector}@${String(typeof cDecl["start"] === "number" ? cDecl["start"] : 0)}`,
    });
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: TS export '${selector}' is not a schema`
  );
};

type StrictDocNode =
  | { readonly kind: "null" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "int"; readonly value: string }
  | { readonly kind: "float"; readonly value: string }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "bytes"; readonly hex: string }
  | { readonly kind: "array"; readonly items: ReadonlyArray<StrictDocNode> }
  | {
      readonly kind: "object";
      readonly entries: ReadonlyArray<readonly [string, StrictDocNode]>;
    };

const exactJsonToDocNode = (n: ExactJsonNode): StrictDocNode => {
  switch (n.kind) {
    case "null":
      return { kind: "null" };
    case "bool":
      return { kind: "bool", value: n.value };
    case "int":
      return { kind: "int", value: n.value };
    case "decimal":
      return { kind: "float", value: n.value };
    case "string":
      return { kind: "string", value: n.value };
    case "array":
      return { kind: "array", items: Arr.map(n.items, exactJsonToDocNode) };
    case "object":
      return {
        kind: "object",
        entries: Arr.map(
          n.entries,
          ([k, v]) => [k, exactJsonToDocNode(v)] as const
        ),
      };
  }
};

const YAML_11_BOOL_RE =
  /^(?:y|Y|yes|Yes|YES|n|N|no|No|NO|on|On|ON|off|Off|OFF)$/u;
const YAML_HEX_OCT_RE =
  /^(?:[-+]?0x[0-9a-fA-F_]+|[-+]?0o[0-7_]+|[-+]?0b[01_]+)$/u;
const YAML_SPECIAL_FLOAT_RE = /^(?:[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$/u;
const YAML_LEADING_ZERO_INT_RE = /^[-+]?0[0-9]+$/u;
const YAML_SEXAGESIMAL_RE = /^[-+]?[0-9]+(?::[0-5]?[0-9])+(?:\.[0-9]+)?$/u;
const YAML_PLAIN_INT_RE = /^[-+]?(?:0|[1-9][0-9]*)$/u;
const YAML_PLAIN_FLOAT_RE =
  /^[-+]?(?:[0-9]+\.[0-9]*|\.[0-9]+|[0-9]+(?:[eE][-+]?[0-9]+))(?:[eE][-+]?[0-9]+)?$/u;
const YAML_STANDARD_TAGS = new Set([
  "!!str",
  "!!int",
  "!!float",
  "!!bool",
  "!!null",
  "!!binary",
]);
const YAML_FOREIGN_LB_RE = /\r(?!\n)|[\u0085\u2028\u2029]/u;
const YAML_UNSAFE_CTRL_RE = /(?![\t\n\r])\p{Cc}|[\ufeff\ufffe\uffff]/u;

const parseYamlQuoted = (
  raw: string,
  line: number,
  sourcePath: string
): Result.Result<
  { readonly value: string; readonly next: number },
  ExtractErr
> => {
  const quote = raw[0];
  if (quote === "'") {
    let out = "";
    let i = 1;
    while (i < raw.length) {
      const ch = raw[i] ?? "";
      if (ch === "'") {
        if (raw[i + 1] === "'") {
          out += "'";
          i += 2;
          continue;
        }
        return Result.succeed({ value: out, next: i + 1 });
      }
      out += ch;
      i += 1;
    }
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: unterminated single-quoted YAML scalar`
    );
  }
  if (quote === '"') {
    let out = "";
    let i = 1;
    while (i < raw.length) {
      const ch = raw[i] ?? "";
      if (ch === "\\") {
        const esc = decodeCommonEscapeAt({ src: raw, pos: i + 1 });
        if (Result.isFailure(esc))
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: ${esc.failure}`
          );
        out += esc.success[0];
        i = esc.success[1];
        continue;
      }
      if (ch === '"') return Result.succeed({ value: out, next: i + 1 });
      out += ch;
      i += 1;
    }
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: unterminated double-quoted YAML scalar`
    );
  }
  return eFail(
    "strict-format-violation",
    `${sourcePath}:${String(line)}: expected quoted YAML scalar`
  );
};

const stripYamlComment = (raw: string): string => {
  let quote: "" | "'" | '"' = "";
  for (let i = 0; i < raw.length; i += 1) {
    const ch = raw[i] ?? "";
    if (quote === "'") {
      if (ch === "'") {
        if (raw[i + 1] === "'") i += 1;
        else quote = "";
      }
      continue;
    }
    if (quote === '"') {
      if (ch === "\\") i += 1;
      else if (ch === '"') quote = "";
      continue;
    }
    if (
      (ch === "'" || ch === '"') &&
      (i === 0 ||
        raw[i - 1] === " " ||
        raw[i - 1] === "\t" ||
        raw[i - 1] === "[" ||
        raw[i - 1] === "{" ||
        raw[i - 1] === ",")
    ) {
      quote = ch;
      continue;
    }
    if (ch === "#" && (i === 0 || raw[i - 1] === " " || raw[i - 1] === "\t"))
      return Str.trimEnd(sSlice(raw, 0, i));
  }
  return Str.trimEnd(raw);
};

const parseYamlTag = (
  raw: string,
  line: number,
  sourcePath: string
): Result.Result<
  { readonly tag: string | undefined; readonly rest: string },
  ExtractErr
> => {
  const trimmed = Str.trimStart(raw);
  if (!sStarts(trimmed, "!"))
    return Result.succeed({ tag: undefined, rest: trimmed });
  let end = 0;
  if (sStarts(trimmed, "!<")) {
    const close = sIdx(trimmed, ">");
    if (close < 0)
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: unterminated verbatim YAML tag`
      );
    end = close + 1;
  } else {
    while (end < trimmed.length && !/[\s,[\]{}]/u.test(trimmed[end] ?? ""))
      end += 1;
  }
  const tag = sSlice(trimmed, 0, end);
  if (!YAML_STANDARD_TAGS.has(tag))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: unknown or unsupported YAML tag '${tag}'`
    );
  return Result.succeed({ tag, rest: Str.trimStart(sSlice(trimmed, end)) });
};

const parseYamlScalarWithTag = (
  raw: string,
  tag: string | undefined,
  line: number,
  sourcePath: string,
  wasQuoted: boolean
): Result.Result<StrictDocNode, ExtractErr> => {
  const text = wasQuoted ? raw : Str.trim(raw);
  if (!wasQuoted && (sStarts(text, "&") || sStarts(text, "*")))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: YAML anchor or alias '${text}' is forbidden`
    );
  if (tag === "!!str") {
    const checked = validateDecodedString(text);
    if (Result.isFailure(checked))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${checked.failure}`
      );
    return Result.succeed({ kind: "string", value: checked.success });
  }
  if (tag === "!!binary") {
    const decoded = decodeBase64Strict(text);
    if (Result.isFailure(decoded))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${decoded.failure}`
      );
    return Result.succeed({ kind: "bytes", hex: bytesToHex(decoded.success) });
  }
  if (tag === "!!null") {
    if (
      text === "" ||
      text === "~" ||
      text === "null" ||
      text === "Null" ||
      text === "NULL"
    )
      return Result.succeed({ kind: "null" });
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: invalid !!null value '${text}'`
    );
  }
  if (tag === "!!bool") {
    if (text === "true" || text === "True" || text === "TRUE")
      return Result.succeed({ kind: "bool", value: true });
    if (text === "false" || text === "False" || text === "FALSE")
      return Result.succeed({ kind: "bool", value: false });
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: invalid !!bool value '${text}'`
    );
  }
  if (tag === "!!int") {
    const big = parseExactIntBigIntWith({
      rawInput: text,
      allowLeadingZeroDecimal: false,
    });
    if (Result.isFailure(big))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${big.failure}`
      );
    return Result.succeed({ kind: "int", value: formatBigInt(big.success) });
  }
  if (tag === "!!float") {
    const dec = parseExactDecimalValue(text);
    if (Result.isFailure(dec))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${dec.failure}`
      );
    return Result.succeed({ kind: "float", value: dec.success.value });
  }
  if (wasQuoted) {
    const checked = validateDecodedString(text);
    if (Result.isFailure(checked))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${checked.failure}`
      );
    return Result.succeed({ kind: "string", value: checked.success });
  }
  if (YAML_11_BOOL_RE.test(text))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: ambiguous YAML 1.1 implicit boolean '${text}'; quote as a string or use true/false`
    );
  if (YAML_HEX_OCT_RE.test(text) || YAML_LEADING_ZERO_INT_RE.test(text))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: ambiguous YAML numeric literal '${text}'; use base-10 or explicit !!int tag`
    );
  if (YAML_SPECIAL_FLOAT_RE.test(text))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: non-finite YAML float '${text}' is unsupported`
    );
  if (YAML_SEXAGESIMAL_RE.test(text))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: ambiguous YAML sexagesimal scalar '${text}'`
    );
  if (
    text === "" ||
    text === "~" ||
    text === "null" ||
    text === "Null" ||
    text === "NULL"
  )
    return Result.succeed({ kind: "null" });
  if (text === "true" || text === "True" || text === "TRUE")
    return Result.succeed({ kind: "bool", value: true });
  if (text === "false" || text === "False" || text === "FALSE")
    return Result.succeed({ kind: "bool", value: false });
  if (YAML_PLAIN_INT_RE.test(text)) {
    const big = parseExactIntBigIntWith({
      rawInput: text,
      allowLeadingZeroDecimal: false,
    });
    if (Result.isFailure(big))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${big.failure}`
      );
    return Result.succeed({ kind: "int", value: formatBigInt(big.success) });
  }
  if (YAML_PLAIN_FLOAT_RE.test(text)) {
    const dec = parseExactDecimalValue(text);
    if (Result.isFailure(dec))
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: ${dec.failure}`
      );
    return Result.succeed({ kind: "float", value: dec.success.value });
  }
  if (
    sStarts(text, "!") ||
    sStarts(text, "%") ||
    sStarts(text, "@") ||
    sStarts(text, "`")
  )
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: invalid or ambiguous plain YAML scalar '${text}'`
    );
  const checked = validateDecodedString(text);
  if (Result.isFailure(checked))
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(line)}: ${checked.failure}`
    );
  return Result.succeed({ kind: "string", value: checked.success });
};

const parseStrictYamlDocument = (
  raw: string,
  sourcePath: string
): Result.Result<StrictDocNode, ExtractErr> => {
  if (!raw.isWellFormed() || sInc(raw, "\0"))
    return eFail(
      "strict-format-violation",
      `${sourcePath}: YAML contains NUL or ill-formed UTF-16`
    );
  if (YAML_FOREIGN_LB_RE.test(raw) || YAML_UNSAFE_CTRL_RE.test(raw))
    return eFail(
      "strict-format-violation",
      `${sourcePath}: YAML contains unsupported control or line-break character`
    );
  const rawLines = Str.split("\n")(Str.replaceAll(/\r\n/gu, "\n")(raw));
  const lines = Arr.map(rawLines, (text, i) => {
    let spaces = 0;
    while (spaces < text.length && text[spaces] === " ") spaces += 1;
    return {
      lineNo: i + 1,
      raw: text,
      indent: spaces,
      content: sSlice(text, spaces),
    };
  });
  let idx = 0;
  let seenDocStart = false;

  const skipTrivia = (): ExtractErr | undefined => {
    while (idx < lines.length) {
      const ln = lines[idx];
      if (ln === undefined) break;
      if (ln.content[0] === "\t")
        return {
          code: "strict-format-violation",
          message: `${sourcePath}:${String(ln.lineNo)}: tab indentation is forbidden in YAML`,
        };
      const tr = Str.trim(ln.content);
      if (tr === "" || sStarts(tr, "#")) {
        idx += 1;
        continue;
      }
      if (ln.indent === 0 && tr === "---") {
        if (seenDocStart)
          return {
            code: "strict-format-violation",
            message: `${sourcePath}:${String(ln.lineNo)}: multi-document YAML stream is forbidden`,
          };
        seenDocStart = true;
        idx += 1;
        continue;
      }
      if (ln.indent === 0 && tr === "...")
        return {
          code: "strict-format-violation",
          message: `${sourcePath}:${String(ln.lineNo)}: explicit YAML document end marker is forbidden`,
        };
      break;
    }
    return undefined;
  };

  const parseFlow = (
    rawFlow: string,
    line: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    let pos = 0;
    const len = rawFlow.length;
    const skipWs = () => {
      while (pos < len && (rawFlow[pos] === " " || rawFlow[pos] === "\t"))
        pos += 1;
    };
    const readVal = (d: number): Result.Result<StrictDocNode, ExtractErr> => {
      if (d > MAX_XLS_DEPTH)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: YAML nesting depth exceeded`
        );
      skipWs();
      if (pos >= len)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: unexpected end of YAML flow collection`
        );
      const tagRes = parseYamlTag(sSlice(rawFlow, pos), line, sourcePath);
      if (Result.isFailure(tagRes)) return Result.fail(tagRes.failure);
      const tag = tagRes.success.tag;
      if (tag !== undefined) {
        pos = len - tagRes.success.rest.length;
        skipWs();
      }
      const ch = rawFlow[pos] ?? "";
      if (ch === "&" || ch === "*")
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: YAML anchor/alias is forbidden`
        );
      if (ch === "{") return readMap(d + 1);
      if (ch === "[") return readSeq(d + 1);
      if (ch === "'" || ch === '"') {
        const q = parseYamlQuoted(sSlice(rawFlow, pos), line, sourcePath);
        if (Result.isFailure(q)) return Result.fail(q.failure);
        pos += q.success.next;
        return parseYamlScalarWithTag(
          q.success.value,
          tag,
          line,
          sourcePath,
          true
        );
      }
      const start = pos;
      while (
        pos < len &&
        rawFlow[pos] !== "," &&
        rawFlow[pos] !== "]" &&
        rawFlow[pos] !== "}"
      )
        pos += 1;
      return parseYamlScalarWithTag(
        sSlice(rawFlow, start, pos),
        tag,
        line,
        sourcePath,
        false
      );
    };
    const readSeq = (d: number): Result.Result<StrictDocNode, ExtractErr> => {
      if (d > MAX_XLS_DEPTH)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: YAML nesting depth exceeded`
        );
      pos += 1;
      skipWs();
      const items: Array<StrictDocNode> = [];
      if (rawFlow[pos] === "]") {
        pos += 1;
        return Result.succeed({ kind: "array", items });
      }
      while (pos < len) {
        const v = readVal(d);
        if (Result.isFailure(v)) return Result.fail(v.failure);
        items.push(v.success);
        skipWs();
        if (rawFlow[pos] === ",") {
          pos += 1;
          skipWs();
          if (rawFlow[pos] === "]") {
            pos += 1;
            return Result.succeed({ kind: "array", items });
          }
          continue;
        }
        if (rawFlow[pos] === "]") {
          pos += 1;
          return Result.succeed({ kind: "array", items });
        }
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: expected ',' or ']' in YAML flow sequence`
        );
      }
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: unterminated YAML flow sequence`
      );
    };
    const readMap = (d: number): Result.Result<StrictDocNode, ExtractErr> => {
      if (d > MAX_XLS_DEPTH)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: YAML nesting depth exceeded`
        );
      pos += 1;
      skipWs();
      const entries: Array<readonly [string, StrictDocNode]> = [];
      const seen = new Set<string>();
      if (rawFlow[pos] === "}") {
        pos += 1;
        return Result.succeed({ kind: "object", entries });
      }
      while (pos < len) {
        skipWs();
        let key: string;
        if (rawFlow[pos] === "'" || rawFlow[pos] === '"') {
          const q = parseYamlQuoted(sSlice(rawFlow, pos), line, sourcePath);
          if (Result.isFailure(q)) return Result.fail(q.failure);
          key = q.success.value;
          pos += q.success.next;
        } else {
          const start = pos;
          while (
            pos < len &&
            rawFlow[pos] !== ":" &&
            rawFlow[pos] !== "," &&
            rawFlow[pos] !== "}"
          )
            pos += 1;
          key = Str.trim(sSlice(rawFlow, start, pos));
          if (YAML_11_BOOL_RE.test(key))
            return eFail(
              "strict-format-violation",
              `${sourcePath}:${String(line)}: ambiguous YAML 1.1 key '${key}'`
            );
        }
        if (key === "<<")
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: YAML merge key '<<' is forbidden`
          );
        if (FORBIDDEN_KEYS.has(key))
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: forbidden key '${key}'`
          );
        if (seen.has(key))
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: duplicate YAML key '${key}'`
          );
        seen.add(key);
        skipWs();
        if (rawFlow[pos] !== ":")
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: expected ':' in YAML flow mapping`
          );
        pos += 1;
        const v = readVal(d);
        if (Result.isFailure(v)) return Result.fail(v.failure);
        entries.push([key, v.success]);
        skipWs();
        if (rawFlow[pos] === ",") {
          pos += 1;
          skipWs();
          if (rawFlow[pos] === "}") {
            pos += 1;
            return Result.succeed({ kind: "object", entries });
          }
          continue;
        }
        if (rawFlow[pos] === "}") {
          pos += 1;
          return Result.succeed({ kind: "object", entries });
        }
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(line)}: expected ',' or '}' in YAML flow mapping`
        );
      }
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: unterminated YAML flow mapping`
      );
    };
    const res = readVal(depth);
    if (Result.isFailure(res)) return Result.fail(res.failure);
    skipWs();
    if (pos !== len)
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(line)}: trailing tokens after YAML flow value`
      );
    return res;
  };

  const splitMapping = (
    content: string,
    line: number
  ): Result.Result<
    { readonly key: string; readonly rest: string } | undefined,
    ExtractErr
  > => {
    if (
      content === "" ||
      sStarts(content, "{") ||
      sStarts(content, "[") ||
      sStarts(content, "!") ||
      sStarts(content, "&") ||
      sStarts(content, "*")
    )
      return Result.succeed(undefined);
    if (content[0] === "'" || content[0] === '"') {
      const q = parseYamlQuoted(content, line, sourcePath);
      if (Result.isFailure(q)) return Result.fail(q.failure);
      const after = Str.trimStart(sSlice(content, q.success.next));
      if (
        after[0] === ":" &&
        (after.length === 1 || after[1] === " " || after[1] === "\t")
      )
        return Result.succeed({
          key: q.success.value,
          rest: Str.trimStart(sSlice(after, 1)),
        });
      return Result.succeed(undefined);
    }
    for (let i = 0; i < content.length; i += 1) {
      const ch = content[i];
      if (
        ch === "#" &&
        (i === 0 || content[i - 1] === " " || content[i - 1] === "\t")
      )
        return Result.succeed(undefined);
      if (
        ch === ":" &&
        (i + 1 === content.length ||
          content[i + 1] === " " ||
          content[i + 1] === "\t")
      ) {
        const key = Str.trim(sSlice(content, 0, i));
        if (key === "")
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: empty YAML mapping key`
          );
        if (key === "<<")
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: YAML merge key '<<' is forbidden`
          );
        if (FORBIDDEN_KEYS.has(key))
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: forbidden YAML key '${key}'`
          );
        if (YAML_11_BOOL_RE.test(key))
          return eFail(
            "strict-format-violation",
            `${sourcePath}:${String(line)}: ambiguous YAML 1.1 key '${key}'`
          );
        return Result.succeed({
          key,
          rest: Str.trimStart(sSlice(content, i + 1)),
        });
      }
    }
    return Result.succeed(undefined);
  };

  const parseBlockScalar = (
    header: string,
    parentIndent: number,
    lineNo: number
  ): Result.Result<string, ExtractErr> => {
    const m = /^([|>])([+-]?)(?:[ \t]+#.*)?$/u.exec(header);
    if (m === null)
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(lineNo)}: invalid YAML block scalar header`
      );
    const style = m[1];
    const chomp = m[2] ?? "";
    let blockIndent = -1;
    const collected: Array<string> = [];
    while (idx < lines.length) {
      const ln = lines[idx];
      if (ln === undefined) break;
      if (ln.content === "") {
        collected.push("");
        idx += 1;
        continue;
      }
      if (ln.indent <= parentIndent) break;
      if (blockIndent === -1) blockIndent = ln.indent;
      if (ln.indent < blockIndent) break;
      collected.push(sSlice(ln.raw, blockIndent));
      idx += 1;
    }
    while (collected.length > 0 && collected[collected.length - 1] === "")
      collected.pop();
    const joined =
      style === "|" ? Arr.join(collected, "\n") : Arr.join(collected, " ");
    if (chomp === "-") return Result.succeed(joined);
    return Result.succeed(collected.length === 0 ? "" : `${joined}\n`);
  };

  const parseInline = (
    rest: string,
    parentIndent: number,
    lineNo: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    const tagRes = parseYamlTag(rest, lineNo, sourcePath);
    if (Result.isFailure(tagRes)) return Result.fail(tagRes.failure);
    const tag = tagRes.success.tag;
    const afterTag = tagRes.success.rest;
    if (/^[|>][+-]?(?:[ \t]+#.*)?$/u.test(afterTag)) {
      const bs = parseBlockScalar(afterTag, parentIndent, lineNo);
      if (Result.isFailure(bs)) return Result.fail(bs.failure);
      return parseYamlScalarWithTag(bs.success, tag, lineNo, sourcePath, true);
    }
    const stripped = stripYamlComment(afterTag);
    if (stripped === "") {
      if (tag === "!!str") return Result.succeed({ kind: "string", value: "" });
      return Result.succeed({ kind: "null" });
    }
    if (sStarts(stripped, "{") || sStarts(stripped, "[")) {
      if (tag !== undefined)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(lineNo)}: unexpected tag '${tag}' on collection`
        );
      return parseFlow(stripped, lineNo, depth);
    }
    if (sStarts(stripped, "'") || sStarts(stripped, '"')) {
      const q = parseYamlQuoted(stripped, lineNo, sourcePath);
      if (Result.isFailure(q)) return Result.fail(q.failure);
      if (Str.trim(sSlice(stripped, q.success.next)) !== "")
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(lineNo)}: trailing tokens after quoted YAML scalar`
        );
      return parseYamlScalarWithTag(
        q.success.value,
        tag,
        lineNo,
        sourcePath,
        true
      );
    }
    return parseYamlScalarWithTag(stripped, tag, lineNo, sourcePath, false);
  };

  const parseBlock = (
    minIndent: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    if (depth > MAX_XLS_DEPTH)
      return eFail(
        "strict-format-violation",
        `${sourcePath}: YAML nesting depth exceeded`
      );
    const tr = skipTrivia();
    if (tr !== undefined) return Result.fail(tr);
    const first = lines[idx];
    if (first === undefined || first.indent < minIndent)
      return Result.succeed({ kind: "null" });
    if (first.content === "-" || sStarts(first.content, "- "))
      return parseSeq(first.indent, depth);
    const split = splitMapping(first.content, first.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success !== undefined) return parseMap(first.indent, depth);
    idx += 1;
    return parseInline(first.content, minIndent - 1, first.lineNo, depth);
  };

  const parseSeq = (
    seqIndent: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    const items: Array<StrictDocNode> = [];
    while (idx < lines.length) {
      const tr = skipTrivia();
      if (tr !== undefined) return Result.fail(tr);
      const ln = lines[idx];
      if (ln === undefined || ln.indent < seqIndent) break;
      if (ln.indent > seqIndent)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(ln.lineNo)}: unexpected indentation in YAML sequence`
        );
      if (ln.content !== "-" && !sStarts(ln.content, "- ")) break;
      const after = Str.trimStart(sSlice(ln.content, 1));
      const itemIndent = seqIndent + 1 + (ln.content.length - 1 - after.length);
      idx += 1;
      if (after === "" || sStarts(after, "#")) {
        const nextTr = skipTrivia();
        if (nextTr !== undefined) return Result.fail(nextTr);
        const nxt = lines[idx];
        if (nxt === undefined || nxt.indent <= seqIndent)
          items.push({ kind: "null" });
        else {
          const val = parseBlock(seqIndent + 1, depth + 1);
          if (Result.isFailure(val)) return Result.fail(val.failure);
          items.push(val.success);
        }
        continue;
      }
      const split = splitMapping(after, ln.lineNo);
      if (Result.isFailure(split)) return Result.fail(split.failure);
      if (split.success !== undefined) {
        const mapped = parseMapWithFirst(
          itemIndent,
          split.success,
          ln.lineNo,
          depth + 1
        );
        if (Result.isFailure(mapped)) return Result.fail(mapped.failure);
        items.push(mapped.success);
        continue;
      }
      const val = parseInline(after, seqIndent, ln.lineNo, depth + 1);
      if (Result.isFailure(val)) return Result.fail(val.failure);
      items.push(val.success);
    }
    return Result.succeed({ kind: "array", items });
  };

  const parseMapWithFirst = (
    mapIndent: number,
    first: { readonly key: string; readonly rest: string },
    firstLine: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    const entries: Array<readonly [string, StrictDocNode]> = [];
    const seen = new Set<string>();
    const addEntry = (
      key: string,
      rest: string,
      lineNo: number
    ): Result.Result<void, ExtractErr> => {
      if (seen.has(key))
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(lineNo)}: duplicate YAML key '${key}'`
        );
      seen.add(key);
      if (rest === "" || sStarts(rest, "#")) {
        const nextTr = skipTrivia();
        if (nextTr !== undefined) return Result.fail(nextTr);
        const nxt = lines[idx];
        if (nxt === undefined || nxt.indent <= mapIndent) {
          entries.push([key, { kind: "null" }]);
          return Result.succeed(undefined);
        }
        const val = parseBlock(nxt.indent, depth + 1);
        if (Result.isFailure(val)) return Result.fail(val.failure);
        entries.push([key, val.success]);
        return Result.succeed(undefined);
      }
      const val = parseInline(rest, mapIndent, lineNo, depth + 1);
      if (Result.isFailure(val)) return Result.fail(val.failure);
      entries.push([key, val.success]);
      return Result.succeed(undefined);
    };
    const fRes = addEntry(first.key, first.rest, firstLine);
    if (Result.isFailure(fRes)) return Result.fail(fRes.failure);
    while (idx < lines.length) {
      const tr = skipTrivia();
      if (tr !== undefined) return Result.fail(tr);
      const ln = lines[idx];
      if (ln === undefined || ln.indent < mapIndent) break;
      if (ln.indent > mapIndent)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(ln.lineNo)}: unexpected indentation in YAML mapping`
        );
      const split = splitMapping(ln.content, ln.lineNo);
      if (Result.isFailure(split)) return Result.fail(split.failure);
      if (split.success === undefined)
        return eFail(
          "strict-format-violation",
          `${sourcePath}:${String(ln.lineNo)}: expected YAML mapping entry`
        );
      idx += 1;
      const eRes = addEntry(split.success.key, split.success.rest, ln.lineNo);
      if (Result.isFailure(eRes)) return Result.fail(eRes.failure);
    }
    return Result.succeed({ kind: "object", entries });
  };

  const parseMap = (
    mapIndent: number,
    depth: number
  ): Result.Result<StrictDocNode, ExtractErr> => {
    const ln = lines[idx];
    if (ln === undefined)
      return Result.succeed({ kind: "object", entries: [] });
    const split = splitMapping(ln.content, ln.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success === undefined)
      return eFail(
        "strict-format-violation",
        `${sourcePath}:${String(ln.lineNo)}: expected YAML mapping entry`
      );
    idx += 1;
    return parseMapWithFirst(mapIndent, split.success, ln.lineNo, depth);
  };

  const initTr = skipTrivia();
  if (initTr !== undefined) return Result.fail(initTr);
  if (idx >= lines.length)
    return eFail(
      "strict-format-violation",
      `${sourcePath}: YAML document is empty`
    );
  const root = parseBlock(0, 0);
  if (Result.isFailure(root)) return Result.fail(root.failure);
  const tailTr = skipTrivia();
  if (tailTr !== undefined) return Result.fail(tailTr);
  if (idx < lines.length)
    return eFail(
      "strict-format-violation",
      `${sourcePath}:${String(lines[idx]?.lineNo ?? 1)}: trailing YAML content after document root`
    );
  return root;
};

const getObjEntry = (
  node: StrictDocNode,
  key: string
): StrictDocNode | undefined => {
  if (node.kind !== "object") return undefined;
  const found = Arr.findFirst(node.entries, ([k]) => k === key);
  return Option.isSome(found) ? found.value[1] : undefined;
};

const docNodeToConst = (
  node: StrictDocNode,
  sourcePath: string
): Result.Result<
  { readonly value: ConstantValue; readonly declaredType: DeclaredTypeTag },
  ExtractErr
> => {
  switch (node.kind) {
    case "int":
      return Result.succeed({
        value: { kind: "int", value: node.value },
        declaredType: { kind: "int", signed: true, width: "any", raw: "int" },
      });
    case "float":
      return Result.succeed({
        value: { kind: "float", value: node.value },
        declaredType: { kind: "float", width: 64, raw: "float" },
      });
    case "bool":
      return Result.succeed({
        value: { kind: "bool", value: node.value },
        declaredType: { kind: "bool", raw: "bool" },
      });
    case "string":
      return Result.succeed({
        value: { kind: "string", value: node.value },
        declaredType: { kind: "string", raw: "string" },
      });
    case "bytes":
      return Result.succeed({
        value: { kind: "bytes", hex: node.hex },
        declaredType: {
          kind: "bytes",
          length: node.hex.length / 2,
          raw: "bytes",
        },
      });
    case "null":
      return Result.succeed({
        value: { kind: "null" },
        declaredType: { kind: "null", raw: "null" },
      });
    case "object": {
      const b64 = getObjEntry(node, "$bytes");
      if (
        node.entries.length === 1 &&
        b64 !== undefined &&
        b64.kind === "string"
      ) {
        const decoded = decodeBase64Strict(b64.value);
        if (Result.isFailure(decoded))
          return eFail(
            "strict-format-violation",
            `${sourcePath}: ${decoded.failure}`
          );
        return Result.succeed({
          value: { kind: "bytes", hex: bytesToHex(decoded.success) },
          declaredType: {
            kind: "bytes",
            length: decoded.success.length,
            raw: "bytes",
          },
        });
      }
      return eFail(
        "unevaluable-source",
        `${sourcePath}: object value is not a supported scalar constant`
      );
    }
    case "array":
      return eFail(
        "unevaluable-source",
        `${sourcePath}: array value is not a scalar constant`
      );
  }
};

const parseDocSchemaType = (
  node: StrictDocNode,
  root: StrictDocNode,
  sourcePath: string,
  depth: number
): Result.Result<
  {
    readonly type: SchemaType;
    readonly nullable: boolean;
    readonly optional: boolean;
    readonly hasDefault: boolean;
    readonly defaultValue?: ConstantValue;
  },
  ExtractErr
> => {
  if (depth > MAX_XLS_DEPTH)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: schema nesting depth exceeded`
    );
  if (node.kind !== "object")
    return eFail(
      "unevaluable-source",
      `${sourcePath}: schema descriptor must be an object`
    );
  const ref = getObjEntry(node, "$ref");
  if (ref !== undefined) {
    if (ref.kind !== "string" || !sStarts(ref.value, "#/"))
      return eFail(
        "unevaluable-source",
        `${sourcePath}: external or invalid $ref '${ref.kind === "string" ? ref.value : ""}'`
      );
    let cur: StrictDocNode = root;
    for (const seg of Str.split("/")(sSlice(ref.value, 2))) {
      const unesc = Str.replaceAll("~0", "~")(Str.replaceAll("~1", "/")(seg));
      const next = getObjEntry(cur, unesc);
      if (next === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: unresolved $ref '${ref.value}'`
        );
      cur = next;
    }
    return parseDocSchemaType(cur, root, sourcePath, depth + 1);
  }
  const nullableNode = getObjEntry(node, "nullable");
  let nullable = nullableNode?.kind === "bool" ? nullableNode.value : false;
  const optNode = getObjEntry(node, "optional");
  const optional = optNode?.kind === "bool" ? optNode.value : false;
  const defNode = getObjEntry(node, "default");
  let hasDefault = false;
  let defaultValue: ConstantValue | undefined;
  if (defNode !== undefined) {
    const dc = docNodeToConst(defNode, sourcePath);
    if (Result.isFailure(dc)) return Result.fail(dc.failure);
    hasDefault = true;
    defaultValue = dc.success.value;
  }
  const constNode = getObjEntry(node, "const");
  if (constNode !== undefined) {
    const cv = docNodeToConst(constNode, sourcePath);
    if (Result.isFailure(cv)) return Result.fail(cv.failure);
    return Result.succeed({
      type: { kind: "literal", value: cv.success.value },
      nullable: nullable || cv.success.value.kind === "null",
      optional,
      hasDefault,
      ...(defaultValue === undefined ? {} : { defaultValue }),
    });
  }
  const enumNode = getObjEntry(node, "enum");
  if (enumNode !== undefined) {
    const parsed = docNodeToEnum(enumNode, sourcePath);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
    return Result.succeed({
      type: {
        kind: "enum",
        tagging: parsed.success.tagging,
        variants: parsed.success.variants,
      },
      nullable,
      optional,
      hasDefault,
      ...(defaultValue === undefined ? {} : { defaultValue }),
    });
  }
  const typeNode = getObjEntry(node, "type");
  let typeName: string | undefined;
  if (typeNode?.kind === "string") {
    typeName = typeNode.value;
  } else if (typeNode?.kind === "array") {
    const nonNull: Array<string> = [];
    for (const item of typeNode.items) {
      if (item.kind !== "string")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: schema type array must contain strings`
        );
      if (item.value === "null") nullable = true;
      else nonNull.push(item.value);
    }
    if (nonNull.length === 1 && nonNull[0] !== undefined) typeName = nonNull[0];
    else if (nonNull.length === 0) typeName = "null";
    else
      return eFail(
        "unevaluable-source",
        `${sourcePath}: multi-type schema union not supported`
      );
  }
  if (typeName === undefined)
    return eFail(
      "unevaluable-source",
      `${sourcePath}: schema object missing 'type'`
    );
  const base = (t: SchemaType) =>
    Result.succeed({
      type: t,
      nullable,
      optional,
      hasDefault,
      ...(defaultValue === undefined ? {} : { defaultValue }),
    });
  if (typeName === "string") return base({ kind: "string" });
  if (typeName === "boolean" || typeName === "bool")
    return base({ kind: "bool" });
  if (typeName === "bytes") return base({ kind: "bytes" });
  if (typeName === "null") return base({ kind: "null" });
  if (typeName === "number") return base({ kind: "number" });
  if (typeName === "integer" || typeName === "int")
    return base({ kind: "int", signed: true, width: "any" });
  if (typeName === "f32" || typeName === "f64" || typeName === "float")
    return base({ kind: "float", width: typeName === "f32" ? 32 : 64 });
  const rustInt = RUST_INT_INFO.get(typeName);
  if (rustInt !== undefined)
    return base({ kind: "int", signed: rustInt.signed, width: rustInt.width });
  if (typeName === "array") {
    const prefixItems = getObjEntry(node, "prefixItems");
    if (prefixItems?.kind === "array") {
      const elems: Array<SchemaType> = [];
      for (const pi of prefixItems.items) {
        const er = parseDocSchemaType(pi, root, sourcePath, depth + 1);
        if (Result.isFailure(er)) return Result.fail(er.failure);
        elems.push(er.success.type);
      }
      return base({ kind: "tuple", elements: elems });
    }
    const items = getObjEntry(node, "items");
    if (items === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: array schema missing 'items'`
      );
    const ir = parseDocSchemaType(items, root, sourcePath, depth + 1);
    if (Result.isFailure(ir)) return Result.fail(ir.failure);
    return base({ kind: "array", element: ir.success.type });
  }
  if (typeName === "map") {
    const valNode =
      getObjEntry(node, "values") ?? getObjEntry(node, "additionalProperties");
    if (valNode === undefined)
      return eFail(
        "unevaluable-source",
        `${sourcePath}: map schema missing 'values'`
      );
    const vr = parseDocSchemaType(valNode, root, sourcePath, depth + 1);
    if (Result.isFailure(vr)) return Result.fail(vr.failure);
    return base({
      kind: "map",
      key: { kind: "string" },
      value: vr.success.type,
    });
  }
  if (typeName === "object") {
    const props = getObjEntry(node, "properties");
    if (props === undefined || props.kind !== "object")
      return eFail(
        "unevaluable-source",
        `${sourcePath}: object schema missing 'properties' map`
      );
    const reqNode = getObjEntry(node, "required");
    const requiredSet = new Set<string>();
    if (reqNode !== undefined) {
      if (reqNode.kind !== "array")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: schema 'required' must be an array`
        );
      for (const r of reqNode.items) {
        if (r.kind !== "string")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: schema 'required' entries must be strings`
          );
        requiredSet.add(r.value);
      }
    }
    const orderNode = getObjEntry(node, "order");
    const fieldMap = new Map<string, StrictDocNode>(props.entries);
    const orderedKeys: Array<string> = [];
    if (orderNode !== undefined) {
      if (orderNode.kind !== "array")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: schema 'order' must be an array`
        );
      for (const ok of orderNode.items) {
        if (ok.kind !== "string")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: schema 'order' entries must be strings`
          );
        orderedKeys.push(ok.value);
      }
    } else {
      for (const [k] of props.entries) orderedKeys.push(k);
    }
    const fields: Array<SchemaField> = [];
    for (const key of orderedKeys) {
      const fNode = fieldMap.get(key);
      if (fNode === undefined) continue;
      const fr = parseDocSchemaType(fNode, root, sourcePath, depth + 1);
      if (Result.isFailure(fr)) return Result.fail(fr.failure);
      const isReq =
        reqNode === undefined ? !fr.success.optional : requiredSet.has(key);
      fields.push({
        wireName: key,
        sourceName: key,
        type: fr.success.type,
        optional: !isReq || fr.success.optional,
        nullable: fr.success.nullable,
        hasDefault: fr.success.hasDefault,
        ...(fr.success.defaultValue === undefined
          ? {}
          : { defaultValue: fr.success.defaultValue }),
      });
    }
    return base({ kind: "object", fields });
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: unsupported schema type '${typeName}'`
  );
};

const docNodeToEnum = (
  node: StrictDocNode,
  sourcePath: string
): Result.Result<
  {
    readonly tagging: EnumTagging;
    readonly variants: ReadonlyArray<EnumVariant>;
    readonly duplicateNotes: ReadonlyArray<string>;
  },
  ExtractErr
> => {
  const variants: Array<EnumVariant> = [];
  const duplicateNotes: Array<string> = [];
  const seenKeys = new Set<string>();
  const seenVals = new Set<string>();
  if (node.kind === "array") {
    let mode: "int" | "string" | undefined;
    for (const item of node.items) {
      if (item.kind === "string") {
        if (mode === "int")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: mixed string/int enum list`
          );
        mode = "string";
        if (seenKeys.has(item.value))
          duplicateNotes.push(`duplicate enum variant '${item.value}'`);
        seenKeys.add(item.value);
        variants.push({
          sourceName: item.value,
          wireKey: item.value,
          valueKind: "wire-name",
          stringValue: item.value,
          payloadKind: "unit",
        });
      } else if (item.kind === "int") {
        if (mode === "string")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: mixed string/int enum list`
          );
        mode = "int";
        if (seenVals.has(item.value))
          duplicateNotes.push(`duplicate enum discriminant ${item.value}`);
        seenVals.add(item.value);
        variants.push({
          sourceName: item.value,
          wireKey: item.value,
          valueKind: "int",
          discriminant: item.value,
          payloadKind: "unit",
        });
      } else {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: enum list entries must be string or int`
        );
      }
    }
    if (variants.length === 0)
      return eFail("unevaluable-source", `${sourcePath}: empty enum list`);
    return Result.succeed({
      tagging: { kind: "unit" },
      variants,
      duplicateNotes,
    });
  }
  if (node.kind === "object") {
    const schemaEnum = getObjEntry(node, "enum");
    if (schemaEnum !== undefined && node.entries.length <= 2)
      return docNodeToEnum(schemaEnum, sourcePath);
    let mode: "int" | "string" | undefined;
    for (const [k, v] of node.entries) {
      if (seenKeys.has(k)) duplicateNotes.push(`duplicate enum key '${k}'`);
      seenKeys.add(k);
      if (v.kind === "int") {
        if (mode === "string")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: mixed int/string enum map`
          );
        mode = "int";
        if (seenVals.has(`i:${v.value}`))
          duplicateNotes.push(
            `duplicate enum discriminant ${v.value} on '${k}'`
          );
        seenVals.add(`i:${v.value}`);
        variants.push({
          sourceName: k,
          wireKey: k,
          valueKind: "int",
          discriminant: v.value,
          payloadKind: "unit",
        });
      } else if (v.kind === "string") {
        if (mode === "int")
          return eFail(
            "unevaluable-source",
            `${sourcePath}: mixed int/string enum map`
          );
        mode = "string";
        if (seenVals.has(`s:${v.value}`))
          duplicateNotes.push(
            `duplicate enum string value '${v.value}' on '${k}'`
          );
        seenVals.add(`s:${v.value}`);
        variants.push({
          sourceName: k,
          wireKey: v.value,
          valueKind: "string",
          stringValue: v.value,
          payloadKind: "unit",
        });
      } else {
        return eFail(
          "unevaluable-source",
          `${sourcePath}: enum map value for '${k}' must be int or string`
        );
      }
    }
    if (variants.length === 0)
      return eFail("unevaluable-source", `${sourcePath}: empty enum map`);
    return Result.succeed({
      tagging: { kind: "unit" },
      variants,
      duplicateNotes,
    });
  }
  return eFail(
    "unevaluable-source",
    `${sourcePath}: enum must be a list or map`
  );
};

const traverseDocPath = (
  root: StrictDocNode,
  segs: ReadonlyArray<PathSegment>,
  sourcePath: string
): Result.Result<StrictDocNode, ExtractErr> => {
  let cur: StrictDocNode = root;
  for (const seg of segs) {
    if (seg.kind === "key") {
      if (cur.kind !== "object")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: selector key '${seg.key}' cannot traverse '${cur.kind}'`
        );
      const next = getObjEntry(cur, seg.key);
      if (next === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: selector key '${seg.key}' not found`
        );
      cur = next;
    } else {
      if (cur.kind !== "array")
        return eFail(
          "unevaluable-source",
          `${sourcePath}: selector index '[${String(seg.index)}]' cannot traverse '${cur.kind}'`
        );
      const next = cur.items[seg.index];
      if (next === undefined)
        return eFail(
          "unevaluable-source",
          `${sourcePath}: selector index '[${String(seg.index)}]' out of bounds`
        );
      cur = next;
    }
  }
  return Result.succeed(cur);
};

const extractStructuredItem = (
  format: "json" | "yaml",
  source: string,
  sourcePath: string,
  selector: string,
  kind: CrossLanguageItemKind
): Result.Result<ExtractedItem, ExtractErr> => {
  const segsRes = parseJsonPathSelector(selector);
  if (Result.isFailure(segsRes))
    return eFail(
      "unevaluable-source",
      `${sourcePath}: ${segsRes.failure.message}`
    );
  let root: StrictDocNode;
  if (format === "json") {
    const parsed = parseExactJsonDocument(source);
    if (Result.isFailure(parsed))
      return eFail(
        "strict-format-violation",
        `${sourcePath}: ${parsed.failure.message}`
      );
    root = exactJsonToDocNode(parsed.success);
  } else {
    const parsed = parseStrictYamlDocument(source, sourcePath);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
    root = parsed.success;
  }
  const targetRes = traverseDocPath(root, segsRes.success, sourcePath);
  if (Result.isFailure(targetRes)) return Result.fail(targetRes.failure);
  const target = targetRes.success;
  const declId = `$${Arr.join(
    Arr.map(segsRes.success, (s) =>
      s.kind === "key" ? `[${canonicalJson(s.key)}]` : `[${String(s.index)}]`
    ),
    ""
  )}`;
  if (kind === "constant") {
    const c = docNodeToConst(target, sourcePath);
    if (Result.isFailure(c)) return Result.fail(c.failure);
    return Result.succeed({
      kind: "constant",
      value: c.success.value,
      declaredType: c.success.declaredType,
      declId,
    });
  }
  if (kind === "enum") {
    const e = docNodeToEnum(target, sourcePath);
    if (Result.isFailure(e)) return Result.fail(e.failure);
    return Result.succeed({
      kind: "enum",
      tagging: e.success.tagging,
      variants: e.success.variants,
      duplicateNotes: e.success.duplicateNotes,
      declId,
    });
  }
  const s = parseDocSchemaType(target, root, sourcePath, 0);
  if (Result.isFailure(s)) return Result.fail(s.failure);
  return Result.succeed({ kind: "schema", schema: s.success.type, declId });
};

const extractItemBinding = (
  binding: CrossLanguageBinding,
  source: string,
  kind: CrossLanguageItemKind
): Result.Result<ExtractedItem, ExtractErr> => {
  switch (binding.language) {
    case "rust":
      return extractRustItem(
        source,
        binding.sourcePath,
        binding.selector,
        kind
      );
    case "typescript":
      return extractTsItem(source, binding.sourcePath, binding.selector, kind);
    case "json":
      return extractStructuredItem(
        "json",
        source,
        binding.sourcePath,
        binding.selector,
        kind
      );
    case "yaml":
      return extractStructuredItem(
        "yaml",
        source,
        binding.sourcePath,
        binding.selector,
        kind
      );
  }
};

const constValuesEqual = (a: ConstantValue, b: ConstantValue): boolean => {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "null":
      return true;
    case "bool":
      return b.kind === "bool" && a.value === b.value;
    case "string":
      return b.kind === "string" && a.value === b.value;
    case "bytes":
      return b.kind === "bytes" && a.hex === b.hex;
    case "int":
      return b.kind === "int" && BigInt(a.value) === BigInt(b.value);
    case "float":
      return b.kind === "float" && a.value === b.value;
  }
};

const compareConstants = (
  itemId: string,
  ref: Extract<ExtractedItem, { readonly kind: "constant" }>,
  cand: Extract<ExtractedItem, { readonly kind: "constant" }>,
  candBinding: CrossLanguageBinding,
  strictTypeWidth: boolean
): ReadonlyArray<CrossLanguageSchemaFinding> => {
  const findings: Array<CrossLanguageSchemaFinding> = [];
  const mk = (
    code: CrossLanguageViolationCode,
    message: string
  ): CrossLanguageSchemaFinding => ({
    code,
    itemId,
    language: candBinding.language,
    sourcePath: candBinding.sourcePath,
    selector: candBinding.selector,
    message,
  });
  if (ref.value.kind !== cand.value.kind) {
    findings.push(
      mk(
        "constant-type-mismatch",
        `Constant kind mismatch: expected ${ref.value.kind} (${ref.declaredType.raw}), got ${cand.value.kind} (${cand.declaredType.raw})`
      )
    );
    return findings;
  }
  if (ref.value.kind === "int" && cand.value.kind === "int") {
    const refVal = BigInt(ref.value.value);
    const candVal = BigInt(cand.value.value);
    const refIsTsNumber = ref.declaredType.kind === "number";
    const candIsTsNumber = cand.declaredType.kind === "number";
    const refBigOutsideSafe =
      refVal < MIN_SAFE_INT_BIG || refVal > MAX_SAFE_INT_BIG;
    const candBigOutsideSafe =
      candVal < MIN_SAFE_INT_BIG || candVal > MAX_SAFE_INT_BIG;
    if (
      (candIsTsNumber && (refBigOutsideSafe || candBigOutsideSafe)) ||
      (refIsTsNumber && (refBigOutsideSafe || candBigOutsideSafe))
    ) {
      findings.push(
        mk(
          "constant-type-mismatch",
          `Integer ${refBigOutsideSafe ? ref.value.value : cand.value.value} cannot be represented exactly as TypeScript number; use bigint`
        )
      );
      return findings;
    }
    if (
      strictTypeWidth &&
      ref.declaredType.kind === "int" &&
      cand.declaredType.kind === "int" &&
      (ref.declaredType.signed !== cand.declaredType.signed ||
        ref.declaredType.width !== cand.declaredType.width)
    ) {
      findings.push(
        mk(
          "constant-type-mismatch",
          `Integer type mismatch: expected ${ref.declaredType.raw}, got ${cand.declaredType.raw}`
        )
      );
      return findings;
    }
    if (strictTypeWidth && ref.declaredType.raw !== cand.declaredType.raw) {
      findings.push(
        mk(
          "constant-type-mismatch",
          `Declared constant type mismatch: expected ${ref.declaredType.raw}, got ${cand.declaredType.raw}`
        )
      );
      return findings;
    }
  }
  if (
    strictTypeWidth &&
    ref.value.kind === "float" &&
    cand.value.kind === "float" &&
    ref.declaredType.kind === "float" &&
    cand.declaredType.kind === "float" &&
    ref.declaredType.width !== cand.declaredType.width
  ) {
    findings.push(
      mk(
        "constant-type-mismatch",
        `Float width mismatch: expected f${String(ref.declaredType.width)}, got f${String(cand.declaredType.width)}`
      )
    );
    return findings;
  }
  if (!constValuesEqual(ref.value, cand.value)) {
    findings.push(
      mk(
        "constant-value-mismatch",
        `Constant value mismatch: expected ${canonicalJson(ref.value)}, got ${canonicalJson(cand.value)}`
      )
    );
  }
  return findings;
};

const taggingsEqual = (a: EnumTagging, b: EnumTagging): boolean => {
  if (a.kind !== b.kind) return false;
  if (a.kind === "internal" && b.kind === "internal") return a.tag === b.tag;
  if (a.kind === "adjacent" && b.kind === "adjacent")
    return a.tag === b.tag && a.content === b.content;
  return true;
};

const compareSchemas = (
  itemId: string,
  ref: SchemaType,
  cand: SchemaType,
  candBinding: CrossLanguageBinding,
  fieldPath: string,
  ordered: boolean,
  strictTypeWidth: boolean
): ReadonlyArray<CrossLanguageSchemaFinding> => {
  const out: Array<CrossLanguageSchemaFinding> = [];
  const mk = (
    code: CrossLanguageViolationCode,
    message: string,
    fp = fieldPath
  ): CrossLanguageSchemaFinding => ({
    code,
    itemId,
    language: candBinding.language,
    sourcePath: candBinding.sourcePath,
    selector: candBinding.selector,
    ...(fp === "" ? {} : { fieldPath: fp }),
    message,
  });

  if (ref.kind === "number" && (cand.kind === "float" || cand.kind === "int")) {
    if (
      cand.kind === "int" &&
      (cand.width === 64 || cand.width === 128 || cand.width === "any")
    ) {
      out.push(
        mk(
          "schema-field-type-mismatch",
          `TypeScript number cannot represent full ${cand.width === "any" ? "bigint" : `i/u${String(cand.width)}`} range`
        )
      );
    }
    return out;
  }
  if (cand.kind === "number" && (ref.kind === "float" || ref.kind === "int")) {
    if (
      ref.kind === "int" &&
      (ref.width === 64 || ref.width === 128 || ref.width === "any")
    ) {
      out.push(
        mk(
          "schema-field-type-mismatch",
          `TypeScript number cannot represent full ${ref.width === "any" ? "bigint" : `i/u${String(ref.width)}`} range`
        )
      );
    }
    return out;
  }
  if (ref.kind !== cand.kind) {
    out.push(
      mk(
        "schema-field-type-mismatch",
        `Field type mismatch: expected ${ref.kind}, got ${cand.kind}`
      )
    );
    return out;
  }
  if (ref.kind === "int" && cand.kind === "int") {
    if (
      strictTypeWidth &&
      (ref.signed !== cand.signed || ref.width !== cand.width)
    ) {
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Integer type mismatch: expected ${ref.signed ? "i" : "u"}${String(ref.width)}, got ${cand.signed ? "i" : "u"}${String(cand.width)}`
        )
      );
    }
    return out;
  }
  if (ref.kind === "float" && cand.kind === "float") {
    if (strictTypeWidth && ref.width !== cand.width)
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Float width mismatch: expected f${String(ref.width)}, got f${String(cand.width)}`
        )
      );
    return out;
  }
  if (ref.kind === "bytes" && cand.kind === "bytes") {
    if (
      ref.length !== undefined &&
      cand.length !== undefined &&
      ref.length !== cand.length
    )
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Byte length mismatch: expected ${String(ref.length)}, got ${String(cand.length)}`
        )
      );
    return out;
  }
  if (ref.kind === "array" && cand.kind === "array")
    return compareSchemas(
      itemId,
      ref.element,
      cand.element,
      candBinding,
      `${fieldPath}[]`,
      ordered,
      strictTypeWidth
    );
  if (ref.kind === "fixed-array" && cand.kind === "fixed-array") {
    if (ref.length !== cand.length)
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Fixed array length mismatch: expected ${String(ref.length)}, got ${String(cand.length)}`
        )
      );
    out.push(
      ...compareSchemas(
        itemId,
        ref.element,
        cand.element,
        candBinding,
        `${fieldPath}[]`,
        ordered,
        strictTypeWidth
      )
    );
    return out;
  }
  if (ref.kind === "tuple" && cand.kind === "tuple") {
    if (ref.elements.length !== cand.elements.length) {
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Tuple arity mismatch: expected ${String(ref.elements.length)}, got ${String(cand.elements.length)}`
        )
      );
      return out;
    }
    for (let i = 0; i < ref.elements.length; i += 1) {
      const re = ref.elements[i];
      const ce = cand.elements[i];
      if (re !== undefined && ce !== undefined)
        out.push(
          ...compareSchemas(
            itemId,
            re,
            ce,
            candBinding,
            `${fieldPath}[${String(i)}]`,
            ordered,
            strictTypeWidth
          )
        );
    }
    return out;
  }
  if (ref.kind === "map" && cand.kind === "map") {
    out.push(
      ...compareSchemas(
        itemId,
        ref.key,
        cand.key,
        candBinding,
        `${fieldPath}<key>`,
        ordered,
        strictTypeWidth
      )
    );
    out.push(
      ...compareSchemas(
        itemId,
        ref.value,
        cand.value,
        candBinding,
        `${fieldPath}<value>`,
        ordered,
        strictTypeWidth
      )
    );
    return out;
  }
  if (ref.kind === "literal" && cand.kind === "literal") {
    if (!constValuesEqual(ref.value, cand.value))
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Literal mismatch: expected ${canonicalJson(ref.value)}, got ${canonicalJson(cand.value)}`
        )
      );
    return out;
  }
  if (ref.kind === "enum" && cand.kind === "enum") {
    return compareEnums(
      itemId,
      {
        kind: "enum",
        tagging: ref.tagging,
        variants: ref.variants,
        duplicateNotes: [],
        declId: "",
      },
      {
        kind: "enum",
        tagging: cand.tagging,
        variants: cand.variants,
        duplicateNotes: [],
        declId: "",
      },
      candBinding,
      ordered,
      strictTypeWidth
    );
  }
  if (ref.kind === "union" && cand.kind === "union") {
    if (ref.members.length !== cand.members.length) {
      out.push(
        mk(
          "schema-field-type-mismatch",
          `Union arity mismatch: expected ${String(ref.members.length)}, got ${String(cand.members.length)}`
        )
      );
      return out;
    }
    for (let i = 0; i < ref.members.length; i += 1) {
      const rm = ref.members[i];
      const cm = cand.members[i];
      if (rm !== undefined && cm !== undefined)
        out.push(
          ...compareSchemas(
            itemId,
            rm,
            cm,
            candBinding,
            `${fieldPath}|${String(i)}`,
            ordered,
            strictTypeWidth
          )
        );
    }
    return out;
  }
  if (ref.kind === "object" && cand.kind === "object") {
    const refMap = new Map(
      Arr.map(ref.fields, (f) => [f.wireName, f] as const)
    );
    const candMap = new Map(
      Arr.map(cand.fields, (f) => [f.wireName, f] as const)
    );
    const commonRefOrder: Array<string> = [];
    const commonCandOrder: Array<string> = [];
    for (const f of ref.fields) {
      if (!candMap.has(f.wireName))
        out.push(
          mk(
            "schema-missing-field",
            `Missing field '${f.wireName}'`,
            fieldPath === "" ? f.wireName : `${fieldPath}.${f.wireName}`
          )
        );
      else commonRefOrder.push(f.wireName);
    }
    for (const f of cand.fields) {
      if (!refMap.has(f.wireName))
        out.push(
          mk(
            "schema-extra-field",
            `Extra field '${f.wireName}'`,
            fieldPath === "" ? f.wireName : `${fieldPath}.${f.wireName}`
          )
        );
      else commonCandOrder.push(f.wireName);
    }
    if (ordered && commonRefOrder.length === commonCandOrder.length) {
      for (let i = 0; i < commonRefOrder.length; i += 1) {
        if (commonRefOrder[i] !== commonCandOrder[i]) {
          out.push(
            mk(
              "schema-field-order-mismatch",
              `Field order mismatch: expected [${Arr.join(commonRefOrder, ", ")}], got [${Arr.join(commonCandOrder, ", ")}]`
            )
          );
          break;
        }
      }
    }
    for (const key of sortStrings(commonRefOrder)) {
      const rf = refMap.get(key);
      const cf = candMap.get(key);
      if (rf === undefined || cf === undefined) continue;
      const fp = fieldPath === "" ? key : `${fieldPath}.${key}`;
      if (rf.optional !== cf.optional || rf.nullable !== cf.nullable) {
        out.push(
          mk(
            "schema-optional-nullable-mismatch",
            `Field '${fp}' nullability/optionality mismatch: expected optional=${String(rf.optional)} nullable=${String(rf.nullable)}, got optional=${String(cf.optional)} nullable=${String(cf.nullable)}`,
            fp
          )
        );
      }
      if (
        rf.hasDefault !== cf.hasDefault ||
        (rf.hasDefault &&
          cf.hasDefault &&
          rf.defaultValue !== undefined &&
          cf.defaultValue !== undefined &&
          !constValuesEqual(rf.defaultValue, cf.defaultValue))
      ) {
        out.push(
          mk(
            "schema-default-mismatch",
            `Field '${fp}' default mismatch: expected ${rf.hasDefault && rf.defaultValue !== undefined ? canonicalJson(rf.defaultValue) : "<none>"}, got ${cf.hasDefault && cf.defaultValue !== undefined ? canonicalJson(cf.defaultValue) : "<none>"}`,
            fp
          )
        );
      }
      out.push(
        ...compareSchemas(
          itemId,
          rf.type,
          cf.type,
          candBinding,
          fp,
          ordered,
          strictTypeWidth
        )
      );
    }
  }
  return out;
};

const compareEnums = (
  itemId: string,
  ref: Extract<ExtractedItem, { readonly kind: "enum" }>,
  cand: Extract<ExtractedItem, { readonly kind: "enum" }>,
  candBinding: CrossLanguageBinding,
  ordered: boolean,
  strictTypeWidth: boolean
): ReadonlyArray<CrossLanguageSchemaFinding> => {
  const out: Array<CrossLanguageSchemaFinding> = [];
  const mk = (
    code: CrossLanguageViolationCode,
    message: string
  ): CrossLanguageSchemaFinding => ({
    code,
    itemId,
    language: candBinding.language,
    sourcePath: candBinding.sourcePath,
    selector: candBinding.selector,
    message,
  });
  for (const d of cand.duplicateNotes)
    out.push(
      mk(
        "enum-duplicate-variant",
        `Enum duplicate in ${candBinding.sourcePath}: ${d}`
      )
    );
  if (!taggingsEqual(ref.tagging, cand.tagging)) {
    out.push(
      mk(
        "enum-tagging-mismatch",
        `Enum tagging mismatch: expected ${canonicalJson(ref.tagging)}, got ${canonicalJson(cand.tagging)}`
      )
    );
  }
  const refByWire = new Map<string, EnumVariant>();
  for (const v of ref.variants)
    if (!refByWire.has(v.wireKey)) refByWire.set(v.wireKey, v);
  const candByWire = new Map<string, EnumVariant>();
  for (const v of cand.variants)
    if (!candByWire.has(v.wireKey)) candByWire.set(v.wireKey, v);

  const missing: Array<EnumVariant> = [];
  const extra: Array<EnumVariant> = [];
  for (const [wire, rv] of refByWire) {
    const cv = candByWire.get(wire);
    if (cv === undefined) {
      missing.push(rv);
      continue;
    }
    if (
      rv.discriminant !== undefined &&
      cv.discriminant !== undefined &&
      BigInt(rv.discriminant) !== BigInt(cv.discriminant)
    ) {
      out.push(
        mk(
          "enum-renumbered-variant",
          `Variant '${wire}' renumbered: expected ${rv.discriminant}, got ${cv.discriminant}`
        )
      );
    }
    if (rv.payload !== undefined && cv.payload !== undefined) {
      out.push(
        ...compareSchemas(
          itemId,
          rv.payload,
          cv.payload,
          candBinding,
          wire,
          ordered,
          strictTypeWidth
        )
      );
    } else if (rv.payload !== undefined || cv.payload !== undefined) {
      const only = rv.payload ?? cv.payload;
      const isEmptyInternallyTagged =
        ref.tagging.kind === "internal" &&
        cand.tagging.kind === "internal" &&
        only?.kind === "object" &&
        only.fields.length === 0;
      if (!isEmptyInternallyTagged) {
        out.push(
          mk(
            "schema-field-type-mismatch",
            `Variant '${wire}' payload presence mismatch`
          )
        );
      }
    }
  }
  for (const [wire, cv] of candByWire) {
    if (!refByWire.has(wire)) extra.push(cv);
  }

  const matchedMissing = new Set<string>();
  const matchedExtra = new Set<string>();
  for (const mv of missing) {
    for (const ev of extra) {
      if (matchedExtra.has(ev.wireKey)) continue;
      const sameSource = mv.sourceName === ev.sourceName;
      const sameDisc =
        mv.discriminant !== undefined &&
        ev.discriminant !== undefined &&
        BigInt(mv.discriminant) === BigInt(ev.discriminant);
      if (sameSource || sameDisc) {
        matchedMissing.add(mv.wireKey);
        matchedExtra.add(ev.wireKey);
        out.push(
          mk(
            "enum-renamed-variant",
            `Variant renamed: expected '${mv.wireKey}', got '${ev.wireKey}'${sameDisc ? ` (discriminant ${mv.discriminant})` : ""}`
          )
        );
        break;
      }
    }
  }
  for (const mv of missing) {
    if (!matchedMissing.has(mv.wireKey))
      out.push(
        mk("enum-missing-variant", `Missing enum variant '${mv.wireKey}'`)
      );
  }
  for (const ev of extra) {
    if (!matchedExtra.has(ev.wireKey))
      out.push(mk("enum-extra-variant", `Extra enum variant '${ev.wireKey}'`));
  }
  return out;
};

const canonicalBindingSortKey = (b: CrossLanguageBinding): string =>
  canonicalJson([b.language, b.sourcePath, b.selector, b.id ?? ""]);

const canonicalItemObj = (item: CrossLanguageSchemaItem) => ({
  itemId: item.itemId,
  kind: item.kind,
  ...(item.ordered === undefined ? {} : { ordered: item.ordered }),
  ...(item.strictTypeWidth === undefined
    ? {}
    : { strictTypeWidth: item.strictTypeWidth }),
  bindings: Arr.map(
    kit.sortBy(item.bindings, canonicalBindingSortKey),
    (b) => ({
      ...(b.id === undefined ? {} : { id: b.id }),
      language: b.language,
      sourcePath: b.sourcePath,
      selector: b.selector,
    })
  ),
});

export const computeCrossLanguageSchemaInputDigest = (
  input: CrossLanguageSchemaInput
): H => {
  const items = Arr.map(
    kit.sortBy(input.items, (i) => canonicalJson([i.itemId, i.kind])),
    canonicalItemObj
  );
  const controls = Arr.map(
    kit.sortBy(input.controls, (c) => c.id),
    (c) => ({
      id: c.id,
      rule: c.rule,
      itemId: c.itemId,
      sourceOverrides: Arr.map(
        kit.sortBy(c.sourceOverrides, (s) => s.path),
        (s) => ({ path: s.path, content: s.content })
      ),
    })
  );
  const sources =
    input.sources === undefined
      ? null
      : Arr.map(
          kit.sortBy(input.sources, (s) => s.path),
          (s) => ({ path: s.path, content: s.content })
        );
  return digestOf("cross-language-schema-input/1", [
    input.schemaVersion,
    input.seamId,
    canonicalJson(items),
    canonicalJson(controls),
    sources === null ? null : canonicalJson(sources),
  ]);
};

export const computeCrossLanguageSchemaSourcesDigest = (
  sources: ReadonlyArray<CrossLanguageSource>
): H =>
  digestOf(
    "cross-language-schema-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content !== null,
          s.content === null ? "" : sha256Digest(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content !== null,
        s.content === null ? "" : sha256Digest(s.content),
      ]
    )
  );

const buildVerdict = (params: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedItems: ReadonlyArray<string>;
  readonly checkedSources: ReadonlyArray<string>;
  readonly uncheckedItems: ReadonlyArray<CrossLanguageUncheckedItem>;
  readonly checkedControls: ReadonlyArray<CrossLanguageControlResult>;
  readonly requiredRules: ReadonlyArray<CrossLanguageRuleCode>;
  readonly totals: CrossLanguageSchemaTotals;
  readonly violations: ReadonlyArray<CrossLanguageSchemaFinding>;
}): CrossLanguageSchemaVerdict => {
  const checkedItems = sortStrings(Arr.dedupe(params.checkedItems));
  const checkedSources = sortStrings(Arr.dedupe(params.checkedSources));
  const uncheckedItems = kit.sortBy(params.uncheckedItems, (u) =>
    canonicalJson([u.itemId, u.sourcePath ?? "", u.reason])
  );
  const checkedControls = kit.sortBy(params.checkedControls, (c) => c.id);
  const requiredRules = Arr.dedupe(params.requiredRules);
  const violations = kit.sortBy(params.violations, (v) =>
    canonicalJson([
      v.itemId,
      v.code,
      v.language ?? "",
      v.sourcePath ?? "",
      v.selector ?? "",
      v.fieldPath ?? "",
      v.message,
    ])
  );
  const accepted =
    violations.length === 0 &&
    params.totals.checkedItems > 0 &&
    params.totals.uncheckedItems === 0;
  const verdictDigest = digestOf("cross-language-schema-verdict/1", [
    CROSS_LANGUAGE_SCHEMA_VERSION,
    params.seamId,
    accepted,
    params.inputDigest,
    params.sourcesDigest,
    checkedItems,
    checkedSources,
    canonicalJson(uncheckedItems),
    canonicalJson(checkedControls),
    requiredRules,
    canonicalJson(params.totals),
    canonicalJson(violations),
  ]);
  return {
    schemaVersion: CROSS_LANGUAGE_SCHEMA_VERSION,
    seamId: params.seamId,
    accepted,
    inputDigest: params.inputDigest,
    sourcesDigest: params.sourcesDigest,
    checkedItems,
    checkedSources,
    uncheckedItems,
    checkedControls,
    requiredRules,
    totals: params.totals,
    violations,
    verdictDigest,
  };
};

const refuseWithContext = (
  message: string,
  seamId = "<input>",
  code: CrossLanguageViolationCode = "invalid-input"
): CrossLanguageSchemaVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedItems: [],
    checkedSources: [],
    uncheckedItems: [],
    checkedControls: [],
    requiredRules: [],
    totals: {
      items: 0,
      checkedItems: 0,
      uncheckedItems: 0,
      bindings: 0,
      resolvedBindings: 0,
      checkedSources: 0,
      controls: 0,
      passedControls: 0,
      constants: 0,
      enums: 0,
      schemas: 0,
    },
    violations: [
      {
        code,
        itemId: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Invalid cross-language-schema input",
      },
    ],
  });

export const refuseCrossLanguageSchemaSeam = (
  message: string
): CrossLanguageSchemaVerdict => refuseWithContext(message);

const evaluateSingleItem = (
  item: CrossLanguageSchemaItem,
  sourceMap: ReadonlyMap<string, string | null>,
  duplicateSourcePaths: ReadonlySet<string>
): {
  readonly checked: boolean;
  readonly uncheckedReason?: {
    readonly sourcePath?: string;
    readonly reason: string;
  };
  readonly resolvedCount: number;
  readonly checkedSources: ReadonlyArray<string>;
  readonly findings: ReadonlyArray<CrossLanguageSchemaFinding>;
} => {
  const findings: Array<CrossLanguageSchemaFinding> = [];
  const checkedSources: Array<string> = [];
  const sortedBindings = kit.sortBy(item.bindings, canonicalBindingSortKey);
  const seenTargets = new Set<string>();
  const uniqueBindings: Array<CrossLanguageBinding> = [];
  for (const b of sortedBindings) {
    const tKey = `${b.language}\0${b.sourcePath}\0${b.selector}`;
    if (seenTargets.has(tKey)) {
      findings.push({
        code: "duplicate-binding",
        itemId: item.itemId,
        language: b.language,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: `Duplicate binding in item '${item.itemId}': ${b.sourcePath}#${b.selector}`,
      });
      continue;
    }
    seenTargets.add(tKey);
    uniqueBindings.push(b);
  }
  if (uniqueBindings.length < 2) {
    findings.push({
      code: "insufficient-bindings",
      itemId: item.itemId,
      message: `Item '${item.itemId}' requires at least 2 distinct bindings`,
    });
    return {
      checked: false,
      uncheckedReason: { reason: "insufficient distinct bindings" },
      resolvedCount: 0,
      checkedSources,
      findings,
    };
  }
  const extracted: Array<{
    readonly binding: CrossLanguageBinding;
    readonly item: ExtractedItem;
  }> = [];
  let firstUnchecked:
    | { readonly sourcePath?: string; readonly reason: string }
    | undefined;
  for (const b of uniqueBindings) {
    if (duplicateSourcePaths.has(b.sourcePath)) {
      firstUnchecked ??= {
        sourcePath: b.sourcePath,
        reason: "duplicate source path",
      };
      continue;
    }
    const content = sourceMap.get(b.sourcePath);
    if (content === undefined || content === null) {
      findings.push({
        code: "unresolved-source",
        itemId: item.itemId,
        language: b.language,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: `Source file missing or unreadable: ${b.sourcePath}`,
      });
      firstUnchecked ??= {
        sourcePath: b.sourcePath,
        reason: `unreadable source ${b.sourcePath}`,
      };
      continue;
    }
    checkedSources.push(b.sourcePath);
    const ext = extractItemBinding(b, content, item.kind);
    if (Result.isFailure(ext)) {
      findings.push({
        code: ext.failure.code,
        itemId: item.itemId,
        language: b.language,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: ext.failure.message,
      });
      firstUnchecked ??= {
        sourcePath: b.sourcePath,
        reason: ext.failure.message,
      };
      continue;
    }
    extracted.push({ binding: b, item: ext.success });
  }
  if (extracted.length < 2) {
    return {
      checked: false,
      ...(firstUnchecked === undefined
        ? {}
        : { uncheckedReason: firstUnchecked }),
      resolvedCount: extracted.length,
      checkedSources,
      findings,
    };
  }
  const ref = extracted[0];
  if (ref !== undefined) {
    if (ref.item.kind === "enum") {
      for (const d of ref.item.duplicateNotes) {
        findings.push({
          code: "enum-duplicate-variant",
          itemId: item.itemId,
          language: ref.binding.language,
          sourcePath: ref.binding.sourcePath,
          selector: ref.binding.selector,
          message: `Enum duplicate in ${ref.binding.sourcePath}: ${d}`,
        });
      }
    }
    for (let i = 1; i < extracted.length; i += 1) {
      const cand = extracted[i];
      if (cand === undefined) continue;
      if (ref.item.kind === "constant" && cand.item.kind === "constant") {
        findings.push(
          ...compareConstants(
            item.itemId,
            ref.item,
            cand.item,
            cand.binding,
            item.strictTypeWidth === true
          )
        );
      } else if (ref.item.kind === "enum" && cand.item.kind === "enum") {
        findings.push(
          ...compareEnums(
            item.itemId,
            ref.item,
            cand.item,
            cand.binding,
            item.ordered === true,
            item.strictTypeWidth === true
          )
        );
      } else if (ref.item.kind === "schema" && cand.item.kind === "schema") {
        findings.push(
          ...compareSchemas(
            item.itemId,
            ref.item.schema,
            cand.item.schema,
            cand.binding,
            "",
            item.ordered === true,
            item.strictTypeWidth === true
          )
        );
      }
    }
  }
  return {
    checked: firstUnchecked === undefined,
    ...(firstUnchecked === undefined
      ? {}
      : { uncheckedReason: firstUnchecked }),
    resolvedCount: extracted.length,
    checkedSources,
    findings,
  };
};

const evaluateDecoded = (
  input: CrossLanguageSchemaInput,
  externalSources?: ReadonlyArray<CrossLanguageSource>
): CrossLanguageSchemaVerdict => {
  if (externalSources !== undefined && input.sources !== undefined) {
    return refuseWithContext(
      "Cannot supply inline sources together with external sources",
      input.seamId
    );
  }
  const inputDigest = computeCrossLanguageSchemaInputDigest(input);
  const rawSources: ReadonlyArray<CrossLanguageSource> =
    externalSources ??
    Arr.map(input.sources ?? [], (s) => ({ path: s.path, content: s.content }));
  const sourcesDigest = computeCrossLanguageSchemaSourcesDigest(rawSources);
  const sourceMap = new Map<string, string | null>();
  const seenPaths = new Set<string>();
  const dupPaths = new Set<string>();
  const violations: Array<CrossLanguageSchemaFinding> = [];

  for (const s of kit.sortBy(rawSources, (x) => x.path)) {
    if (seenPaths.has(s.path)) {
      dupPaths.add(s.path);
      violations.push({
        code: "duplicate-source-path",
        itemId: "<source>",
        sourcePath: s.path,
        message: `Duplicate source path: ${s.path}`,
      });
      continue;
    }
    seenPaths.add(s.path);
    if (s.content !== null && s.content.length > MAX_XLS_SOURCE_CHARS) {
      violations.push({
        code: "oversized-source",
        itemId: "<source>",
        sourcePath: s.path,
        message: `Source exceeds ${String(MAX_XLS_SOURCE_CHARS)} characters: ${s.path}`,
      });
      sourceMap.set(s.path, null);
      continue;
    }
    sourceMap.set(s.path, s.content);
  }
  for (const dp of dupPaths) sourceMap.delete(dp);

  if (input.items.length === 0) {
    violations.push({
      code: "empty-declaration",
      itemId: "<declaration>",
      message:
        "Declaration must contain at least one constant, enum, or schema item",
    });
  }

  const itemMap = new Map<string, Array<CrossLanguageSchemaItem>>();
  for (const item of kit.sortBy(input.items, (i) => i.itemId)) {
    const g = itemMap.get(item.itemId);
    if (g === undefined) itemMap.set(item.itemId, [item]);
    else g.push(item);
  }

  const checkedItems: Array<string> = [];
  const uncheckedItems: Array<CrossLanguageUncheckedItem> = [];
  const checkedSourcesSet = new Set<string>();
  let totalBindings = 0;
  let resolvedBindings = 0;
  let constants = 0;
  let enums = 0;
  let schemas = 0;

  for (const [itemId, group] of itemMap) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-item",
        itemId,
        message: `Duplicate itemId '${itemId}'`,
      });
      uncheckedItems.push({ itemId, reason: "duplicate itemId" });
      continue;
    }
    if (first.kind === "constant") constants += 1;
    else if (first.kind === "enum") enums += 1;
    else schemas += 1;
    totalBindings += first.bindings.length;
    const res = evaluateSingleItem(first, sourceMap, dupPaths);
    resolvedBindings += res.resolvedCount;
    for (const sp of res.checkedSources) checkedSourcesSet.add(sp);
    violations.push(...res.findings);
    if (res.checked) checkedItems.push(itemId);
    else
      uncheckedItems.push({
        itemId,
        ...(res.uncheckedReason?.sourcePath === undefined
          ? {}
          : { sourcePath: res.uncheckedReason.sourcePath }),
        reason:
          res.uncheckedReason?.reason ?? "item could not be fully checked",
      });
  }

  if (input.items.length > 0 && checkedItems.length === 0) {
    violations.push({
      code: "zero-checked-items",
      itemId: "<declaration>",
      message: "Zero items were fully checked",
    });
  }

  const requiredRules = applicableCrossLanguageRules(input.items);
  const controlResults: Array<CrossLanguageControlResult> = [];
  const seenControlIds = new Set<string>();
  const seenMutations = new Set<string>();
  const coveredRules = new Set<CrossLanguageRuleCode>();

  for (const ctrl of kit.sortBy(input.controls, (c) => c.id)) {
    const mutationKey = canonicalJson([
      ctrl.rule,
      ctrl.itemId,
      Arr.map(
        kit.sortBy(ctrl.sourceOverrides, (s) => s.path),
        (s) => [s.path, sha256Digest(s.content)]
      ),
    ]);
    if (seenControlIds.has(ctrl.id)) {
      violations.push({
        code: "duplicate-control",
        itemId: ctrl.itemId,
        message: `Duplicate planted control id '${ctrl.id}'`,
      });
      controlResults.push({
        id: ctrl.id,
        rule: ctrl.rule,
        itemId: ctrl.itemId,
        ok: false,
        observedCodes: [],
      });
      continue;
    }
    seenControlIds.add(ctrl.id);
    if (seenMutations.has(mutationKey)) {
      violations.push({
        code: "duplicate-control",
        itemId: ctrl.itemId,
        message: `Duplicate planted control mutation for rule '${ctrl.rule}' on '${ctrl.itemId}' (control '${ctrl.id}')`,
      });
      controlResults.push({
        id: ctrl.id,
        rule: ctrl.rule,
        itemId: ctrl.itemId,
        ok: false,
        observedCodes: [],
      });
      continue;
    }
    seenMutations.add(mutationKey);

    const hasChange =
      ctrl.sourceOverrides.length > 0 &&
      Arr.some(
        ctrl.sourceOverrides,
        (ov) => sourceMap.get(ov.path) !== ov.content
      );
    if (!hasChange) {
      violations.push({
        code: "noop-control",
        itemId: ctrl.itemId,
        message: `Planted control '${ctrl.id}' does not change any source file`,
      });
      controlResults.push({
        id: ctrl.id,
        rule: ctrl.rule,
        itemId: ctrl.itemId,
        ok: false,
        observedCodes: [],
      });
      continue;
    }

    const targetGroup = itemMap.get(ctrl.itemId);
    const targetItem = targetGroup?.[0];
    if (targetItem === undefined) {
      violations.push({
        code: "unnoticed-control",
        itemId: ctrl.itemId,
        message: `Planted control '${ctrl.id}' references unknown item '${ctrl.itemId}'`,
      });
      controlResults.push({
        id: ctrl.id,
        rule: ctrl.rule,
        itemId: ctrl.itemId,
        ok: false,
        observedCodes: [],
      });
      continue;
    }

    const mutatedMap = new Map(sourceMap);
    for (const ov of ctrl.sourceOverrides) mutatedMap.set(ov.path, ov.content);
    const ctrlEval = evaluateSingleItem(targetItem, mutatedMap, dupPaths);
    const observedCodes: ReadonlyArray<CrossLanguageViolationCode> = Arr.sort(
      Arr.dedupe(Arr.map(ctrlEval.findings, (f) => f.code)),
      Order.String
    );
    const hitTarget = observedCodes.includes(ctrl.rule);
    const otherCodes = Arr.filter(observedCodes, (c) => c !== ctrl.rule);

    if (!hitTarget) {
      violations.push({
        code: "unnoticed-control",
        itemId: ctrl.itemId,
        message: `Planted control '${ctrl.id}' for rule '${ctrl.rule}' was not noticed (observed: ${observedCodes.length === 0 ? "none" : Arr.join(observedCodes, ", ")})`,
      });
    }
    if (otherCodes.length > 0) {
      violations.push({
        code: "control-wrong-rule",
        itemId: ctrl.itemId,
        message: `Planted control '${ctrl.id}' for rule '${ctrl.rule}' also triggered: ${Arr.join(otherCodes, ", ")}`,
      });
    }
    const ok = hitTarget && otherCodes.length === 0;
    if (ok) coveredRules.add(ctrl.rule);
    controlResults.push({
      id: ctrl.id,
      rule: ctrl.rule,
      itemId: ctrl.itemId,
      ok,
      observedCodes,
    });
  }

  for (const rule of requiredRules) {
    if (!coveredRules.has(rule)) {
      const hasAny = Arr.some(controlResults, (c) => c.rule === rule);
      if (!hasAny) {
        violations.push({
          code: "missing-control",
          itemId: "<controls>",
          message: `Missing planted control for rule '${rule}'`,
        });
      }
    }
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest,
    checkedItems,
    checkedSources: Arr.fromIterable(checkedSourcesSet),
    uncheckedItems,
    checkedControls: controlResults,
    requiredRules,
    totals: {
      items: itemMap.size,
      checkedItems: checkedItems.length,
      uncheckedItems: uncheckedItems.length,
      bindings: totalBindings,
      resolvedBindings,
      checkedSources: checkedSourcesSet.size,
      controls: controlResults.length,
      passedControls: Arr.filter(controlResults, (c) => c.ok).length,
      constants,
      enums,
      schemas,
    },
    violations,
  });
};

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"]) &&
  raw["seamId"].length <= MAX_XLS_SYMBOL_LENGTH
    ? raw["seamId"]
    : "<input>";

export const evaluateCrossLanguageSchemaSeam = (
  raw: unknown
): CrossLanguageSchemaVerdict => {
  const decoded = decodeCrossLanguageSchemaInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithContext(
      `Invalid cross-language-schema input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateCrossLanguageSchemaSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<CrossLanguageSource>;
}): CrossLanguageSchemaVerdict => {
  const decoded = decodeCrossLanguageSchemaInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithContext(
      `Invalid cross-language-schema input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  if (input.sources.length > MAX_XLS_SOURCES)
    return refuseWithContext(
      `Sources count ${String(input.sources.length)} exceeds limit ${String(MAX_XLS_SOURCES)}`,
      decoded.success.seamId
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateCrossLanguageSchemaSeamJson = (
  raw: string
): CrossLanguageSchemaVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseWithContext(parsed.failure.message);
  return evaluateCrossLanguageSchemaSeam(parsed.success);
};
