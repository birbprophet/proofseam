import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { NonBlankWellFormedString as NB } from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { Sha256Digest as H, Nat } from "../text.ts";

export const CONFIG_PARITY_SCHEMA_VERSION = "config-parity-seam/1" as const;

export const MAX_CONFIG_PARITY_SYMBOLS = 256;
export const MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL = 32;
export const MAX_CONFIG_PARITY_SYMBOL_LENGTH = 256;
export const MAX_CONFIG_PARITY_SOURCE_PATH_LENGTH = 512;
export const MAX_CONFIG_PARITY_SOURCE_CHARS = 262_144;
export const MAX_CONFIG_PARITY_JSONPATH_LENGTH = 512;
export const MAX_CONFIG_PARITY_TABLE_ENTRIES = 256;
export const MAX_CONFIG_PARITY_ENUM_VARIANTS = 256;
export const MAX_CONFIG_PARITY_VALUE_DEPTH = 16;
export const MAX_CONFIG_PARITY_STRING_LENGTH = 4096;
export const MAX_CONFIG_PARITY_SOURCES = 256;
export const MAX_CONFIG_PARITY_EXPRESSION_LENGTH = 8192;

export const MAX_FORBIDDEN_KEY_SCAN_NODES = 100_000;
export const MAX_DECIMAL_EXPONENT = 200;

export const {
  Struct: St,
  Array: A,
  Literal: L,
  Literals: Lit,
  Union: U,
  optionalKey: Opt,
} = S;

export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

export const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const sCode = (s: string, idx: number): number =>
  Option.getOrElse(Str.charCodeAt(idx)(s), () => -1);
const sSlice = (s: string, start: number, end?: number): string =>
  Str.slice(start, end)(s);
const sStarts = (s: string, prefix: string): boolean =>
  Str.startsWith(prefix)(s);
const sEnds = (s: string, suffix: string): boolean =>
  Str.endsWith(suffix)(s);
const sInc = (s: string, sub: string): boolean => Str.includes(sub)(s);
const sIdx = (s: string, sub: string, from?: number): number => {
  const slice = from === undefined ? s : Str.slice(from)(s);
  const found = Str.indexOf(sub)(slice);
  if (Option.isNone(found)) return -1;
  return (from ?? 0) + found.value;
};

export const WellFormedNoNulText = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && !Str.includes("\0")(s)) ||
      "text must be well-formed UTF-16 without NUL"
  )
);

export const ConfigParityIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_CONFIG_PARITY_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type ConfigParityIdent = typeof ConfigParityIdent.Type;

export const ConfigParitySelector = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s && s.length <= MAX_CONFIG_PARITY_JSONPATH_LENGTH) ||
      "selector must be trimmed and within length limit"
  )
);
export type ConfigParitySelector = typeof ConfigParitySelector.Type;

export const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const ConfigParityRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_CONFIG_PARITY_SOURCE_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type ConfigParityRepoPath = typeof ConfigParityRepoPath.Type;

export const ConfigParityExtractorKind = Lit([
  "lean:Const",
  "rust:const",
  "rust:enum",
  "ts:export",
  "json:jsonpath",
]);
export type ConfigParityExtractorKind = typeof ConfigParityExtractorKind.Type;

export const ParityValueKind = Lit([
  "int",
  "decimal",
  "bool",
  "string",
  "enum",
  "table",
]);
export type ParityValueKind = typeof ParityValueKind.Type;

export const INT_STRING_RE = /^-?(?:0|[1-9][0-9]*)$/u;
export const DECIMAL_STRING_RE = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?$/u;

export const ParityIntString = NB.check(
  S.makeFilter(
    (s: string) =>
      (INT_STRING_RE.test(s) && s !== "-0") ||
      "int value must be a canonical base-10 integer string"
  )
);
export type ParityIntString = typeof ParityIntString.Type;

export const ParityDecimalString = NB.check(
  S.makeFilter(
    (s: string) =>
      (DECIMAL_STRING_RE.test(s) && !/^-0(?:\.0+)?$/u.test(s)) ||
      "decimal value must be a canonical decimal string without exponent or -0"
  )
);
export type ParityDecimalString = typeof ParityDecimalString.Type;

export const ParityBoundedString = WellFormedNoNulText.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_CONFIG_PARITY_STRING_LENGTH ||
      `string length must not exceed ${String(MAX_CONFIG_PARITY_STRING_LENGTH)}`
  )
);
export type ParityBoundedString = typeof ParityBoundedString.Type;

export const ParityIntValue = St({
  kind: L("int"),
  value: ParityIntString,
});
export type ParityIntValue = typeof ParityIntValue.Type;

export const ParityDecimalValue = St({
  kind: L("decimal"),
  value: ParityDecimalString,
});
export type ParityDecimalValue = typeof ParityDecimalValue.Type;

export const ParityBoolValue = St({
  kind: L("bool"),
  value: S.Boolean,
});
export type ParityBoolValue = typeof ParityBoolValue.Type;

export const ParityStringValue = St({
  kind: L("string"),
  value: ParityBoundedString,
});
export type ParityStringValue = typeof ParityStringValue.Type;

export const ParityScalarValue = U([
  ParityIntValue,
  ParityDecimalValue,
  ParityBoolValue,
  ParityStringValue,
]);
export type ParityScalarValue = typeof ParityScalarValue.Type;

export const ParityEnumVariantValue = U([
  ParityIntValue,
  ParityStringValue,
  ParityIntString,
]);
export type ParityEnumVariantValue = typeof ParityEnumVariantValue.Type;

export const ParityEnumVariant = St({
  name: ConfigParityIdent,
  value: ParityEnumVariantValue,
});
export type ParityEnumVariant = typeof ParityEnumVariant.Type;

export const ParityEnumValue = St({
  kind: L("enum"),
  variants: S.NonEmptyArray(ParityEnumVariant).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_ENUM_VARIANTS ||
        `enum variants count must not exceed ${String(MAX_CONFIG_PARITY_ENUM_VARIANTS)}`
    )
  ),
}).check(
  S.makeFilter((e) => {
    const names = new Set<string>();
    const dupes = new Set<string>();
    for (const v of e.variants) {
      if (names.has(v.name)) dupes.add(v.name);
      else names.add(v.name);
    }
    if (dupes.size === 0) return undefined;
    const sorted = sortStrings(Arr.fromIterable(dupes));
    return sorted.length === 1
      ? `duplicate enum variant: ${sorted[0]}`
      : `duplicate enum variants: ${Arr.join(sorted, ", ")}`;
  })
);
export type ParityEnumValue = typeof ParityEnumValue.Type;

export const ParityTableEntry = St({
  key: ConfigParityIdent,
  value: ParityScalarValue,
});
export type ParityTableEntry = typeof ParityTableEntry.Type;

export const ParityTableValue = St({
  kind: L("table"),
  ordered: Opt(S.Boolean),
  entries: A(ParityTableEntry).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_TABLE_ENTRIES ||
        `table entries count must not exceed ${String(MAX_CONFIG_PARITY_TABLE_ENTRIES)}`
    )
  ),
}).check(
  S.makeFilter((t) => {
    const keys = new Set<string>();
    const dupes = new Set<string>();
    for (const entry of t.entries) {
      if (keys.has(entry.key)) dupes.add(entry.key);
      else keys.add(entry.key);
    }
    if (dupes.size === 0) return undefined;
    const sorted = sortStrings(Arr.fromIterable(dupes));
    return sorted.length === 1
      ? `duplicate table key: ${sorted[0]}`
      : `duplicate table keys: ${Arr.join(sorted, ", ")}`;
  })
);
export type ParityTableValue = typeof ParityTableValue.Type;

export const ParityValue = U([
  ParityIntValue,
  ParityDecimalValue,
  ParityBoolValue,
  ParityStringValue,
  ParityEnumValue,
  ParityTableValue,
]);
export type ParityValue = typeof ParityValue.Type;

export const ConfigParityBinding = St({
  id: Opt(ConfigParityIdent),
  extractor: ConfigParityExtractorKind,
  sourcePath: ConfigParityRepoPath,
  selector: ConfigParitySelector,
});
export type ConfigParityBinding = typeof ConfigParityBinding.Type;

export const ConfigParitySymbol = St({
  symbolId: ConfigParityIdent,
  description: Opt(
    NB.check(
      S.makeFilter(
        (s: string) =>
          s.length <= MAX_CONFIG_PARITY_STRING_LENGTH ||
          "description exceeds length limit"
      )
    )
  ),
  wireEnum: Opt(L(true)),
  ordered: Opt(S.Boolean),
  expected: Opt(ParityValue),
  bindings: A(ConfigParityBinding).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL ||
        `bindings count must not exceed ${String(MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL)}`
    )
  ),
});
export type ConfigParitySymbol = typeof ConfigParitySymbol.Type;

export const ConfigParityInlineSource = St({
  path: ConfigParityRepoPath,
  content: WellFormedNoNulText.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_CONFIG_PARITY_SOURCE_CHARS ||
        `source content exceeds ${String(MAX_CONFIG_PARITY_SOURCE_CHARS)} characters`
    )
  ),
});
export type ConfigParityInlineSource = typeof ConfigParityInlineSource.Type;

export interface ConfigParitySource {
  readonly path: string;
  readonly content: string | null;
}

export const ConfigParityInput = St({
  schemaVersion: L(CONFIG_PARITY_SCHEMA_VERSION),
  seamId: ConfigParityIdent,
  parityTable: A(ConfigParitySymbol).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_SYMBOLS ||
        `parityTable count must not exceed ${String(MAX_CONFIG_PARITY_SYMBOLS)}`
    )
  ),
  sources: Opt(
    A(ConfigParityInlineSource).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_CONFIG_PARITY_SOURCES ||
          `sources count must not exceed ${String(MAX_CONFIG_PARITY_SOURCES)}`
      )
    )
  ),
});
export type ConfigParityInput = typeof ConfigParityInput.Type;

export const ConfigParityViolationCode = Lit([
  "invalid-input",
  "empty-parity-table",
  "duplicate-symbol",
  "duplicate-source-path",
  "duplicate-binding",
  "insufficient-bindings",
  "unresolved-source",
  "oversized-source",
  "unresolved-symbol",
  "ambiguous-definition",
  "unparseable-expression",
  "invalid-selector",
  "type-mismatch",
  "value-mismatch",
]);
export type ConfigParityViolationCode = typeof ConfigParityViolationCode.Type;

export const ConfigParityFinding = St({
  code: ConfigParityViolationCode,
  symbolId: NB,
  bindingKey: Opt(NB),
  extractor: Opt(ConfigParityExtractorKind),
  sourcePath: Opt(NB),
  selector: Opt(NB),
  expected: Opt(ParityValue),
  actual: Opt(ParityValue),
  message: NB,
});
export type ConfigParityFinding = typeof ConfigParityFinding.Type;

export const ConfigParityBindingResult = St({
  symbolId: NB,
  bindingKey: NB,
  extractor: ConfigParityExtractorKind,
  sourcePath: ConfigParityRepoPath,
  selector: NB,
  memberNames: Opt(Lit(["unavailable", "not-compared", "compared"])),
  value: S.NullOr(ParityValue),
  ok: S.Boolean,
});
export type ConfigParityBindingResult = typeof ConfigParityBindingResult.Type;

export const ConfigParityTotals = St({
  symbols: StrictNat,
  bindings: StrictNat,
  resolvedBindings: StrictNat,
  checkedSources: StrictNat,
});
export type ConfigParityTotals = typeof ConfigParityTotals.Type;

export const ConfigParityVerdictBase = St({
  schemaVersion: L(CONFIG_PARITY_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedSymbols: A(NB),
  checkedSources: A(NB),
  bindings: A(ConfigParityBindingResult),
  totals: ConfigParityTotals,
  violations: A(ConfigParityFinding),
  verdictDigest: H,
});
export type ConfigParityVerdictShape = typeof ConfigParityVerdictBase.Type;

export interface ExtractedBinding {
  readonly resolvedDeclId: string;
  readonly value: ParityValue;
  readonly named?: boolean;
}

export const schOps = {
  sCode,
  sEnds,
  sIdx,
  sInc,
  sSlice,
  sStarts,
};
