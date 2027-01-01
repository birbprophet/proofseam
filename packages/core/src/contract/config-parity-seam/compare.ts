import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { jsonOps, type PathSegment } from "./json-extract.ts";
import { type ExtractionError, lexOps } from "./lex-common.ts";
import {
  type ConfigParityExtractorKind,
  type ParityValue,
  sortStrings,
} from "./schema.ts";
import {
  canonOps,
  normalizeEnumVariantValue,
  parseExactDecimalValue,
} from "./value-canon.ts";

const { parseJsonPathSelector } = jsonOps;
const { inRange } = lexOps;
const { parseExactIntBigInt } = canonOps;

export type CompareResult =
  | { readonly ok: true }
  | {
      readonly ok: false;
      readonly code: "value-mismatch" | "type-mismatch";
      readonly message: string;
    };

export const wireDiagnostic = (message: string): string => {
  let out = "";
  for (const ch of message) {
    const cp = Option.getOrUndefined(Str.codePointAt(0)(ch));
    if (cp === undefined) return "Invalid wire enum diagnostic";
    out +=
      inRange(cp, 32, 126) && ch !== "["
        ? ch
        : `[U+${Str.padStart(4, "0")(Str.toUpperCase(cp.toString(16)))}]`;
  }
  return out;
};

export const wireValues = (value: ParityValue): ParityValue => {
  if (value.kind !== "enum") return value;
  const variants = Arr.map(value.variants, (v) => ({
    name: normalizeEnumVariantValue(v.value).value,
    value: v.value,
  }));
  return Arr.isReadonlyArrayNonEmpty(variants)
    ? { kind: "enum", variants }
    : value;
};

export interface CompareHooks {
  readonly isIntMismatch: (
    e: Result.Result<bigint, string>,
    a: Result.Result<bigint, string>
  ) => boolean;
  readonly computeUseOrdered: (
    ordered: boolean,
    expected: { readonly ordered?: boolean },
    actual: { readonly ordered?: boolean }
  ) => boolean;
  readonly typeMismatchResult: (
    expected: ParityValue,
    actual: ParityValue
  ) => CompareResult;
}

const compareParityValues = (
  expected: ParityValue,
  actual: ParityValue,
  ordered: boolean,
  hooks: CompareHooks
): CompareResult => {
  if (expected.kind === "int" && actual.kind === "int") {
    const e = parseExactIntBigInt(expected.value, false);
    const a = parseExactIntBigInt(actual.value, false);
    if (hooks.isIntMismatch(e, a)) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Int mismatch: expected ${expected.value}, got ${actual.value}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "decimal" && actual.kind === "decimal") {
    const e = parseExactDecimalValue(expected.value);
    const a = parseExactDecimalValue(actual.value);
    if (
      Result.isFailure(e) ||
      Result.isFailure(a) ||
      e.success.value !== a.success.value
    ) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Decimal mismatch: expected ${expected.value}, got ${actual.value}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "bool" && actual.kind === "bool") {
    if (expected.value !== actual.value) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Bool mismatch: expected ${String(expected.value)}, got ${String(actual.value)}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "string" && actual.kind === "string") {
    if (expected.value !== actual.value) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `String mismatch: expected ${canonicalJson(expected.value)}, got ${canonicalJson(actual.value)}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "enum" && actual.kind === "enum") {
    const eMap = new Map(
      Arr.map(
        expected.variants,
        (v) => [v.name, normalizeEnumVariantValue(v.value)] as const
      )
    );
    const aMap = new Map(
      Arr.map(
        actual.variants,
        (v) => [v.name, normalizeEnumVariantValue(v.value)] as const
      )
    );
    const diffs: Array<string> = [];
    let sawTypeMismatch = false;
    for (const name of sortStrings(
      Arr.dedupe([...eMap.keys(), ...aMap.keys()])
    )) {
      const ev = eMap.get(name);
      const av = aMap.get(name);
      if (ev === undefined)
        diffs.push(
          `extra variant ${name}=${av?.kind === "string" ? canonicalJson(av.value) : av?.value}`
        );
      else if (av === undefined)
        diffs.push(
          `missing variant ${name}=${ev.kind === "string" ? canonicalJson(ev.value) : ev.value}`
        );
      else if (ev.kind !== av.kind) {
        sawTypeMismatch = true;
        diffs.push(
          `variant ${name}: expected ${ev.kind} ${ev.kind === "string" ? canonicalJson(ev.value) : ev.value}, got ${av.kind} ${av.kind === "string" ? canonicalJson(av.value) : av.value}`
        );
      } else if (ev.kind === "int" && av.kind === "int") {
        const eb = parseExactIntBigInt(ev.value, false);
        const ab = parseExactIntBigInt(av.value, false);
        if (
          Result.isFailure(eb) ||
          Result.isFailure(ab) ||
          eb.success !== ab.success
        )
          diffs.push(`variant ${name}: expected ${ev.value}, got ${av.value}`);
      } else if (ev.value !== av.value) {
        diffs.push(
          `variant ${name}: expected ${canonicalJson(ev.value)}, got ${canonicalJson(av.value)}`
        );
      }
    }
    if (diffs.length > 0) {
      return {
        ok: false,
        code: sawTypeMismatch ? "type-mismatch" : "value-mismatch",
        message: `Enum mismatch: ${Arr.join(diffs, "; ")}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "table" && actual.kind === "table") {
    const useOrdered = hooks.computeUseOrdered(ordered, expected, actual);
    const eEntries = expected.entries;
    const aEntries = actual.entries;
    if (useOrdered) {
      if (eEntries.length !== aEntries.length) {
        return {
          ok: false,
          code: "value-mismatch",
          message: `Table length mismatch: expected ${String(eEntries.length)}, got ${String(aEntries.length)}`,
        };
      }
      for (let i = 0; i < eEntries.length; i += 1) {
        const ee = eEntries[i];
        const ae = aEntries[i];
        if (ee === undefined || ae === undefined) continue;
        if (ee.key !== ae.key) {
          return {
            ok: false,
            code: "value-mismatch",
            message: `Table key order mismatch at index ${String(i)}: expected ${ee.key}, got ${ae.key}`,
          };
        }
        const cmp = compareParityValues(ee.value, ae.value, false, hooks);
        if (!cmp.ok) {
          return {
            ok: false,
            code: cmp.code,
            message: `Table entry ${ee.key}: ${cmp.message}`,
          };
        }
      }
      return { ok: true };
    }
    const eMap = new Map(Arr.map(eEntries, (e) => [e.key, e.value] as const));
    const aMap = new Map(Arr.map(aEntries, (e) => [e.key, e.value] as const));
    const diffs: Array<string> = [];
    let sawTypeMismatch = false;
    for (const key of sortStrings(
      Arr.dedupe([...eMap.keys(), ...aMap.keys()])
    )) {
      const ev = eMap.get(key);
      const av = aMap.get(key);
      if (ev === undefined) diffs.push(`extra key ${key}`);
      else if (av === undefined) diffs.push(`missing key ${key}`);
      else {
        const cmp = compareParityValues(ev, av, false, hooks);
        if (!cmp.ok) {
          if (cmp.code === "type-mismatch") sawTypeMismatch = true;
          diffs.push(`${key}: ${cmp.message}`);
        }
      }
    }
    if (diffs.length > 0) {
      return {
        ok: false,
        code: sawTypeMismatch ? "type-mismatch" : "value-mismatch",
        message: `Table mismatch: ${Arr.join(diffs, "; ")}`,
      };
    }
    return { ok: true };
  }
  return hooks.typeMismatchResult(expected, actual);
};

const canonicalSelectorIdentity = (
  extractor: ConfigParityExtractorKind,
  selector: string,
  handleSelectorKey: (
    key: string,
    ch: string | undefined,
    segs: Array<PathSegment>,
    i: number
  ) => Result.Result<
    { readonly nextI: number; readonly bracket: boolean },
    ExtractionError
  >
): string => {
  switch (extractor) {
    case "json:jsonpath": {
      const parsed = parseJsonPathSelector(selector, handleSelectorKey);
      if (Result.isFailure(parsed)) return Str.trim(selector);
      return `$${Arr.join(
        Arr.map(parsed.success, (seg) =>
          seg.kind === "key"
            ? `[${canonicalJson(seg.key)}]`
            : `[${String(seg.index)}]`
        ),
        ""
      )}`;
    }
    case "rust:const":
    case "rust:enum": {
      const compact = Str.replaceAll(/\s*::\s*/gu, "::")(Str.trim(selector));
      return Str.replace(/^(?:::)+/u, "")(compact);
    }
    case "lean:Const":
      return Str.replaceAll(/\s*\.\s*/gu, ".")(Str.trim(selector));
    case "ts:export":
      return Str.trim(selector);
  }
};

export const cmpOps = {
  canonicalSelectorIdentity,
  compareParityValues,
  wireDiagnostic,
  wireValues,
};
