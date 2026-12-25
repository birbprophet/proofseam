import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import { decodeStrict, isUnique, WellFormedText } from "./text.ts";

export const WASM_ABI_SCHEMA_VERSION = "wasm-abi/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit } = S;

export const WasmReferenceType = Lit(["funcref", "externref"]);
export type WasmReferenceType = typeof WasmReferenceType.Type;

export const WasmValueType = Lit([
  "i32",
  "i64",
  "f32",
  "f64",
  "v128",
  "funcref",
  "externref",
]);
export type WasmValueType = typeof WasmValueType.Type;

export const WasmExternType = S.TaggedUnion({
  func: { params: A(WasmValueType), results: A(WasmValueType) },
  table: { element: WasmReferenceType },
  memory: {},
  global: { value: WasmValueType, mutable: S.Boolean },
});
export type WasmExternType = typeof WasmExternType.Type;

export const WasmAbiImport = St({
  module: WellFormedText,
  name: WellFormedText,
  type: WasmExternType,
});
export type WasmAbiImport = typeof WasmAbiImport.Type;

export const WasmAbiExport = St({ name: WellFormedText, type: WasmExternType });
export type WasmAbiExport = typeof WasmAbiExport.Type;

export const wasmImportSymbol = (i: {
  readonly module: string;
  readonly name: string;
}): string => canonicalJson([i.module, i.name]);

export const WasmAbiSpec = St({
  schemaVersion: L(WASM_ABI_SCHEMA_VERSION),
  imports: A(WasmAbiImport).check(
    S.makeFilter(
      (xs) =>
        isUnique(Arr.map(xs, wasmImportSymbol)) || "duplicate import symbol"
    )
  ),
  exports: A(WasmAbiExport).check(
    S.makeFilter(
      (xs) => isUnique(Arr.map(xs, (x) => x.name)) || "duplicate export symbol"
    )
  ),
});
export type WasmAbiSpec = typeof WasmAbiSpec.Type;

export const decodeWasmAbiSpec = decodeStrict(WasmAbiSpec);

export const WasmAbiViolationCode = Lit([
  "malformed-binary",
  "undeclared-import",
  "missing-import",
  "duplicate-import",
  "import-type-mismatch",
  "undeclared-export",
  "missing-export",
  "export-type-mismatch",
]);
export type WasmAbiViolationCode = typeof WasmAbiViolationCode.Type;

export const WasmAbiFinding = St({
  code: WasmAbiViolationCode,
  symbol: WellFormedText,
  expected: WellFormedText,
  actual: WellFormedText,
});
export type WasmAbiFinding = typeof WasmAbiFinding.Type;

export const WasmAbiVerdict = St({
  schemaVersion: L(WASM_ABI_SCHEMA_VERSION),
  accepted: S.Boolean,
  findings: A(WasmAbiFinding),
}).check(
  S.makeFilter(
    (v) =>
      v.accepted === (v.findings.length === 0) || "accepted iff zero findings"
  )
);
export type WasmAbiVerdict = typeof WasmAbiVerdict.Type;
