import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";

import {
  evaluateCoverage,
  extractRustExports,
  extractTsExports,
} from "../coverage.ts";

export const testTsJsExportExtraction = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x565_0001,
      runs: 24,
      gen: (t) => ({
        ext: t.pick([".ts", ".tsx", ".mts", ".js", ".mjs"] as const) ?? ".ts",
        fnName:
          t.pick(["commitState", "computeReward", "applyStep"]) ??
          "commitState",
        constName:
          t.pick(["RENDER_LAYERS", "STATE_ACTIONS"]) ?? "RENDER_LAYERS",
        withType: t.int(0, 1) === 1,
      }),
      prop: ({ ext, fnName, constName, withType }) =>
        Effect.sync(() => {
          const isTs = ext === ".ts" || ext === ".tsx" || ext === ".mts";
          const lines = [
            `export function ${fnName}(x${isTs ? ": number" : ""}) { return x; }`,
            `export const { a, b: ${constName} } = { a: 1, b: 2 };`,
            "export class Registry {}",
            "const helper = 42;",
            "export { helper as exportedHelper };",
            "export * as ns from './other';",
            "export default function mainEntry() { return 0; }",
            ...(isTs && withType
              ? ["export type HiddenType = { readonly id: string };"]
              : []),
          ];
          const src = A.join(lines, "\n");
          const res = extractTsExports({
            file: `src/mod${ext}`,
            source: src,
          });
          assert(R.isSuccess(res), R.isFailure(res) ? res.failure : "");
          const bySym = new Map(A.map(res.success, (e) => [e.symbol, e]));
          assert.strictEqual(bySym.get(fnName)?.kind, "ts_function");
          assert.strictEqual(bySym.get(fnName)?.line, 1);
          assert.strictEqual(bySym.get("a")?.kind, "ts_const");
          assert.strictEqual(bySym.get(constName)?.kind, "ts_const");
          assert.strictEqual(bySym.get(constName)?.line, 2);
          assert.strictEqual(bySym.get("Registry")?.kind, "ts_class");
          assert.strictEqual(bySym.get("exportedHelper")?.kind, "ts_reexport");
          assert.strictEqual(bySym.get("ns")?.kind, "ts_reexport");
          assert.strictEqual(bySym.get("mainEntry")?.kind, "ts_default");
          if (isTs && withType) {
            assert.strictEqual(bySym.get("HiddenType")?.kind, "ts_type");
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

    const badCases = [
      { file: "src/bad.ts", source: "export function broken( { return 1; }" },
      { file: "src/bad.js", source: "export const x = ;" },
    ];
    for (const bad of badCases) {
      const res = extractTsExports(bad);
      assert.isTrue(R.isFailure(res), bad.file);
    }

    const typeFilter = evaluateCoverage({
      config: {
        boundaries: {
          runtime: { include: ["src/**/*.ts"] },
          typesOnly: { include: ["src/**/*.ts"], exportKinds: ["ts_type"] },
        },
      },
      configPath: "proofseam.json",
      specsPath: null,
      seamManifestPath: null,
      files: new Map([
        [
          "src/a.ts",
          "export type T = number;\nexport function run() { return 1; }\n",
        ],
      ]),
      seams: [{ id: "s1", kind: "explicit", file: "src/a.ts", symbol: "run" }],
    });
    const runtimeGroup = O.getOrUndefined(
      A.findFirst(typeFilter.groups, (g) => g.boundary === "runtime")
    );
    const typesGroup = O.getOrUndefined(
      A.findFirst(typeFilter.groups, (g) => g.boundary === "typesOnly")
    );
    assert.strictEqual(runtimeGroup?.totalBoundaries, 1);
    assert.isTrue(runtimeGroup?.ok);
    assert.strictEqual(typesGroup?.totalBoundaries, 1);
    assert.isFalse(typesGroup?.ok);
    assert.strictEqual(typeFilter.blindSpots[0]?.symbol, "T");
  });

export const testRustExportLexing = () =>
  Effect.sync(() => {
    const rustSrc = A.join(
      [
        "#![no_std]",
        "// pub fn ignored_line_comment() {}",
        "/* pub fn ignored_block() {} /* nested pub fn also_ignored() {} */ pub const STILL_IGNORED: u8 = 1; */",
        'const DECOY: &str = "pub fn in_string() {}";',
        'const RAW_DECOY: &str = r##"pub fn in_raw() {} "# not end"##;',
        "const CH: char = '\\'';",
        "pub const MAX_TICKS: u32 = 10;",
        "pub static GLOBAL_FEE: u64 = 0;",
        "pub(crate) fn internal_only() {}",
        "pub(super) const SUPER_ONLY: u8 = 1;",
        "pub const fn const_step<'a>(x: &'a u32) -> u32 { *x }",
        'pub async unsafe extern "C" fn async_step() {}',
        "pub struct Engine { pub hidden_field: u32 }",
        "pub enum Phase { Init, Run }",
        "pub trait Stepper { const X: u32; fn run(&self); }",
        "pub type Tick = u64;",
        "pub use crate::inner::{alpha, beta as gamma};",
        "pub fn r#type() {}",
        "#[wasm_bindgen]",
        "pub fn wasm_tick(seed: u32) -> u32 { seed }",
        "#[wasm_bindgen(js_name = wasmStruct)]",
        "pub struct WasmState {}",
        "#[wasm_bindgen]",
        "impl WasmState {",
        "    pub fn apply(&self) {}",
        "}",
        "#[no_mangle]",
        'extern "C" fn ffi_entry() {}',
        "#[cfg(test)]",
        "mod tests {",
        "    pub fn test_only_export() {}",
        "}",
        "#[cfg(test)]",
        "pub mod pub_tests {",
        "    pub fn pub_test_only_export() {}",
        "}",
        '#[cfg(all(feature = "std", test))]',
        "pub fn cfg_all_test_only() {}",
        "#[cfg(not(test))]",
        "pub fn prod_only_export() {}",
        "pub mod nested {",
        "    pub fn nested_export() {}",
        "}",
        'extern "C" { pub fn imported_extern(); }',
        "macro_rules! mk { () => { pub fn macro_body() {} }; }",
      ],
      "\n"
    );
    const res = extractRustExports({
      file: "rust/src/lib.rs",
      source: rustSrc,
    });
    assert(R.isSuccess(res), R.isFailure(res) ? res.failure : "");
    const entries = res.success;
    const names = new Set(A.map(entries, (e) => e.symbol));
    for (const expected of [
      "MAX_TICKS",
      "GLOBAL_FEE",
      "const_step",
      "async_step",
      "Engine",
      "Phase",
      "Stepper",
      "Tick",
      "alpha",
      "gamma",
      "type",
      "wasm_tick",
      "WasmState",
      "WasmState::apply",
      "ffi_entry",
      "prod_only_export",
      "nested::nested_export",
    ]) {
      assert.isTrue(names.has(expected), `missing ${expected}`);
    }
    for (const forbidden of [
      "ignored_line_comment",
      "ignored_block",
      "also_ignored",
      "STILL_IGNORED",
      "in_string",
      "in_raw",
      "internal_only",
      "SUPER_ONLY",
      "hidden_field",
      "X",
      "run",
      "test_only_export",
      "pub_tests::pub_test_only_export",
      "cfg_all_test_only",
      "imported_extern",
      "macro_body",
    ]) {
      assert.isFalse(names.has(forbidden), `unexpected ${forbidden}`);
    }
    const bySym = new Map(A.map(entries, (e) => [e.symbol, e]));
    assert.strictEqual(bySym.get("const_step")?.kind, "rust_pub_fn");
    assert.strictEqual(bySym.get("MAX_TICKS")?.kind, "rust_pub_const");
    assert.strictEqual(bySym.get("ffi_entry")?.kind, "rust_no_mangle");
    assert.strictEqual(bySym.get("wasm_tick")?.kind, "rust_pub_fn");
    assert.deepStrictEqual(bySym.get("wasm_tick")?.attributes, [
      "wasm_bindgen",
    ]);
    assert.deepStrictEqual(bySym.get("WasmState::apply")?.attributes, [
      "wasm_bindgen",
    ]);
    assert.deepStrictEqual(bySym.get("WasmState")?.attributes, [
      "wasm_bindgen",
    ]);

    const wasmFilter = evaluateCoverage({
      config: {
        boundaries: {
          wasmExports: {
            include: ["rust/src/**/*.rs"],
            exportKinds: ["rust_wasm_bindgen"],
          },
          pubFns: {
            include: ["rust/src/**/*.rs"],
            exportKinds: ["rust_pub_fn"],
          },
        },
      },
      configPath: "proofseam.json",
      specsPath: null,
      seamManifestPath: null,
      files: new Map([["rust/src/lib.rs", rustSrc]]),
      seams: [],
    });
    const wasmSyms = A.map(
      A.filter(wasmFilter.boundaries, (b) => b.boundary === "wasmExports"),
      (b) => b.symbol
    );
    assert.deepStrictEqual(wasmSyms, [
      "wasm_tick",
      "WasmState",
      "WasmState::apply",
    ]);
    const fnSyms = A.map(
      A.filter(wasmFilter.boundaries, (b) => b.boundary === "pubFns"),
      (b) => b.symbol
    );
    assert.isFalse(fnSyms.includes("WasmState"));
    assert.isTrue(fnSyms.includes("wasm_tick"));

    const lexErrors = [
      "/* unclosed comment",
      'const S: &str = "unclosed;',
      'const R: &str = r#"unclosed;',
      "#[wasm_bindgen\npub fn x() {}",
      "pub(crate fn bad() {}",
    ];
    for (const bad of lexErrors) {
      const err = extractRustExports({
        file: "rust/src/bad.rs",
        source: bad,
      });
      assert.isTrue(R.isFailure(err), bad);
    }
  });
