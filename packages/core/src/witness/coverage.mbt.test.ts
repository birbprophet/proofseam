import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as Str from "effect/String";

import {
  COVERAGE_SCHEMA_VERSION,
  type CoverageConfig,
  type CoverageSeamRef,
  decodeCoverageConfigJson,
  evaluateCoverage,
  extractRustExports,
  extractSeamsFromManifestJson,
  extractSeamsFromSpecsJson,
  extractTsExports,
  matchesSymbolPattern,
  renderCoverageReport,
} from "./coverage.ts";

it.live(
  "extracts TS and JS exports accurately with exact lines, kind filtering, and parse-error refusal",
  () =>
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
            assert.isTrue(
              R.isSuccess(res),
              R.isFailure(res) ? res.failure : ""
            );
            if (R.isFailure(res)) return;
            const bySym = new Map(A.map(res.success, (e) => [e.symbol, e]));
            assert.strictEqual(bySym.get(fnName)?.kind, "ts_function");
            assert.strictEqual(bySym.get(fnName)?.line, 1);
            assert.strictEqual(bySym.get("a")?.kind, "ts_const");
            assert.strictEqual(bySym.get(constName)?.kind, "ts_const");
            assert.strictEqual(bySym.get(constName)?.line, 2);
            assert.strictEqual(bySym.get("Registry")?.kind, "ts_class");
            assert.strictEqual(
              bySym.get("exportedHelper")?.kind,
              "ts_reexport"
            );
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
        seams: [
          { id: "s1", kind: "explicit", file: "src/a.ts", symbol: "run" },
        ],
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
    })
);

it.live(
  "lexes Rust exports cleanly across comments, raw strings, lifetimes, attributes, and visibility modifiers",
  () =>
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
      assert.isTrue(R.isSuccess(res), R.isFailure(res) ? res.failure : "");
      if (R.isFailure(res)) return;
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
    })
);

it.live(
  "rejects invalid configs, duplicate keys, prototype pollution, and escaping globs fail-closed",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          kind: [
            "empty",
            "duplicate-key",
            "proto-key",
            "constructor-boundary",
            "prototype-nested",
            "excess-prop",
            "escape-glob",
            "zero-min-seams",
            "empty-include",
            "valid",
          ] as const,
        },
        prop: ({ kind }) =>
          Effect.sync(() => {
            const payloads: Record<typeof kind, string> = {
              empty: JSON.stringify({ boundaries: {} }),
              "duplicate-key":
                '{"boundaries":{"a":{"include":["src/*.ts"]},"a":{"include":["src/*.js"]}}}',
              "proto-key":
                '{"boundaries":{"__proto__":{"include":["src/*.ts"]}}}',
              "constructor-boundary":
                '{"boundaries":{"constructor":{"include":["src/*.ts"]}}}',
              "prototype-nested":
                '{"boundaries":{"a":{"include":["src/*.ts"]}},"prototype":1}',
              "excess-prop":
                '{"boundaries":{"a":{"include":["src/*.ts"],"unknown":true}}}',
              "escape-glob":
                '{"boundaries":{"a":{"include":["../outside/*.ts"]}}}',
              "zero-min-seams":
                '{"boundaries":{"a":{"include":["src/*.ts"],"minSeams":0}}}',
              "empty-include": '{"boundaries":{"a":{"include":[]}}}',
              valid: JSON.stringify({
                boundaries: {
                  rewardFunctions: {
                    include: ["src/rewards/**/*.ts"],
                    exclude: ["src/rewards/**/*.test.ts"],
                    symbolPatterns: ["compute*"],
                    minSeams: 2,
                    requiredSeamKinds: ["mbt", "seam-manifest"],
                    seamMatch: "symbol-only",
                  },
                },
                seams: [
                  {
                    id: "reward-seam",
                    kind: "seam-manifest",
                    boundary: "rewardFunctions",
                    file: "src/rewards/payout.ts",
                    symbol: "computeReward",
                  },
                ],
              }),
            };
            const res = decodeCoverageConfigJson(payloads[kind]);
            assert.strictEqual(R.isSuccess(res), kind === "valid", kind);
            if (
              (kind === "proto-key" ||
                kind === "constructor-boundary" ||
                kind === "prototype-nested") &&
              R.isFailure(res)
            ) {
              assert.include(res.failure, "Forbidden prototype-pollution key");
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live(
  "evaluates seam coverage deterministically with deduping, required kinds, empty refusals, and digest sensitivity",
  () =>
    Effect.sync(() => {
      assert.isTrue(
        matchesSymbolPattern({ pattern: "commit*", symbol: "commitAction" })
      );
      assert.isTrue(
        matchesSymbolPattern({ pattern: "step_?", symbol: "step_1" })
      );
      assert.isFalse(
        matchesSymbolPattern({ pattern: "step_?", symbol: "step_12" })
      );

      const specs = extractSeamsFromSpecsJson(
        JSON.stringify({
          mbt: {
            "a.mbt.test.ts": { covers: ["src/a.ts", "src/b.ts"] },
            "dup.mbt.test.ts": { covers: ["src/b.ts"] },
          },
          specs: {
            "formal/sim.spock": { covers: ["src/a.ts"] },
          },
        })
      );
      assert.isTrue(R.isSuccess(specs));
      assert.isTrue(
        R.isFailure(
          extractSeamsFromSpecsJson(
            '{"mbt":{"constructor":{"covers":["src/a.ts"]}}}'
          )
        )
      );

      const manifest = extractSeamsFromManifestJson(
        JSON.stringify({
          manifest: {
            seams: [
              {
                id: "state-commit",
                entrypoints: [
                  {
                    file: "src/b.ts",
                    symbol: "commit",
                    exercisedBy: ["src/b.test.ts"],
                  },
                ],
                parity: [
                  {
                    stream: "ticks",
                    minVectors: 10,
                    rustFile: "rust/lib.rs",
                    tsFile: "src/a.ts",
                  },
                ],
              },
            ],
          },
        })
      );
      assert.isTrue(R.isSuccess(manifest));
      assert.isTrue(
        R.isFailure(extractSeamsFromManifestJson('{"__proto__":{},"seams":[]}'))
      );

      const seams: ReadonlyArray<CoverageSeamRef> = [
        ...(R.isSuccess(specs) ? specs.success : []),
        ...(R.isSuccess(manifest) ? manifest.success : []),
        { id: "a.mbt.test.ts", kind: "mbt", file: "src/a.ts" },
      ];
      const bGroup = {
        include: ["src/b.ts"],
        minSeams: 2,
        requiredSeamKinds: ["mbt", "seam-manifest"],
        seamMatch: "file-or-symbol",
      } as const;
      const aGroup = {
        include: ["src/a.ts"],
        minSeams: 1,
      } as const;
      const emptyAllowed = {
        include: ["missing/**/*.ts"],
        allowEmptyFiles: true,
        allowEmptySymbols: true,
      } as const;
      const emptyRefused = {
        include: ["none/**/*.ts"],
      } as const;
      const config: CoverageConfig = {
        boundaries: { bGroup, aGroup, emptyAllowed, emptyRefused },
      };
      const files = new Map([
        ["src/b.ts", "export function commit() { return 1; }\n"],
        ["src/a.ts", "export function step() { return 2; }\n"],
      ]);
      const r1 = evaluateCoverage({
        config,
        configPath: "proofseam.json",
        specsPath: "specs.json",
        seamManifestPath: "seam.json",
        files,
        seams,
      });
      const r2 = evaluateCoverage({
        config: {
          boundaries: { emptyRefused, emptyAllowed, aGroup, bGroup },
        },
        configPath: "proofseam.json",
        specsPath: "specs.json",
        seamManifestPath: "seam.json",
        files: new Map(A.reverse([...files.entries()])),
        seams: A.reverse(seams),
      });
      assert.strictEqual(r1.schemaVersion, COVERAGE_SCHEMA_VERSION);
      assert.strictEqual(r1.verdictDigest, r2.verdictDigest);
      assert.deepStrictEqual(r1.boundaries, r2.boundaries);
      assert.deepStrictEqual(r1.issues, r2.issues);
      assert.isFalse(r1.ok);
      assert.strictEqual(r1.coveredBoundaries, 2);
      assert.strictEqual(r1.uncoveredBoundaries, 0);
      assert.isTrue(
        A.some(
          r1.issues,
          (i) => i.code === "empty-glob" && i.boundary === "emptyRefused"
        )
      );
      assert.isTrue(
        A.some(
          r1.issues,
          (i) => i.code === "empty-boundary" && i.boundary === "emptyRefused"
        )
      );
      const aEntry = O.getOrUndefined(
        A.findFirst(r1.boundaries, (b) => b.symbol === "step")
      );
      assert.strictEqual(aEntry?.seamCount, 3);
      const rendered = renderCoverageReport(r1);
      assert.include(rendered, "proofseam coverage: FAIL");
      assert.include(rendered, r1.verdictDigest);

      const strictConfig: CoverageConfig = {
        boundaries: {
          onlySymbol: {
            include: ["src/a.ts"],
            seamMatch: "symbol-only",
            requiredSeamKinds: ["seam-manifest"],
          },
        },
      };
      const strictRep = evaluateCoverage({
        config: strictConfig,
        configPath: "proofseam.json",
        specsPath: "specs.json",
        seamManifestPath: null,
        files,
        seams,
      });
      assert.isFalse(strictRep.ok);
      assert.strictEqual(strictRep.blindSpots.length, 1);
      assert.notStrictEqual(strictRep.verdictDigest, r1.verdictDigest);
      assert.deepStrictEqual(strictRep.blindSpots[0]?.missingSeamKinds, [
        "seam-manifest",
      ]);
      assert.include(
        renderCoverageReport(strictRep),
        "BLIND_SPOT [onlySymbol]"
      );

      const dupOnly = evaluateCoverage({
        config: {
          boundaries: {
            dupCheck: { include: ["src/a.ts"], minSeams: 2 },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files,
        seams: [
          { id: "same", kind: "mbt", file: "src/a.ts" },
          { id: "same", kind: "mbt", file: "src/a.ts" },
        ],
      });
      assert.isFalse(dupOnly.ok);
      assert.strictEqual(dupOnly.blindSpots[0]?.seamCount, 1);

      const parseErrRep = evaluateCoverage({
        config: {
          boundaries: {
            broken: { include: ["src/bad.ts"] },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files: new Map([["src/bad.ts", "export const = ;"]]),
        seams: [],
      });
      assert.isFalse(parseErrRep.ok);
      assert.isTrue(
        A.some(parseErrRep.issues, (i) => i.code === "parse-error")
      );
    })
);

it.live(
  "enforces R2 soundness fixes for TS exports, Rust lexer/scoping/visibility, evidence validation, empty-glob groups, canonical diagnostics, and NUL rejection",
  () =>
    Effect.sync(() => {
      const tsSrc = A.join(
        [
          'export import alias = require("./lib");',
          'export import type TypeAlias = require("./lib");',
          "export declare enum DeclEnum { A }",
          "export declare namespace DeclNs { export const x: number; }",
          "export declare function declFn(): void;",
          "export declare class DeclCls {}",
          "export declare const DECL_C: number;",
          "export enum RealEnum { B }",
          "interface Hidden { id: string }",
          "type HiddenT = number;",
          "export { Hidden, HiddenT };",
          "interface Dual { id: string }",
          "const Dual = 1;",
          "export { Dual };",
          'import type { ImportedType } from "./other";',
          "export { ImportedType };",
        ],
        "\n"
      );
      const tsRes = extractTsExports({ file: "src/r2.ts", source: tsSrc });
      assert.isTrue(
        R.isSuccess(tsRes),
        R.isFailure(tsRes) ? tsRes.failure : ""
      );
      if (R.isFailure(tsRes)) return;
      const tsBySym = new Map(A.map(tsRes.success, (e) => [e.symbol, e.kind]));
      assert.strictEqual(tsBySym.get("alias"), "ts_reexport");
      assert.strictEqual(tsBySym.get("TypeAlias"), "ts_type");
      assert.strictEqual(tsBySym.get("DeclEnum"), "ts_type");
      assert.strictEqual(tsBySym.get("DeclNs"), "ts_type");
      assert.strictEqual(tsBySym.get("declFn"), "ts_type");
      assert.strictEqual(tsBySym.get("DeclCls"), "ts_type");
      assert.strictEqual(tsBySym.get("DECL_C"), "ts_type");
      assert.strictEqual(tsBySym.get("RealEnum"), "ts_const");
      assert.strictEqual(tsBySym.get("Hidden"), "ts_type");
      assert.strictEqual(tsBySym.get("HiddenT"), "ts_type");
      assert.strictEqual(tsBySym.get("Dual"), "ts_reexport");
      assert.strictEqual(tsBySym.get("ImportedType"), "ts_type");

      const rustR2Src = A.join(
        [
          "const EMOJI: char = '😀';",
          "const GREEK_CH: char = 'δ';",
          "pub fn δ() {}",
          "pub use std::fmt::{self, Debug};",
          "pub use std::io::{self as my_io, Write};",
          "pub use std::fs::{self as _, File};",
          "pub fn ok() {} pub mod a { pub fn ok() {} }",
          "pub struct Foo {}",
          "impl Foo { pub fn method() {} }",
          "impl<T> From<T> for Foo { }",
          "pub(crate) mod hidden {",
          "    pub fn internal() {}",
          "    #[no_mangle]",
          '    pub extern "C" fn ffi_from_hidden() {}',
          "    #[wasm_bindgen]",
          "    pub fn wasm_from_hidden() {}",
          "}",
          "mod priv_outer {",
          "    pub mod pub_inner {",
          "        pub fn should_not_leak() {}",
          "    }",
          "}",
          "pub mod α { pub fn β_1() {} }",
        ],
        "\n"
      );
      const rustR2 = extractRustExports({
        file: "rust/src/r2.rs",
        source: rustR2Src,
      });
      assert.isTrue(
        R.isSuccess(rustR2),
        R.isFailure(rustR2) ? rustR2.failure : ""
      );
      if (R.isFailure(rustR2)) return;
      const r2BySym = new Map(A.map(rustR2.success, (e) => [e.symbol, e]));
      for (const expected of [
        "δ",
        "fmt",
        "Debug",
        "my_io",
        "Write",
        "File",
        "ok",
        "a::ok",
        "Foo",
        "Foo::method",
        "hidden::ffi_from_hidden",
        "hidden::wasm_from_hidden",
        "α::β_1",
      ]) {
        assert.isTrue(r2BySym.has(expected), `missing ${expected}`);
      }
      assert.strictEqual(
        r2BySym.get("hidden::ffi_from_hidden")?.kind,
        "rust_no_mangle"
      );
      assert.strictEqual(
        r2BySym.get("hidden::wasm_from_hidden")?.kind,
        "rust_wasm_bindgen"
      );
      for (const forbidden of [
        "self",
        "hidden::internal",
        "internal",
        "priv_outer::pub_inner::should_not_leak",
        "should_not_leak",
      ]) {
        assert.isFalse(r2BySym.has(forbidden), `unexpected ${forbidden}`);
      }

      const unbalancedCases = [
        "pub fn ok() {} fn broken() { pub fn lost() {}",
        "pub fn ok() {} }",
        "pub fn ok() (]",
        "pub fn ok( {",
      ];
      for (const src of unbalancedCases) {
        const res = extractRustExports({ file: "rust/src/u.rs", source: src });
        assert.isTrue(R.isFailure(res), src);
      }

      const qualCov = evaluateCoverage({
        config: {
          boundaries: {
            api: {
              include: ["rust/src/u.rs"],
              seamMatch: "symbol-only",
            },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files: new Map([
          ["rust/src/u.rs", "pub fn ok() {} pub mod a { pub fn ok() {} }\n"],
        ]),
        seams: [
          { id: "s1", kind: "explicit", file: "rust/src/u.rs", symbol: "ok" },
        ],
      });
      assert.isFalse(qualCov.ok);
      assert.strictEqual(qualCov.coveredBoundaries, 1);
      assert.strictEqual(qualCov.uncoveredBoundaries, 1);
      assert.strictEqual(qualCov.blindSpots[0]?.symbol, "a::ok");

      const dedupManifest = extractSeamsFromManifestJson(
        JSON.stringify({
          seams: [
            {
              id: "s",
              entrypoints: [{ file: "src/a.ts", symbol: "run" }],
              parity: [
                {
                  stream: "ticks",
                  rustFile: "rust/lib.rs",
                  tsFile: "src/a.ts",
                },
                {
                  stream: "events",
                  rustFile: "rust/lib.rs",
                  tsFile: "src/a.ts",
                },
              ],
            },
          ],
        })
      );
      assert.isTrue(R.isSuccess(dedupManifest));
      const dedupRep = evaluateCoverage({
        config: {
          boundaries: {
            b: { include: ["src/a.ts"], minSeams: 2 },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: "seams.json",
        files: new Map([["src/a.ts", "export function run() { return 1; }\n"]]),
        seams: R.isSuccess(dedupManifest) ? dedupManifest.success : [],
      });
      assert.isFalse(dedupRep.ok);
      assert.strictEqual(dedupRep.blindSpots[0]?.seamCount, 1);
      assert.deepStrictEqual(dedupRep.blindSpots[0]?.matchedSeams, [
        "seam-manifest:s",
      ]);

      const badSpecs = [
        '{"mbt":{"":{"covers":["a.ts"]}}}',
        '{"mbt":{"   ":{"covers":["a.ts"]}}}',
        '{"mbt":{"ok":null}}',
        '{"mbt":{"ok":{}}}',
        '{"mbt":{"ok":{"covers":[""]}}}',
        '{"mbt":{"ok":{"covers":["../escape.ts"]}}}',
        '{"mbt":{"bad\\u0000name":{"covers":["a.ts"]}}}',
        '{"specs":{"":{"covers":["a.ts"]}}}',
      ];
      for (const raw of badSpecs) {
        assert.isTrue(R.isFailure(extractSeamsFromSpecsJson(raw)), raw);
      }

      const badManifests = [
        '{"seams":[{"id":"s","parity":[{"tsFile":"a.ts"}]}]}',
        '{"seams":[{"id":"s","parity":[{"stream":"ticks","tsFile":"a.ts"}]}]}',
        '{"seams":[{"id":"s","parity":[{"stream":"ticks","rustFile":"a.rs"}]}]}',
        '{"seams":[{"id":"s","parity":[null]}]}',
        '{"seams":[{"id":"s","entrypoints":[{"file":"a.ts"}]}]}',
        '{"seams":[{"id":"","entrypoints":[]}]}',
        '{"seams":[null]}',
        '{"manifest":"nope","seams":[]}',
        '{"seams":[{"id":"s\\u0000x","entrypoints":[]}]}',
        '{"seams":[{"id":"s","entrypoints":[{"file":"a.ts","symbol":"f\\u0000x"}]}]}',
      ];
      for (const raw of badManifests) {
        assert.isTrue(R.isFailure(extractSeamsFromManifestJson(raw)), raw);
      }

      const partialEmpty = evaluateCoverage({
        config: {
          boundaries: {
            mixed: {
              include: ["src/a.ts", "src/missing.ts"],
            },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files: new Map([["src/a.ts", "export function run() { return 1; }\n"]]),
        seams: [{ id: "s1", kind: "explicit", file: "src/a.ts" }],
      });
      assert.isFalse(partialEmpty.ok);
      assert.strictEqual(partialEmpty.groups[0]?.ok, false);
      assert.isTrue(
        A.some(partialEmpty.issues, (i) => i.code === "empty-glob")
      );

      const p1 = decodeCoverageConfigJson(
        '{"constructor":1,"prototype":2,"boundaries":{"a":{"include":["src/*.ts"]}}}'
      );
      const p2 = decodeCoverageConfigJson(
        '{"prototype":2,"constructor":1,"boundaries":{"a":{"include":["src/*.ts"]}}}'
      );
      assert.isTrue(R.isFailure(p1) && R.isFailure(p2));
      if (R.isFailure(p1) && R.isFailure(p2)) {
        assert.strictEqual(p1.failure, p2.failure);
        assert.include(p1.failure, '"constructor" at $');
        assert.include(p1.failure, '"prototype" at $');
      }

      const nulConfigs = [
        '{"boundaries":{"a\\u0000b":{"include":["src/*.ts"]}}}',
        '{"boundaries":{"a":{"include":["src/*.ts"]}},"seams":[{"id":"s\\u00001","file":"src/a.ts"}]}',
        '{"boundaries":{"a":{"include":["src/*.ts"]}},"seams":[{"id":"s1","file":"src/a.ts","symbol":"f\\u00001"}]}',
      ];
      for (const raw of nulConfigs) {
        assert.isTrue(R.isFailure(decodeCoverageConfigJson(raw)), raw);
      }
    })
);

it.live(
  "preserves canonical generic impl targets, restricted-module inherent impls, balanced const-generic impl headers, and type-only default identifier exports",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x565_0003,
        runs: 24,
        gen: (t) => ({
          tyA: t.pick(["u8", "u16", "u32", "usize"] as const) ?? "u8",
          tyB: t.pick(["u8", "u16", "u32", "usize"] as const) ?? "u16",
          pad: t.int(0, 2),
        }),
        prop: ({ tyA, tyB, pad }) =>
          Effect.sync(() => {
            const ws = Str.repeat(pad)(" ");
            const other = tyA === tyB ? "i64" : tyB;
            const src = A.join(
              [
                `impl Foo<${ws}${tyA}${ws}> { pub fn method() {} }`,
                `impl Foo<${other}> { pub fn method() {} }`,
                `impl Foo<{${ws}1${ws}+${ws}1${ws}}> { pub fn lost() {} }`,
                "impl Foo { pub fn plain() {} }",
              ],
              "\n"
            );
            const res = extractRustExports({
              file: "rust/src/generics.rs",
              source: src,
            });
            assert.isTrue(
              R.isSuccess(res),
              R.isFailure(res) ? res.failure : ""
            );
            if (R.isFailure(res)) return;
            const syms = new Set(A.map(res.success, (e) => e.symbol));
            assert.isTrue(syms.has(`Foo<${tyA}>::method`), src);
            assert.isTrue(syms.has(`Foo<${other}>::method`), src);
            assert.isTrue(syms.has("Foo<{1+1}>::lost"), src);
            assert.isTrue(syms.has("Foo::plain"), src);
            assert.isFalse(syms.has("Foo::method"), src);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const traitAndConstSrc = A.join(
        [
          "pub struct Foo<T>(T);",
          "impl Foo<u8> { pub fn method() {} }",
          "impl Foo<u16> { pub fn method() {} }",
          "impl Foo<{1 + 1}> { pub fn lost() {} }",
          "impl Foo<{ 1 > 0 }> { pub fn gt_const() {} }",
          "impl Foo<{ if 1 < 2 { 3 } else { 4 } }> { pub fn nested_braces() {} }",
          "impl Foo<[u8; { 1 + 1 }]> { pub fn arr_const() {} }",
          "impl Foo<fn(u8) -> u16> { pub fn fn_ptr() {} }",
          "impl Foo<Bar<u8>> { pub fn nested_generic() {} }",
          "impl<T> Foo<T> where [(); { 1 + 1 }]: Sized { pub fn where_const() {} }",
          "impl TraitA for Foo<u8> { #[wasm_bindgen] pub fn hook() {} }",
          "impl TraitB for Foo<u8> { #[wasm_bindgen] pub fn hook() {} }",
          "pub(crate) mod hidden {",
          "    impl super::Foo<u8> { pub fn hidden_lost() {} }",
          "    impl crate::Foo<u16> { pub fn via_crate() {} }",
          "    impl super::Foo<u32> { pub(crate) fn crate_only() {} }",
          "    #[cfg(test)]",
          "    impl super::Foo<u64> { pub fn test_only_impl() {} }",
          "    pub fn internal() {}",
          "}",
          "mod priv_outer {",
          "    impl crate::Foo<i8> { pub fn from_priv_mod() {} }",
          "    pub fn priv_fn() {}",
          "}",
          "pub mod outer {",
          "    pub struct Bar;",
          "    impl self::Bar { pub fn via_self() {} }",
          "    pub(crate) mod inner {",
          "        impl super::Bar { pub fn via_super_nested() {} }",
          "    }",
          "}",
          "#[cfg(test)]",
          "mod tests {",
          "    impl super::Foo<i32> { pub fn in_cfg_test_mod() {} }",
          "}",
        ],
        "\n"
      );
      const rustR3 = extractRustExports({
        file: "rust/src/r3.rs",
        source: traitAndConstSrc,
      });
      assert.isTrue(
        R.isSuccess(rustR3),
        R.isFailure(rustR3) ? rustR3.failure : ""
      );
      if (R.isFailure(rustR3)) return;
      const r3Syms = new Set(A.map(rustR3.success, (e) => e.symbol));
      for (const expected of [
        "Foo",
        "Foo<u8>::method",
        "Foo<u16>::method",
        "Foo<{1+1}>::lost",
        "Foo<{1>0}>::gt_const",
        "Foo<{if 1<2{3}else{4}}>::nested_braces",
        "Foo<[u8;{1+1}]>::arr_const",
        "Foo<fn(u8)->u16>::fn_ptr",
        "Foo<Bar<u8>>::nested_generic",
        "Foo<T>::where_const",
        "<Foo<u8> as TraitA>::hook",
        "<Foo<u8> as TraitB>::hook",
        "Foo<u8>::hidden_lost",
        "Foo<u16>::via_crate",
        "Foo<i8>::from_priv_mod",
        "outer::Bar::via_self",
        "outer::Bar::via_super_nested",
      ]) {
        assert.isTrue(r3Syms.has(expected), `missing ${expected}`);
      }
      for (const forbidden of [
        "Foo::method",
        "Foo<u32>::crate_only",
        "Foo<u64>::test_only_impl",
        "Foo<i32>::in_cfg_test_mod",
        "hidden::internal",
        "internal",
        "priv_outer::priv_fn",
        "priv_fn",
        "hidden::Foo<u8>::hidden_lost",
      ]) {
        assert.isFalse(r3Syms.has(forbidden), `unexpected ${forbidden}`);
      }

      const genCov = evaluateCoverage({
        config: {
          boundaries: {
            api: {
              include: ["rust/src/r3.rs"],
              seamMatch: "symbol-only",
            },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files: new Map([
          [
            "rust/src/r3.rs",
            "impl Foo<u8> { pub fn method() {} }\nimpl Foo<u16> { pub fn method() {} }\npub struct Foo;\npub(crate) mod hidden { impl super::Foo { pub fn lost() {} } pub fn internal() {} }\n",
          ],
        ]),
        seams: [
          {
            id: "s1",
            kind: "explicit",
            file: "rust/src/r3.rs",
            symbol: "Foo<u8>::method",
          },
          {
            id: "s2",
            kind: "explicit",
            file: "rust/src/r3.rs",
            symbol: "Foo",
          },
        ],
      });
      assert.isFalse(genCov.ok);
      assert.deepStrictEqual(
        A.map(genCov.blindSpots, (b) => b.symbol),
        ["Foo<u16>::method", "Foo::lost"]
      );

      const defaultTypeCases = [
        {
          file: "src/default-iface.ts",
          source: "interface Hidden { id: string }\nexport default Hidden;\n",
          symbol: "Hidden",
          kind: "ts_type",
          runtimeCount: 0,
        },
        {
          file: "src/default-type.ts",
          source: "type AliasHidden = string;\nexport default AliasHidden;\n",
          symbol: "AliasHidden",
          kind: "ts_type",
          runtimeCount: 0,
        },
        {
          file: "src/default-dual.ts",
          source:
            "interface Dual { id: string }\nconst Dual = 1;\nexport default Dual;\n",
          symbol: "Dual",
          kind: "ts_default",
          runtimeCount: 1,
        },
        {
          file: "src/default-declare.ts",
          source: "declare const Amb: number;\nexport default Amb;\n",
          symbol: "Amb",
          kind: "ts_type",
          runtimeCount: 0,
        },
        {
          file: "src/default-val.ts",
          source: "const Val = 42;\nexport default Val;\n",
          symbol: "Val",
          kind: "ts_default",
          runtimeCount: 1,
        },
      ] as const;
      for (const tc of defaultTypeCases) {
        const res = extractTsExports({ file: tc.file, source: tc.source });
        assert.isTrue(
          R.isSuccess(res),
          R.isFailure(res) ? res.failure : tc.file
        );
        if (R.isFailure(res)) continue;
        assert.strictEqual(res.success.length, 1, tc.file);
        assert.strictEqual(res.success[0]?.symbol, tc.symbol, tc.file);
        assert.strictEqual(res.success[0]?.kind, tc.kind, tc.file);
        const rep = evaluateCoverage({
          config: {
            boundaries: {
              runtime: {
                include: [tc.file],
                allowEmptySymbols: true,
              },
            },
          },
          configPath: "proofseam.json",
          specsPath: null,
          seamManifestPath: null,
          files: new Map([[tc.file, tc.source]]),
          seams: [],
        });
        assert.strictEqual(
          rep.groups[0]?.totalBoundaries,
          tc.runtimeCount,
          tc.file
        );
      }
    })
);
