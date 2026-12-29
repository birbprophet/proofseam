import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";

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
        "apply",
        "ffi_entry",
        "prod_only_export",
        "nested_export",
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
      assert.deepStrictEqual(bySym.get("apply")?.attributes, ["wasm_bindgen"]);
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
      assert.deepStrictEqual(wasmSyms, ["wasm_tick", "WasmState", "apply"]);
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
