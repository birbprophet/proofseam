import { assert } from "@effect/vitest";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Result";

import {
  decodeCoverageConfigJson,
  evaluateCoverage,
  extractRustExports,
  extractSeamsFromManifestJson,
  extractSeamsFromSpecsJson,
  extractTsExports,
} from "../coverage.ts";

export const testR2SoundnessFixes = () =>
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
    assert(R.isSuccess(tsRes), R.isFailure(tsRes) ? tsRes.failure : "");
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
    assert(R.isSuccess(rustR2), R.isFailure(rustR2) ? rustR2.failure : "");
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
    assert.isTrue(A.some(partialEmpty.issues, (i) => i.code === "empty-glob"));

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
  });
