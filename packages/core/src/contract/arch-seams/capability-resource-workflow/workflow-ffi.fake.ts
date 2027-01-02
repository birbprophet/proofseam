import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";

import {
  encodeTraceJson,
  evaluateArchSeamsWithSources,
  sha256Digest,
} from "../../index.ts";

export const registerWorkflowFfiTests = () => {
  it.live(
    "workflow-ffi seam enforces CI path filters covering seam-mutating paths plus typed FFI and asset manifests",
    () =>
      E.gen(function* () {
        const assetPayload = "proofseam-asset-v1";
        const assetSha = sha256Digest(assetPayload);
        const assetLen = new TextEncoder().encode(assetPayload).byteLength;

        const toml = `[[workflow-ffi]]
name = "ci_and_bridge"

[workflow-ffi.workflow_filters]
workflows = [".github/workflows/ci.yml"]
required_triggers = ["pull_request", "push"]
seam_mutating_paths = ["patches/*", "proofseam.toml", "rust/src/ffi.rs"]
forbid_ignored_paths = ["patches/*"]

[workflow-ffi.ffi]
manifest = "ffi/bridge.json"
bindings = [
  { lang = "rust", path = "rust/src/ffi.rs" },
  { lang = "ts", path = "src/ffi.ts" },
]

[workflow-ffi.assets]
manifest = "assets/manifest.json"
verify_files = true
`;
        const cleanWorkflow = `name: ci
on:
  pull_request:
    paths:
      - "src/**"
      - "patches/**"
      - "proofseam.toml"
      - "rust/**"
  push:
    paths-ignore:
      - "docs/**"
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
`;
        const cleanFfiManifest = JSON.stringify({
          schemaVersion: "ffi-manifest/1",
          abi: "c",
          functions: [
            {
              name: "ps_step",
              params: [
                { name: "tick", type: "u64" },
                { name: "scale", type: "f64" },
              ],
              returns: "i32",
            },
          ],
        });
        const cleanRustFfi = `#[no_mangle]
pub extern "C" fn ps_step(tick: u64, scale: f64) -> i32 {
  0
}
`;
        const cleanTsFfi = `export const FFI_SYMBOLS = {
  ps_step: { args: ["u64", "f64"], returns: "i32" },
} as const;
`;
        const cleanAssetManifest = JSON.stringify({
          schemaVersion: "asset-manifest/1",
          assets: [
            {
              id: "shader_lut",
              path: "assets/lut.bin",
              mediaType: "application/octet-stream",
              sha256: assetSha,
              byteLength: assetLen,
              maxBytes: 1024,
            },
          ],
        });

        const cases = [
          { id: "clean", expectedCode: undefined },
          { id: "missing-trigger", expectedCode: "workflow-trigger-missing" },
          { id: "trigger-bool-scalar", expectedCode: "invalid-workflow-yaml" },
          { id: "trigger-num-scalar", expectedCode: "invalid-workflow-yaml" },
          { id: "trigger-mixed-array", expectedCode: "invalid-workflow-yaml" },
          { id: "patches-gap", expectedCode: "workflow-path-filter-gap" },
          { id: "patches-negated", expectedCode: "workflow-path-filter-gap" },
          { id: "patches-ignored", expectedCode: "workflow-path-ignored" },
          { id: "ffi-missing", expectedCode: "ffi-missing-symbol" },
          { id: "ffi-arity", expectedCode: "ffi-arity-mismatch" },
          { id: "ffi-type", expectedCode: "ffi-type-mismatch" },
          {
            id: "ffi-rust-unterminated-body",
            expectedCode: "invalid-ffi-manifest",
          },
          {
            id: "ffi-rust-trailing-garbage",
            expectedCode: "invalid-ffi-manifest",
          },
          {
            id: "ffi-rust-unterminated-str",
            expectedCode: "invalid-ffi-manifest",
          },
          { id: "asset-missing", expectedCode: "asset-missing" },
          { id: "asset-digest", expectedCode: "asset-digest-mismatch" },
          { id: "asset-size", expectedCode: "asset-size-mismatch" },
        ] as const;

        const result = yield* exhaustive({
          axes: { c: cases },
          prop: ({ c }) =>
            E.sync(() => {
              let wf = cleanWorkflow;
              let rustFfi = cleanRustFfi;
              let tsFfi = cleanTsFfi;
              let assetContent: string | null = assetPayload;
              let observedAssets:
                | ReadonlyArray<{
                    readonly path: string;
                    readonly sha256: string;
                    readonly byteLength: number;
                  }>
                | undefined;

              if (c.id === "missing-trigger") {
                wf = cleanWorkflow.replace(
                  '  push:\n    paths-ignore:\n      - "docs/**"\n',
                  ""
                );
              }
              if (c.id === "trigger-bool-scalar") {
                wf = cleanWorkflow.replace(
                  '  push:\n    paths-ignore:\n      - "docs/**"\n',
                  "  push: false\n"
                );
              }
              if (c.id === "trigger-num-scalar") {
                wf = cleanWorkflow.replace(
                  '  push:\n    paths-ignore:\n      - "docs/**"\n',
                  "  push: 1\n"
                );
              }
              if (c.id === "trigger-mixed-array") {
                wf = `name: ci
on:
  - pull_request
  - push
  - false
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
`;
              }
              if (c.id === "patches-gap") {
                wf = cleanWorkflow.replace('      - "patches/**"\n', "");
              }
              if (c.id === "patches-negated") {
                wf = cleanWorkflow.replace(
                  '      - "patches/**"\n',
                  '      - "patches/**"\n      - "!patches/**"\n'
                );
              }
              if (c.id === "patches-ignored") {
                wf = cleanWorkflow.replace('"docs/**"', '"patches/**"');
              }
              if (c.id === "ffi-missing") {
                rustFfi = "pub fn helper() {}\n";
              }
              if (c.id === "ffi-arity") {
                rustFfi = 'pub extern "C" fn ps_step(tick: u64) -> i32 { 0 }\n';
              }
              if (c.id === "ffi-type") {
                tsFfi =
                  'export const FFI_SYMBOLS = { ps_step: { args: ["u32", "f64"], returns: "i32" } } as const;\n';
              }
              if (c.id === "ffi-rust-unterminated-body") {
                rustFfi = `#[no_mangle]
pub extern "C" fn ps_step(tick: u64, scale: f64) -> i32 {
  0
`;
              }
              if (c.id === "ffi-rust-trailing-garbage") {
                rustFfi = `#[no_mangle]
pub extern "C" fn ps_step(tick: u64, scale: f64) -> i32 {
  0
}
???
`;
              }
              if (c.id === "ffi-rust-unterminated-str") {
                rustFfi = `#[no_mangle]
pub extern "C" fn ps_step(tick: u64, scale: f64) -> i32 {
  let _ = "unterminated;
  0
}
`;
              }
              if (c.id === "asset-missing") {
                assetContent = null;
              }
              if (c.id === "asset-digest") {
                assetContent = "proofseam-asset-v2";
              }
              if (c.id === "asset-size") {
                observedAssets = [
                  {
                    path: "assets/lut.bin",
                    sha256: assetSha,
                    byteLength: assetLen + 10,
                  },
                ];
              }

              const verdict = evaluateArchSeamsWithSources({
                toml,
                sources: [
                  { path: ".github/workflows/ci.yml", content: wf },
                  { path: "ffi/bridge.json", content: cleanFfiManifest },
                  { path: "rust/src/ffi.rs", content: rustFfi },
                  { path: "src/ffi.ts", content: tsFfi },
                  { path: "assets/manifest.json", content: cleanAssetManifest },
                  ...(assetContent === null
                    ? []
                    : [{ path: "assets/lut.bin", content: assetContent }]),
                ],
                observedAssets,
              });

              if (c.expectedCode === undefined) {
                assert.isTrue(verdict.accepted, encodeTraceJson(verdict));
              } else {
                assert.isFalse(verdict.accepted, c.id);
                assert.isTrue(
                  Arr.some(
                    verdict.violations,
                    (v) => v.code === c.expectedCode
                  ),
                  `${c.id}: expected ${c.expectedCode}, got ${encodeTraceJson(verdict.violations)}`
                );
              }
            }),
        });
        assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
      })
  );
};
