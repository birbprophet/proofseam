import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";

import {
  encodeTraceJson,
  evaluateArchSeamsWithSources,
  sha256Digest,
} from "../index.ts";

export const registerCapabilityResourceWorkflowTests = () => {
  it.live(
    "capability-isolation seam blocks forbidden DOM, WebGL, network, filesystem imports/globals, dynamic eval, and failed runtime probes",
    () =>
      E.gen(function* () {
        const toml = `[[capability-isolation]]
name = "pure_sim"
entry = "src/sim.ts"
forbid = ["dom", "webgl", "network", "filesystem"]
allow_imports = ["effect/Array"]
require_runtime_probe = true
`;
        const cleanSim = `import * as A from "effect/Array";
import { add } from "./math.ts";
export const step = (xs: ReadonlyArray<number>) => {
  const window = 4;
  return A.map(xs, (x) => add(x, window));
};
`;
        const cleanMath = `export const add = (a: number, b: number) => a + b;\n`;

        const cases = [
          { id: "clean", expectedCode: undefined },
          { id: "fs-import", expectedCode: "forbidden-capability-import" },
          {
            id: "fs-import-no-allowlist",
            expectedCode: "forbidden-capability-import",
          },
          { id: "http-import", expectedCode: "forbidden-capability-import" },
          {
            id: "unlisted-import",
            expectedCode: "forbidden-capability-import",
          },
          { id: "dom-global", expectedCode: "forbidden-capability-global" },
          { id: "webgl-ctx", expectedCode: "forbidden-capability-global" },
          { id: "fetch-global", expectedCode: "forbidden-capability-global" },
          {
            id: "globalThis-fetch",
            expectedCode: "forbidden-capability-global",
          },
          {
            id: "transitive-fs",
            expectedCode: "forbidden-capability-import",
          },
          { id: "dynamic-import", expectedCode: "dynamic-capability-import" },
          { id: "eval-call", expectedCode: "dynamic-capability-import" },
          { id: "missing-probe", expectedCode: "runtime-probe-missing" },
          { id: "failed-probe", expectedCode: "runtime-probe-failed" },
        ] as const;

        const result = yield* exhaustive({
          axes: { c: cases },
          prop: ({ c }) =>
            E.sync(() => {
              let activeToml = toml;
              let sim = cleanSim;
              let math = cleanMath;
              let probes:
                | ReadonlyArray<{
                    readonly seamName: string;
                    readonly entry: string;
                    readonly ok: boolean;
                    readonly blockedCapabilities: ReadonlyArray<
                      "dom" | "webgl" | "network" | "filesystem"
                    >;
                    readonly error?: string;
                  }>
                | undefined = [
                {
                  seamName: "pure_sim",
                  entry: "src/sim.ts",
                  ok: true,
                  blockedCapabilities: [],
                },
              ];

              if (c.id === "fs-import")
                sim = 'import * as fs from "node:fs";\nexport const x = fs;\n';
              if (c.id === "fs-import-no-allowlist") {
                activeToml = toml.replace(
                  'allow_imports = ["effect/Array"]\n',
                  ""
                );
                sim = 'import * as fs from "node:fs";\nexport const x = fs;\n';
              }
              if (c.id === "http-import")
                sim =
                  'import * as http from "node:http";\nexport const x = http;\n';
              if (c.id === "unlisted-import")
                sim =
                  'import * as S from "effect/String";\nexport const x = S;\n';
              if (c.id === "dom-global")
                sim = "export const t = () => document.title;\n";
              if (c.id === "webgl-ctx")
                sim =
                  'export const g = (c: { getContext: (k: string) => unknown }) => c.getContext("webgl2");\n';
              if (c.id === "fetch-global")
                sim = 'export const r = () => fetch("https://example.com");\n';
              if (c.id === "globalThis-fetch")
                sim = "export const r = () => globalThis.fetch;\n";
              if (c.id === "transitive-fs")
                math =
                  'import * as fs from "node:fs";\nexport const add = (a: number, b: number) => a + b + Number(Boolean(fs));\n';
              if (c.id === "dynamic-import")
                sim = "export const load = (p: string) => import(p);\n";
              if (c.id === "eval-call")
                sim = 'export const bad = () => eval("1+1");\n';
              if (c.id === "missing-probe") probes = undefined;
              if (c.id === "failed-probe")
                probes = [
                  {
                    seamName: "pure_sim",
                    entry: "src/sim.ts",
                    ok: false,
                    blockedCapabilities: ["network"],
                    error: "PROOFSEAM_CAPABILITY_BLOCKED:network:fetch",
                  },
                ];

              const verdict = evaluateArchSeamsWithSources({
                toml: activeToml,
                sources: [
                  { path: "src/sim.ts", content: sim },
                  { path: "src/math.ts", content: math },
                ],
                runtimeProbes: probes,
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

  it.live(
    "resource-registry seam enforces scoped read/write guards, erasure coverage, and exhaustive domain union handling",
    () =>
      E.gen(function* () {
        const baseToml = `[[resource-registry]]
name = "tenant_seams"
scope_key = "tenantId"

[[resource-registry.resources]]
id = "orders_table"
kind = "table"
resource_name = "orders"
read_files = ["src/orders-read.ts"]
write_files = ["src/orders-write.ts"]
erasure_files = ["src/orders-erase.ts"]
guard_symbols = ["assertTenant"]

[[resource-registry.outcome_unions]]
name = "OrderOutcome"
definition_file = "src/order-outcome.ts"
discriminant = "_tag"
variants = ["Accepted", "Rejected", "Conflict"]
adapter_files = ["src/order-adapter.ts"]
`;
        const cleanRead = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.query("orders", tenantId);
}
`;
        const cleanWrite = `export function saveOrder(tenantId: string, db: { insert: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.insert("orders", tenantId);
}
`;
        const cleanErase = `export function eraseTenant(tenantId: string, db: { deleteWhere: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.deleteWhere("orders", tenantId);
}
`;
        const cleanUnion = `export type OrderOutcome =
  | { readonly _tag: "Accepted"; readonly id: string }
  | { readonly _tag: "Rejected"; readonly reason: string }
  | { readonly _tag: "Conflict" };
`;
        const cleanAdapter = `export function toHttpStatus(o: { readonly _tag: string }): number {
  switch (o._tag) {
    case "Accepted":
      return 200;
    case "Rejected":
      return 400;
    case "Conflict":
      return 409;
    default:
      return 500;
  }
}
`;

        const cases = [
          { id: "clean", expectedCode: undefined },
          { id: "unguarded-read", expectedCode: "unguarded-resource-read" },
          {
            id: "unguarded-read-no-guards",
            expectedCode: "unguarded-resource-read",
          },
          { id: "unused-guard-ref", expectedCode: "unguarded-resource-read" },
          {
            id: "unused-guard-ref-scoped",
            expectedCode: "unguarded-resource-read",
          },
          { id: "guard-wrong-arg", expectedCode: "unguarded-resource-read" },
          { id: "guard-after-read", expectedCode: "unguarded-resource-read" },
          { id: "conditional-guard", expectedCode: "unguarded-resource-read" },
          {
            id: "optional-guard-call",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "optional-receiver-guard-call",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "optional-call-arg-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "optional-computed-key-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "do-while-post-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "do-while-continue-bypass",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "var-destructure-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "var-destructure-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "for-of-destructure-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "for-of-destructure-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "assign-destructure-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "assign-destructure-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "catch-destructure-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "catch-destructure-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "param-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "param-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "arrow-param-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "method-param-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "closure-param-default-read",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "closure-param-default-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "top-level-unguarded-with-helper",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "switch-case-test-fallthrough-guard",
            expectedCode: "unguarded-resource-read",
          },
          {
            id: "missing-guard-write",
            expectedCode: "unguarded-resource-write",
          },
          { id: "empty-erasure", expectedCode: "missing-resource-erasure" },
          {
            id: "erasure-no-delete",
            expectedCode: "uncovered-resource-erasure",
          },
          { id: "union-drift", expectedCode: "outcome-union-drift" },
          {
            id: "unhandled-variant",
            expectedCode: "unhandled-outcome-variant",
          },
          { id: "stale-variant", expectedCode: "stale-outcome-variant" },
        ] as const;

        const result = yield* exhaustive({
          axes: { c: cases },
          prop: ({ c }) =>
            E.sync(() => {
              let toml = baseToml;
              let read = cleanRead;
              let write = cleanWrite;
              let erase = cleanErase;
              let union = cleanUnion;
              let adapter = cleanAdapter;

              if (c.id === "unguarded-read") {
                read = `export function listOrders(db: { query: (t: string) => unknown }) {
  assertTenant("global");
  return db.query("orders");
}
`;
              }
              if (c.id === "unguarded-read-no-guards") {
                toml = baseToml.replace(
                  'guard_symbols = ["assertTenant"]\n',
                  ""
                );
                read = `export function listOrders(db: { query: (t: string) => unknown }) {
  return db.query("orders");
}
`;
              }
              if (c.id === "unused-guard-ref") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string) => unknown }) {
  void assertTenant;
  return db.query("orders");
}
`;
              }
              if (c.id === "unused-guard-ref-scoped") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const ref = assertTenant;
  void ref;
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "guard-wrong-arg") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant("global");
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "guard-after-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const rows = db.query("orders", tenantId);
  assertTenant(tenantId);
  return rows;
}
`;
              }
              if (c.id === "optional-guard-call") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant?.(tenantId);
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "optional-receiver-guard-call") {
                read = `export function listOrders(tenantId: string, ctx: { auth?: { assertTenant: (k: string) => void } } | undefined, db: { query: (t: string, k: string) => unknown }) {
  ctx?.auth?.assertTenant(tenantId);
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "optional-call-arg-guard") {
                read = `export function listOrders(tenantId: string, ctx: { run: (v: unknown) => unknown } | undefined, db: { query: (t: string, k: string) => unknown }) {
  ctx?.run(assertTenant(tenantId));
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "optional-computed-key-guard") {
                read = `export function listOrders(tenantId: string, ctx: Record<string, unknown> | undefined, db: { query: (t: string, k: string) => unknown }) {
  void ctx?.[assertTenant(tenantId)];
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "do-while-post-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  do {
    db.query("orders", tenantId);
  } while (assertTenant(tenantId));
}
`;
              }
              if (c.id === "do-while-continue-bypass") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, skip: boolean) {
  do {
    if (skip) continue;
    assertTenant(tenantId);
  } while (db.query("orders", tenantId));
}
`;
              }
              if (c.id === "var-destructure-default-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  const { x = db.query("orders", tenantId) } = input;
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
              }
              if (c.id === "var-destructure-default-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  const { x = assertTenant(tenantId) } = input;
  void x;
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "for-of-destructure-default-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, items: ReadonlyArray<{ x?: unknown }>) {
  for (const { x = db.query("orders", tenantId) } of items) {
    assertTenant(tenantId);
    void [x, db.query("orders", tenantId)];
  }
}
`;
              }
              if (c.id === "for-of-destructure-default-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, items: ReadonlyArray<{ x?: unknown }>) {
  for (const { x = assertTenant(tenantId) } of items) {
    void x;
    db.query("orders", tenantId);
  }
}
`;
              }
              if (c.id === "assign-destructure-default-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  let x: unknown;
  ({ x = db.query("orders", tenantId) } = input);
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
              }
              if (c.id === "assign-destructure-default-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  let x: unknown;
  ({ x = assertTenant(tenantId) } = input);
  void x;
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "catch-destructure-default-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, run: () => void) {
  try {
    run();
  } catch ({ msg = db.query("orders", tenantId) }: any) {
    assertTenant(tenantId);
    return [msg, db.query("orders", tenantId)];
  }
  return undefined;
}
`;
              }
              if (c.id === "catch-destructure-default-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, run: () => void) {
  try {
    run();
  } catch ({ msg = assertTenant(tenantId) }: any) {
    void msg;
    return db.query("orders", tenantId);
  }
  return undefined;
}
`;
              }
              if (c.id === "param-default-read") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) {
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
              }
              if (c.id === "param-default-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = assertTenant(tenantId)) {
  void x;
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "arrow-param-default-read") {
                read = `export const listOrders = (tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) => {
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
};
`;
              }
              if (c.id === "method-param-default-read") {
                read = `export class OrdersRepo {
  listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) {
    assertTenant(tenantId);
    return [x, db.query("orders", tenantId)];
  }
}
`;
              }
              if (c.id === "closure-param-default-read") {
                read = `export function outer(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const read = (x = db.query("orders", tenantId)) => {
    assertTenant(tenantId);
    return [x, db.query("orders", tenantId)];
  };
  assertTenant(tenantId);
  return read();
}
`;
              }
              if (c.id === "closure-param-default-guard") {
                read = `export function outer(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const read = (x = assertTenant(tenantId)) => {
    void x;
    return db.query("orders", tenantId);
  };
  return read(1);
}
`;
              }
              if (c.id === "top-level-unguarded-with-helper") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.query("orders", tenantId);
}
db.query("orders", tenantId);
`;
              }
              if (c.id === "switch-case-test-fallthrough-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, tag: unknown) {
  switch (tag) {
    case 0:
    case assertTenant(tenantId):
      return db.query("orders", tenantId);
    default:
      return undefined;
  }
}
`;
              }
              if (c.id === "conditional-guard") {
                read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, ok: boolean) {
  if (ok) {
    assertTenant(tenantId);
  }
  return db.query("orders", tenantId);
}
`;
              }
              if (c.id === "missing-guard-write") {
                write = `export function saveOrder(tenantId: string, db: { insert: (t: string, k: string) => unknown }) {
  return db.insert("orders", tenantId);
}
`;
              }
              if (c.id === "empty-erasure") {
                toml = baseToml.replace(
                  'erasure_files = ["src/orders-erase.ts"]',
                  "erasure_files = []"
                );
              }
              if (c.id === "erasure-no-delete") {
                erase = `export function eraseTenant(tenantId: string, db: { select: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.select("orders", tenantId);
}
`;
              }
              if (c.id === "union-drift") {
                union = `export type OrderOutcome =
  | { readonly _tag: "Accepted"; readonly id: string }
  | { readonly _tag: "Rejected"; readonly reason: string }
  | { readonly _tag: "Conflict" }
  | { readonly _tag: "TimedOut" };
`;
              }
              if (c.id === "unhandled-variant") {
                adapter = cleanAdapter.replace(
                  '    case "Conflict":\n      return 409;\n',
                  ""
                );
              }
              if (c.id === "stale-variant") {
                adapter = cleanAdapter.replace(
                  "    default:",
                  '    case "Ghost":\n      return 418;\n    default:'
                );
              }

              const verdict = evaluateArchSeamsWithSources({
                toml,
                sources: [
                  { path: "src/orders-read.ts", content: read },
                  { path: "src/orders-write.ts", content: write },
                  { path: "src/orders-erase.ts", content: erase },
                  { path: "src/order-outcome.ts", content: union },
                  { path: "src/order-adapter.ts", content: adapter },
                ],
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
