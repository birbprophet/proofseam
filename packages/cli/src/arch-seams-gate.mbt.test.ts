import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import { inspectConfigPairTexts } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import { encCheck, renderCheck, runCheck } from "./cli-check.ts";
import * as CliContract from "./contract.ts";
import { main, runCli } from "./index.ts";

const ArchSeamsGateReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("gate"),
  gate: S.Literal("arch-seams"),
  ok: S.Boolean,
  verdict: C.ArchSeamsVerdict,
  error: S.Null,
});
const decGate = S.decodeSync(S.fromJsonString(ArchSeamsGateReport));

const withTempDir = <X, Err>(fn: (dir: string) => E.Effect<X, Err>) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-arch-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const writeFile = (root: string, rel: string, content: string | Uint8Array) => {
  const abs = path.join(root, rel);
  fs.mkdirSync(path.dirname(abs), { recursive: true });
  fs.writeFileSync(abs, content);
};

const runGate = (args: ReadonlyArray<string>) =>
  runCli(["gate", "arch-seams", ...args]).pipe(E.provide(NodeServices.layer));

it.live(
  "evaluates arch-seams gate in inline JSON mode and enforces fail-closed verdicts",
  () =>
    E.gen(function* () {
      const toml = `[[capability-isolation]]
name = "pure_math"
entry = "src/math.ts"
forbid = ["dom", "network"]
`;
      const cases = [
        {
          name: "passing",
          content: "export const add = (a: number, b: number) => a + b;\n",
          expectedOk: true,
        },
        {
          name: "violating",
          content: 'export const load = () => fetch("https://example.com");\n',
          expectedOk: false,
        },
      ] as const;

      const result = yield* exhaustive({
        axes: { c: cases },
        prop: ({ c }) =>
          withTempDir((dir) =>
            E.gen(function* () {
              const envFile = path.join(dir, "input.json");
              fs.writeFileSync(
                envFile,
                JSON.stringify({
                  schemaVersion: C.ARCH_SEAMS_SCHEMA_VERSION,
                  toml,
                  sources: [{ path: "src/math.ts", content: c.content }],
                })
              );
              const res = yield* runGate([envFile, "--json"]);
              const rep = decGate(res.output);
              assert.strictEqual(rep.ok, c.expectedOk, c.name);
              assert.strictEqual(res.exitCode, c.expectedOk ? 0 : 2, c.name);
              assert.strictEqual(rep.verdict.accepted, c.expectedOk, c.name);
            })
          ),
      });
      assert.strictEqual(result._tag, "Passed", C.encodeTraceJson(result));
    })
);

it.live(
  "evaluates proofseam.toml on disk with live runtime capability isolation probes, binary asset hashes, and symlink refusal",
  () =>
    E.gen(function* () {
      const cases = [
        "clean-all-five",
        "runtime-fetch-blocked",
        "runtime-fs-blocked",
        "binary-asset-tampered",
        "symlink-escape",
        "inline-plus-cwd",
        "observed-assets-plus-cwd",
        "observed-commits-plus-cwd",
        "runtime-probes-plus-cwd",
      ] as const;

      const result = yield* exhaustive({
        axes: { mode: cases },
        prop: ({ mode }) =>
          withTempDir((dir) =>
            E.gen(function* () {
              const bin = Uint8Array.from([0x00, 0x7f, 0xaa, 0xff, 0x10, 0x20]);
              const binSha = `sha256:${createHash("sha256").update(bin).digest("hex")}`;
              const codeSrc =
                "export const applyTick = (x: number) => x + 1;\n";
              const codeSha = C.sha256Digest(codeSrc);

              writeFile(
                dir,
                "formal/tick.spock",
                `struct State { tick: Int }
impl State {
  action init() -> State ensures result.tick == 0 { State { tick: 0 } }
  action step(self) -> State requires self.tick >= 0 ensures result.tick == self.tick + 1 { State { tick: self.tick + 1 } }
}
model tick_model { init = State::init; expect = ok; }
`
              );
              writeFile(dir, "src/tick.ts", codeSrc);
              writeFile(
                dir,
                "src/tick.mbt.test.ts",
                'import { it } from "@effect/vitest";\nit.effect("tick refines Spock", () => {});\n'
              );
              writeFile(
                dir,
                "formal/tick.jsonl",
                [
                  JSON.stringify({ action: "State::init", state: { tick: 0 } }),
                  JSON.stringify({ action: "State::step", state: { tick: 1 } }),
                ].join("\n")
              );
              writeFile(dir, "rust/const.rs", "pub const LIMIT: u32 = 16;\n");
              writeFile(dir, "src/const.ts", "export const LIMIT = 16;\n");
              writeFile(dir, "config/const.yaml", "limit: 16\n");

              let pureModule =
                "export const compute = (n: number): number => n * 2;\n";
              if (mode === "runtime-fetch-blocked") {
                pureModule =
                  'const g = globalThis as Record<string, unknown>;\nexport const leaked = g["fetch"];\n';
              } else if (mode === "runtime-fs-blocked") {
                pureModule =
                  'const name = "node:" + "fs";\nexport const mod = await import(name);\n';
              }
              writeFile(dir, "src/pure-kernel.ts", pureModule);

              writeFile(
                dir,
                "src/store.ts",
                `export function readItems(tenantId: string, db: { get: (t: string, id: string) => unknown }) { return db.get("items", tenantId); }
export function writeItems(tenantId: string, db: { put: (t: string, id: string) => unknown }) { return db.put("items", tenantId); }
export function eraseItems(tenantId: string, db: { deleteByTenant: (t: string, id: string) => unknown }) { return db.deleteByTenant("items", tenantId); }
`
              );
              writeFile(
                dir,
                "src/outcome.ts",
                'export type ActionResult = { readonly kind: "Ok" } | { readonly kind: "Denied" };\n'
              );
              writeFile(
                dir,
                "src/adapter.ts",
                'export const status = (r: { readonly kind: string }) => { switch (r.kind) { case "Ok": return 200; case "Denied": return 403; } return 500; };\n'
              );
              writeFile(
                dir,
                ".github/workflows/ci.yml",
                `name: ci
on:
  pull_request:
    paths:
      - "patches/**"
      - "proofseam.toml"
  push:
    paths:
      - "patches/**"
      - "proofseam.toml"
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
`
              );
              writeFile(
                dir,
                "assets/manifest.json",
                JSON.stringify({
                  schemaVersion: C.ASSET_MANIFEST_SCHEMA_VERSION,
                  assets: [
                    {
                      id: "lut",
                      path: "assets/lut.bin",
                      mediaType: "application/octet-stream",
                      sha256: binSha,
                      byteLength: bin.byteLength,
                    },
                  ],
                })
              );
              writeFile(
                dir,
                "assets/lut.bin",
                mode === "binary-asset-tampered"
                  ? Uint8Array.from([0x01, 0x02, 0x03, 0x04, 0x05, 0x06])
                  : bin
              );

              if (mode === "symlink-escape") {
                const outside = fs.mkdtempSync(
                  path.join(os.tmpdir(), "proofseam-outside-")
                );
                const ext = path.join(outside, "ext.ts");
                fs.writeFileSync(ext, "export const LIMIT = 16;\n");
                fs.unlinkSync(path.join(dir, "src/const.ts"));
                fs.symlinkSync(ext, path.join(dir, "src/const.ts"));
              }

              const toml = `[[spec-code-twin]]
name = "tick_twin"
spec = "formal/tick.spock"
model = "tick_model"
code = "src/tick.ts"
symbols = ["applyTick"]
synced_sha256 = "${codeSha}"
twin_test_path = "src/tick.mbt.test.ts"
twin_test_name = "tick refines Spock"
trace = "formal/tick.jsonl"

[[cross-lang-schema]]
name = "limit_const"
kind = "constant"
bindings = [
  { lang = "rust", path = "rust/const.rs", symbol = "LIMIT" },
  { lang = "ts", path = "src/const.ts", symbol = "LIMIT" },
  { lang = "yaml", path = "config/const.yaml", selector = "$.limit" },
]

[[capability-isolation]]
name = "kernel_isolation"
entry = "src/pure-kernel.ts"
forbid = ["dom", "webgl", "network", "filesystem"]
require_runtime_probe = true

[[resource-registry]]
name = "tenant_registry"
scope_key = "tenantId"

[[resource-registry.resources]]
id = "items_store"
kind = "store"
resource_name = "items"
read_files = ["src/store.ts"]
write_files = ["src/store.ts"]
erasure_files = ["src/store.ts"]

[[resource-registry.outcome_unions]]
name = "ActionResult"
definition_file = "src/outcome.ts"
discriminant = "kind"
adapter_files = ["src/adapter.ts"]

[[workflow-ffi]]
name = "ci_assets"

[workflow-ffi.workflow_filters]
workflows = [".github/workflows/ci.yml"]
seam_mutating_paths = ["patches/*", "proofseam.toml"]

[workflow-ffi.assets]
manifest = "assets/manifest.json"
`;
              const tomlPath = path.join(dir, "proofseam.toml");
              fs.writeFileSync(tomlPath, toml);
              let inputPath = tomlPath;
              if (mode === "inline-plus-cwd") {
                inputPath = path.join(dir, "envelope.json");
                fs.writeFileSync(
                  inputPath,
                  JSON.stringify({
                    schemaVersion: C.ARCH_SEAMS_SCHEMA_VERSION,
                    toml,
                    sources: [
                      {
                        path: "src/const.ts",
                        content: "export const LIMIT = 16;\n",
                      },
                    ],
                  })
                );
              } else if (mode === "observed-assets-plus-cwd") {
                fs.writeFileSync(
                  path.join(dir, "assets/lut.bin"),
                  Uint8Array.from([0x09, 0x08, 0x07, 0x06, 0x05, 0x04])
                );
                inputPath = path.join(dir, "envelope.json");
                fs.writeFileSync(
                  inputPath,
                  JSON.stringify({
                    schemaVersion: C.ARCH_SEAMS_SCHEMA_VERSION,
                    toml,
                    observedAssets: [
                      {
                        path: "assets/lut.bin",
                        sha256: binSha,
                        byteLength: bin.byteLength,
                      },
                    ],
                  })
                );
              } else if (mode === "observed-commits-plus-cwd") {
                inputPath = path.join(dir, "envelope.json");
                fs.writeFileSync(
                  inputPath,
                  JSON.stringify({
                    schemaVersion: C.ARCH_SEAMS_SCHEMA_VERSION,
                    toml,
                    observedCommits: {
                      "src/tick.ts": "0123456789abcdef0123456789abcdef01234567",
                    },
                  })
                );
              } else if (mode === "runtime-probes-plus-cwd") {
                writeFile(
                  dir,
                  "src/pure-kernel.ts",
                  'const g = globalThis as Record<string, unknown>;\nexport const leaked = g["fetch"];\n'
                );
                inputPath = path.join(dir, "envelope.json");
                fs.writeFileSync(
                  inputPath,
                  JSON.stringify({
                    schemaVersion: C.ARCH_SEAMS_SCHEMA_VERSION,
                    toml,
                    runtimeProbes: [
                      {
                        seamName: "kernel_isolation",
                        entry: "src/pure-kernel.ts",
                        ok: true,
                        blockedCapabilities: [],
                      },
                    ],
                  })
                );
              }

              const res = yield* runGate([
                "--input",
                inputPath,
                "--cwd",
                dir,
                "--json",
              ]);
              const rep = decGate(res.output);
              if (mode === "clean-all-five") {
                assert.isTrue(rep.ok, res.output);
                assert.strictEqual(res.exitCode, 0);
                assert.strictEqual(rep.verdict.totals.passedSeams, 5);
              } else if (mode === "inline-plus-cwd") {
                assert.isFalse(rep.ok, mode);
                assert.strictEqual(res.exitCode, 2);
                assert.include(
                  rep.verdict.violations[0]?.message ?? "",
                  "Cannot supply inline sources together with --cwd"
                );
              } else if (mode === "observed-assets-plus-cwd") {
                assert.isFalse(rep.ok, mode);
                assert.strictEqual(res.exitCode, 2);
                assert.include(
                  rep.verdict.violations[0]?.message ?? "",
                  "Cannot supply observedAssets together with --cwd"
                );
              } else if (mode === "observed-commits-plus-cwd") {
                assert.isFalse(rep.ok, mode);
                assert.strictEqual(res.exitCode, 2);
                assert.include(
                  rep.verdict.violations[0]?.message ?? "",
                  "Cannot supply observedCommits together with --cwd"
                );
              } else if (mode === "runtime-probes-plus-cwd") {
                assert.isFalse(rep.ok, mode);
                assert.strictEqual(res.exitCode, 2);
                assert.include(
                  rep.verdict.violations[0]?.message ?? "",
                  "Cannot supply runtimeProbes together with --cwd"
                );
              } else if (
                mode === "runtime-fetch-blocked" ||
                mode === "runtime-fs-blocked"
              ) {
                assert.isFalse(rep.ok, mode);
                assert.strictEqual(res.exitCode, 2);
                assert.isTrue(
                  Arr.some(
                    rep.verdict.violations,
                    (v) => v.code === "runtime-probe-failed"
                  ),
                  res.output
                );
              } else if (mode === "binary-asset-tampered") {
                assert.isFalse(rep.ok, mode);
                assert.isTrue(
                  Arr.some(
                    rep.verdict.violations,
                    (v) => v.code === "asset-digest-mismatch"
                  ),
                  res.output
                );
              } else {
                assert.isFalse(rep.ok, mode);
                assert.isTrue(
                  Arr.some(
                    rep.verdict.violations,
                    (v) => v.code === "missing-source"
                  ),
                  res.output
                );
              }
            })
          ),
      });
      assert.strictEqual(result._tag, "Passed", C.encodeTraceJson(result));
    })
);

it.live(
  "two-file config separation, check notRun, strict-zero refusal, and cli/contract exports cover all 5 architectural seam sections",
  () =>
    E.gen(function* () {
      const archToml = `[[capability-isolation]]
name = "pure_only"
entry = "src/pure.ts"
forbid = ["dom"]
`;
      for (const section of C.ARCH_SEAM_TOML_SECTIONS) {
        const pairRes = inspectConfigPairTexts({
          tomlText: archToml,
          jsonText: JSON.stringify({ version: 1, [section]: [] }),
        });
        assert.isTrue(R.isFailure(pairRes), section);
        if (R.isFailure(pairRes)) {
          assert.include(
            pairRes.failure.message,
            `${section} belongs in proofseam.toml`
          );
        }
      }

      yield* withTempDir((dir) =>
        E.gen(function* () {
          writeFile(
            dir,
            "proofseam.json",
            JSON.stringify({ version: 1, mode: "gate", witness: {} })
          );
          writeFile(dir, "src/pure.ts", "export const x = 1;\n");
          writeFile(dir, "proofseam.toml", archToml);

          const checkReport = yield* runCheck({ cwd: dir }).pipe(
            E.provide(NodeServices.layer)
          );
          assert.isTrue(checkReport.ok);
          assert.deepEqual(checkReport.notRun, [
            {
              source: "proofseam.toml",
              names: ["pure_only"],
              command:
                "proofseam gate arch-seams --input proofseam.toml --cwd . --json",
            },
          ]);
          const text = renderCheck(checkReport);
          assert.include(text, "proofseam gate arch-seams");
          const json = yield* encCheck(checkReport);
          assert.include(json, "proofseam gate arch-seams");

          let stdout = "";
          const origWrite = process.stdout.write.bind(process.stdout);
          process.stdout.write = (chunk: string | Uint8Array) => {
            stdout +=
              typeof chunk === "string"
                ? chunk
                : new TextDecoder().decode(chunk);
            return true;
          };
          const code = yield* E.promise(() =>
            main(["check", "--cwd", dir, "--strict-zero", "--json"])
          ).pipe(
            E.ensuring(
              E.sync(() => {
                process.stdout.write = origWrite;
              })
            )
          );
          assert.strictEqual(code, 2);
          assert.include(stdout, "architectural seam(s)");
          assert.include(stdout, "proofseam gate arch-seams");
        })
      );

      assert.strictEqual(
        CliContract.ARCH_SEAMS_SCHEMA_VERSION,
        C.ARCH_SEAMS_SCHEMA_VERSION
      );
      assert.strictEqual(
        typeof CliContract.evaluateArchSeamsWithSources,
        "function"
      );
    })
);
