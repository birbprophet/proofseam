import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { renderCheck, runCli } from "./index.ts";

const TIMEOUT = 60_000;
const SHA = "11d5960a326750d5838078e36cf38b85af677262";

const TRACE_REF =
  '{"tick":0,"state":{"n":0},"actions":[],"events":[]}\n{"tick":1,"state":{"n":1},"actions":[],"events":[]}\n';
const TRACE_DIVERGED =
  '{"tick":0,"state":{"n":0},"actions":[],"events":[]}\n{"tick":1,"state":{"n":2},"actions":[],"events":[]}\n';

const WF_YAML = `name: ci
on:
  pull_request: {}
permissions:
  contents: read
concurrency:
  group: \${{ github.workflow }}-\${{ github.ref }}
  cancel-in-progress: true
jobs:
  check:
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${SHA}
`;

const makeSeamFixture = (files: Readonly<Record<string, string>>) => {
  const manifest: C.SeamManifest = {
    schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
    seams: [
      {
        id: "pool",
        guarantees: [{ kind: "invariant", name: "Solvent" }],
        entrypoints: [
          {
            file: "src/pool.ts",
            symbol: "reserve",
            exercisedBy: ["src/app.ts"],
          },
        ],
        controls: [
          {
            _tag: "mutation",
            id: "uncapped",
            targetFile: "src/pool.ts",
            find: "Math.min(n, 10)",
            replace: "n",
            testFile: "test/pool.test.ts",
            expectedFailure: "caps every reservation",
          },
        ],
        parity: [],
        openObligations: [],
      },
    ],
  };
  const request: C.SeamRatchetRequest = {
    schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
    manifest,
    anchor: { _tag: "baseManifest", manifest },
    evidence: {
      manifestDigest: C.computeSeamManifestDigest(manifest),
      sourcesDigest: C.computeSeamSourcesDigest(
        Arr.map(Rec.toEntries(files), ([file, content]) => ({
          path: file,
          content,
        }))
      ),
      guarantees: [
        { seam: "pool", kind: "invariant", name: "Solvent", outcome: "proved" },
      ],
      mutations: [{ seam: "pool", id: "uncapped", outcome: "killed" }],
      runs: [],
      paired: [],
    },
  };
  return { manifest, request };
};

const setupValidRepo = (dir: string) => {
  const files = {
    "src/pool.ts": "export const reserve = (n: number) => Math.min(n, 10);\n",
    "src/app.ts":
      'import { reserve } from "./pool.ts";\nexport const run = () => reserve(3);\n',
    "test/pool.test.ts": 'it("caps every reservation", () => undefined);\n',
  };
  for (const [file, content] of Rec.toEntries(files))
    putFile(dir)(file, content);
  putFile(dir)(
    "src/pure.ts",
    "export const add = (a: number, b: number) => a + b;\n"
  );
  putFile(dir)(
    ".proofseam/boundary.json",
    JSON.stringify({
      cwd: ".",
      roots: ["src/pure.ts"],
      seamDependencies: Rec.fromEntries([["require", true]]),
    })
  );
  const { manifest, request } = makeSeamFixture(files);
  putFile(dir)(".proofseam/seams.json", JSON.stringify(request));
  putFile(dir)(".proofseam/base-seams.json", JSON.stringify(manifest));
  putFile(dir)(".github/workflows/ci.yml", WF_YAML);
  const lockManifest = C.makeContractLockManifest({
    workflows: [
      {
        id: "ci",
        path: ".github/workflows/ci.yml",
        maxPermissions: { contents: "read" },
        requireExplicitWorkflowPermissions: true,
        requireExplicitJobPermissions: true,
        requiredConcurrencyGroupPatterns: ["github.workflow"],
        requireCancelInProgress: true,
        requirePinnedActionShas: true,
        requiredJobs: ["check"],
      },
    ],
    invariants: [],
  });
  assert.isTrue(Result.isSuccess(lockManifest));
  if (Result.isFailure(lockManifest)) return;
  const lockJson = C.canonicalJson(lockManifest.success);
  putFile(dir)(".github/contract-lock.json", lockJson);
  putFile(dir)(".proofseam/base-lock.json", lockJson);
  putFile(dir)("traces/ref.jsonl", TRACE_REF);
  putFile(dir)("traces/port.jsonl", TRACE_REF);
  putFile(dir)(
    "formal/trace-seams.json",
    JSON.stringify({
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "pool",
          referenceEntrypoint: "src/pool.ts",
          portEntrypoint: "src/app.ts",
          minTicks: 2,
          tolerance: { mode: "exact" },
        },
      ],
    })
  );
  return { manifest, request, lockManifest: lockManifest.success };
};

it.live(
  "realize accepts proofseam.json declaring gates, contractLocks, and traceChecks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        putFile(dir)(
          "rust/seam/Cargo.toml",
          '[package]\nname = "seam"\nversion = "0.1.0"\nedition = "2021"\n'
        );
        putFile(dir)(
          "rust/seam/src/lib.rs",
          "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn step(x: u32) -> u32 {\n    x\n}\n"
        );
        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            realize: { crates: [{ path: "rust/seam" }] },
            gates: [
              { kind: "boundary", input: ".proofseam/boundary.json" },
              {
                kind: "seam-manifest",
                manifest: ".proofseam/seams.json",
                baseManifest: ".proofseam/base-seams.json",
              },
            ],
            contractLocks: [
              {
                manifest: ".github/contract-lock.json",
                baseManifest: ".proofseam/base-lock.json",
              },
            ],
            traceChecks: {
              diffs: [
                {
                  seam: "pool",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/pool.json",
                },
              ],
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: [".proofseam/pool.json"],
                },
              ],
            },
          })
        );
        const res = yield* runRealizeCli(["audit", "--cwd", dir]);
        assert.strictEqual(res.exitCode, 0, res.output);
        assert.isTrue(res.audit?.ok);
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check executes gates, contractLocks, and traceChecks end-to-end and omits checks when absent",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        putFile(dir)(
          "proofseam.json",
          JSON.stringify({ version: 1, mode: "gate" })
        );
        const emptyRes = yield* runCli(["check", "--cwd", dir, "--json"]);
        assert.strictEqual(emptyRes.exitCode, 2);
        assert.isUndefined(emptyRes.check?.checks);

        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            gates: [
              { kind: "boundary", input: ".proofseam/boundary.json" },
              {
                kind: "seam-manifest",
                manifest: ".proofseam/seams.json",
                baseManifest: ".proofseam/base-seams.json",
              },
            ],
            contractLocks: [
              {
                manifest: ".github/contract-lock.json",
                baseManifest: ".proofseam/base-lock.json",
              },
            ],
            traceChecks: {
              diffs: [
                {
                  seam: "pool",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/pool.json",
                },
              ],
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: [".proofseam/pool.json"],
                },
              ],
            },
          })
        );
        const res = yield* runCli([
          "check",
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "5000",
          "--json",
        ]);
        assert.strictEqual(res.exitCode, 0, res.output);
        const checkReport = res.check;
        assert.isDefined(checkReport);
        assert.isTrue(checkReport.ok);
        const checks = checkReport.checks ?? [];
        assert.strictEqual(checks.length, 5);
        assert.deepStrictEqual(
          Arr.map(checks, (c) => c.kind),
          [
            "gate:boundary",
            "gate:seam-manifest",
            "contract-lock",
            "trace-diff",
            "trace-audit",
          ]
        );
        assert.isTrue(Arr.every(checks, (c) => c.ok));
        const rendered = renderCheck(checkReport);
        assert.include(
          rendered,
          "gate:boundary (.proofseam/boundary.json): PASS"
        );
        assert.include(rendered, "trace-audit (formal/trace-seams.json): PASS");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const FAIL_MODES = [
  "missing-boundary",
  "refused-boundary",
  "escape-boundary-cwd",
  "symlink-boundary",
  "missing-seam",
  "symlink-seam",
  "missing-seam-base",
  "wrong-seam-base",
  "missing-lock",
  "refused-lock",
  "missing-trace-ref",
  "symlink-trace-ref",
  "symlink-trace-out",
  "diverged-trace",
  "missing-audit-manifest",
  "symlink-audit-receipt",
  "escape-audit-entry",
  "refused-audit",
] as const;

it.live(
  "check isolates failing declared checks and fails closed on missing inputs, symlinks, and refusals",
  () =>
    withConsumer((root) =>
      Effect.gen(function* () {
        const outside = fs.mkdtempSync(path.join(root, "outside-"));
        putFile(outside)("secret.json", "{}");
        putFile(outside)("secret.jsonl", TRACE_REF);
        const verdict = yield* exhaustive({
          axes: { mode: FAIL_MODES },
          prop: ({ mode }) =>
            Effect.gen(function* () {
              const dir = fs.mkdtempSync(path.join(root, `case-${mode}-`));
              const fx = setupValidRepo(dir);
              assert.isDefined(fx);
              const traceDiffs = [
                {
                  seam: "pool",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/pool.json",
                },
              ];
              const config = {
                version: 1,
                mode: "gate",
                gates: [
                  { kind: "boundary", input: ".proofseam/boundary.json" },
                  {
                    kind: "seam-manifest",
                    manifest: ".proofseam/seams.json",
                    baseManifest: ".proofseam/base-seams.json",
                  },
                ],
                contractLocks: [
                  {
                    manifest: ".github/contract-lock.json",
                    baseManifest: ".proofseam/base-lock.json",
                  },
                ],
                traceChecks: {
                  diffs: traceDiffs,
                  audits: [
                    {
                      manifest: "formal/trace-seams.json",
                      receipts: [".proofseam/pool.json"],
                    },
                  ],
                },
              };
              putFile(dir)("proofseam.json", JSON.stringify(config));
              let expectedKind: string = "gate:boundary";
              let otherMustPass: ReadonlyArray<string> = [
                "gate:seam-manifest",
                "contract-lock",
                "trace-diff",
                "trace-audit",
              ];
              switch (mode) {
                case "missing-boundary":
                  fs.rmSync(path.join(dir, ".proofseam/boundary.json"));
                  break;
                case "refused-boundary":
                  putFile(dir)(
                    "src/pure.ts",
                    "export const now = () => Date.now();\n"
                  );
                  break;
                case "escape-boundary-cwd": {
                  putFile(root)(
                    "src/pure.ts",
                    "export const add = (a: number, b: number) => a + b;\n"
                  );
                  putFile(dir)(
                    ".proofseam/boundary.json",
                    JSON.stringify({
                      cwd: "..",
                      roots: ["src/pure.ts"],
                      seamDependencies: Rec.fromEntries([["require", true]]),
                    })
                  );
                  break;
                }
                case "symlink-boundary":
                  fs.rmSync(path.join(dir, ".proofseam/boundary.json"));
                  fs.symlinkSync(
                    path.join(outside, "secret.json"),
                    path.join(dir, ".proofseam/boundary.json")
                  );
                  break;
                case "missing-seam":
                  expectedKind = "gate:seam-manifest";
                  otherMustPass = [
                    "gate:boundary",
                    "contract-lock",
                    "trace-diff",
                    "trace-audit",
                  ];
                  fs.rmSync(path.join(dir, ".proofseam/seams.json"));
                  break;
                case "symlink-seam":
                  expectedKind = "gate:seam-manifest";
                  otherMustPass = [
                    "gate:boundary",
                    "contract-lock",
                    "trace-diff",
                    "trace-audit",
                  ];
                  fs.rmSync(path.join(dir, ".proofseam/seams.json"));
                  fs.symlinkSync(
                    path.join(outside, "secret.json"),
                    path.join(dir, ".proofseam/seams.json")
                  );
                  break;
                case "missing-seam-base":
                  expectedKind = "gate:seam-manifest";
                  otherMustPass = [
                    "gate:boundary",
                    "contract-lock",
                    "trace-diff",
                    "trace-audit",
                  ];
                  fs.rmSync(path.join(dir, ".proofseam/base-seams.json"));
                  break;
                case "wrong-seam-base": {
                  expectedKind = "gate:seam-manifest";
                  otherMustPass = [
                    "gate:boundary",
                    "contract-lock",
                    "trace-diff",
                    "trace-audit",
                  ];
                  const [seam] = fx.manifest.seams;
                  assert.isDefined(seam);
                  putFile(dir)(
                    ".proofseam/base-seams.json",
                    JSON.stringify({
                      ...fx.manifest,
                      seams: [
                        {
                          ...seam,
                          openObligations: [{ id: "o", reason: "r" }],
                        },
                      ],
                    })
                  );
                  break;
                }
                case "missing-lock":
                  expectedKind = "contract-lock";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "trace-diff",
                    "trace-audit",
                  ];
                  fs.rmSync(path.join(dir, ".github/contract-lock.json"));
                  break;
                case "refused-lock":
                  expectedKind = "contract-lock";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "trace-diff",
                    "trace-audit",
                  ];
                  putFile(dir)(
                    ".github/workflows/ci.yml",
                    Str.replace("contents: read", "contents: write")(WF_YAML)
                  );
                  break;
                case "missing-trace-ref":
                  expectedKind = "trace-diff";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                  ];
                  fs.rmSync(path.join(dir, "traces/ref.jsonl"));
                  break;
                case "symlink-trace-ref":
                  expectedKind = "trace-diff";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                  ];
                  fs.rmSync(path.join(dir, "traces/ref.jsonl"));
                  fs.symlinkSync(
                    path.join(outside, "secret.jsonl"),
                    path.join(dir, "traces/ref.jsonl")
                  );
                  break;
                case "symlink-trace-out":
                  expectedKind = "trace-diff";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                  ];
                  fs.mkdirSync(path.join(dir, "out"));
                  fs.rmSync(path.join(dir, "out"), {
                    recursive: true,
                    force: true,
                  });
                  fs.symlinkSync(outside, path.join(dir, "out"));
                  putFile(dir)(
                    "proofseam.json",
                    JSON.stringify({
                      ...config,
                      traceChecks: {
                        diffs: [
                          {
                            seam: "pool",
                            refTrace: "traces/ref.jsonl",
                            portTrace: "traces/port.jsonl",
                            outReceipt: "out/pool.json",
                          },
                        ],
                        audits: [
                          {
                            manifest: "formal/trace-seams.json",
                            receipts: [".proofseam/pool.json"],
                          },
                        ],
                      },
                    })
                  );
                  break;
                case "diverged-trace":
                  expectedKind = "trace-diff";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                  ];
                  putFile(dir)("traces/port.jsonl", TRACE_DIVERGED);
                  break;
                case "missing-audit-manifest":
                  expectedKind = "trace-audit";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                    "trace-diff",
                  ];
                  fs.rmSync(path.join(dir, "formal/trace-seams.json"));
                  break;
                case "symlink-audit-receipt":
                  expectedKind = "trace-audit";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                    "trace-diff",
                  ];
                  fs.symlinkSync(
                    path.join(outside, "secret.json"),
                    path.join(dir, ".proofseam/linked-receipt.json")
                  );
                  putFile(dir)(
                    "proofseam.json",
                    JSON.stringify({
                      ...config,
                      traceChecks: {
                        diffs: traceDiffs,
                        audits: [
                          {
                            manifest: "formal/trace-seams.json",
                            receipts: [".proofseam/linked-receipt.json"],
                          },
                        ],
                      },
                    })
                  );
                  break;
                case "escape-audit-entry":
                  expectedKind = "trace-audit";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                    "trace-diff",
                  ];
                  putFile(dir)(
                    "formal/trace-seams.json",
                    JSON.stringify({
                      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
                      seams: [
                        {
                          seamId: "pool",
                          referenceEntrypoint: "../outside.ts",
                          portEntrypoint: "src/app.ts",
                          minTicks: 1,
                          tolerance: { mode: "exact" },
                        },
                      ],
                    })
                  );
                  break;
                case "refused-audit":
                  expectedKind = "trace-audit";
                  otherMustPass = [
                    "gate:boundary",
                    "gate:seam-manifest",
                    "contract-lock",
                    "trace-diff",
                  ];
                  putFile(dir)(
                    "proofseam.json",
                    JSON.stringify({
                      ...config,
                      traceChecks: {
                        diffs: traceDiffs,
                        audits: [
                          {
                            manifest: "formal/trace-seams.json",
                          },
                        ],
                      },
                    })
                  );
                  break;
              }
              const res = yield* runCli(["check", "--cwd", dir, "--json"]);
              assert.strictEqual(res.exitCode, 2, `${mode}: ${res.output}`);
              assert.isDefined(res.check);
              assert.isFalse(res.check.ok, mode);
              const checks = res.check.checks ?? [];
              const hit = Arr.findFirst(checks, (c) => c.kind === expectedKind);
              assert.isTrue(
                hit._tag === "Some",
                `${mode}: missing ${expectedKind}`
              );
              if (hit._tag === "Some") {
                assert.isFalse(hit.value.ok, `${mode}: ${expectedKind} passed`);
                if (mode === "escape-boundary-cwd")
                  assert.include(hit.value.summary, "escapes repo root");
                if (mode === "symlink-trace-out") {
                  assert.include(hit.value.summary, "symlink");
                  assert.isFalse(
                    fs.existsSync(path.join(outside, "pool.json"))
                  );
                }
                if (mode === "escape-audit-entry")
                  assert.include(hit.value.summary, "escapes repo root");
              }
              for (const k of otherMustPass) {
                const other = Arr.findFirst(checks, (c) => c.kind === k);
                assert.isTrue(other._tag === "Some", `${mode}: skipped ${k}`);
                if (other._tag === "Some")
                  assert.isTrue(
                    other.value.ok,
                    `${mode}: ${k} failed: ${other.value.summary}`
                  );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check propagates --audit-timeout-ms to traceChecks and reports timeout without skipping other checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
            traceChecks: {
              diffs: [
                {
                  seam: "slow",
                  refCmd: `${JSON.stringify(process.execPath)} -e "setTimeout(()=>{},5000)"`,
                  portTrace: "traces/port.jsonl",
                },
              ],
            },
          })
        );
        const res = yield* runCli([
          "check",
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "50",
          "--json",
        ]);
        assert.strictEqual(res.exitCode, 2, res.output);
        const checks = res.check?.checks ?? [];
        assert.strictEqual(checks.length, 2);
        const [firstCheck, secondCheck] = checks;
        assert.isDefined(firstCheck);
        assert.isDefined(secondCheck);
        assert.isTrue(firstCheck.ok);
        assert.isFalse(secondCheck.ok);
        assert.isTrue(
          Str.includes("timed out")(secondCheck.summary) ||
            Str.includes("TIMEOUT")(secondCheck.summary),
          secondCheck.summary
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check rejects flag-like trace check args and empty receipts at config load",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        const badConfigs: ReadonlyArray<readonly [string, unknown]> = [
          [
            "seam-help",
            {
              version: 1,
              traceChecks: {
                diffs: [
                  {
                    seam: "--help",
                    refTrace: "traces/ref.jsonl",
                    portTrace: "traces/port.jsonl",
                  },
                ],
              },
            },
          ],
          [
            "receipt-help",
            {
              version: 1,
              traceChecks: {
                audits: [
                  {
                    manifest: "formal/trace-seams.json",
                    receipts: ["--help"],
                  },
                ],
              },
            },
          ],
          [
            "receipt-empty",
            {
              version: 1,
              traceChecks: {
                audits: [
                  {
                    manifest: "formal/trace-seams.json",
                    receipts: [],
                  },
                ],
              },
            },
          ],
        ];
        for (const [label, cfg] of badConfigs) {
          putFile(dir)("proofseam.json", JSON.stringify(cfg));
          const res = yield* Effect.result(
            runCli(["check", "--cwd", dir, "--json"])
          );
          if (Result.isFailure(res)) {
            assert.strictEqual(
              res.failure.code,
              "config",
              `${label}: ${res.failure.message}`
            );
          } else {
            assert.notStrictEqual(
              res.success.exitCode,
              0,
              `${label}: ${res.success.output}`
            );
            assert.isTrue(
              res.success.check === undefined || !res.success.check.ok,
              `${label}: check unexpectedly passed`
            );
          }
        }
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check refuses stale receipts when producer trace-diff fails while running unrelated checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        putFile(dir)(
          "formal/trace-seams-indep.json",
          JSON.stringify({
            schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
            seams: [
              {
                seamId: "indep",
                referenceEntrypoint: "src/pool.ts",
                portEntrypoint: "src/app.ts",
                minTicks: 2,
                tolerance: { mode: "exact" },
              },
            ],
          })
        );
        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
            traceChecks: {
              diffs: [
                {
                  seam: "pool",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/pool.json",
                },
                {
                  seam: "indep",
                  refTrace: "traces/port.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/indep.json",
                },
              ],
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: [".proofseam/pool.json"],
                },
                {
                  manifest: "formal/trace-seams-indep.json",
                  receipts: [".proofseam/indep.json"],
                },
              ],
            },
          })
        );
        const first = yield* runCli(["check", "--cwd", dir, "--json"]);
        assert.strictEqual(first.exitCode, 0, first.output);
        assert.isTrue(first.check?.ok);
        const receiptPath = path.join(dir, ".proofseam/pool.json");
        assert.isTrue(fs.existsSync(receiptPath));
        const priorReceipt = fs.readFileSync(receiptPath, "utf8");

        putFile(dir)("traces/ref.jsonl", "not-valid-jsonl\n");
        const second = yield* runCli(["check", "--cwd", dir, "--json"]);
        assert.strictEqual(second.exitCode, 2, second.output);
        assert.strictEqual(fs.readFileSync(receiptPath, "utf8"), priorReceipt);
        assert.isDefined(second.check);
        assert.isFalse(second.check.ok);
        const checks = second.check.checks ?? [];
        const byKey = (kind: string, id: string) =>
          Arr.findFirst(checks, (c) => c.kind === kind && c.id === id);

        const boundary = byKey("gate:boundary", ".proofseam/boundary.json");
        assert.isTrue(boundary._tag === "Some" && boundary.value.ok);

        const poolDiff = byKey("trace-diff", "pool");
        assert.isTrue(poolDiff._tag === "Some" && !poolDiff.value.ok);

        const poolAudit = byKey("trace-audit", "formal/trace-seams.json");
        assert.isTrue(poolAudit._tag === "Some" && !poolAudit.value.ok);
        if (poolAudit._tag === "Some") {
          assert.include(
            poolAudit.value.summary,
            "stale receipt: producer trace-diff failed for .proofseam/pool.json"
          );
        }

        const indepDiff = byKey("trace-diff", "indep");
        assert.isTrue(indepDiff._tag === "Some" && indepDiff.value.ok);

        const indepAudit = byKey(
          "trace-audit",
          "formal/trace-seams-indep.json"
        );
        assert.isTrue(indepAudit._tag === "Some" && indepAudit.value.ok);
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check refuses hard-linked stale receipt aliases when producer trace-diff fails",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        setupValidRepo(dir);
        const makeConfig = (auditReceipt: string) =>
          JSON.stringify({
            version: 1,
            mode: "gate",
            gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
            traceChecks: {
              diffs: [
                {
                  seam: "pool",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                  refEntry: "src/pool.ts",
                  portEntry: "src/app.ts",
                  outReceipt: ".proofseam/pool.json",
                },
              ],
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: [auditReceipt],
                },
              ],
            },
          });
        putFile(dir)("proofseam.json", makeConfig(".proofseam/pool.json"));
        const first = yield* runCli(["check", "--cwd", dir, "--json"]);
        assert.strictEqual(first.exitCode, 0, first.output);
        assert.isTrue(first.check?.ok);

        const receiptPath = path.join(dir, ".proofseam/pool.json");
        const aliasPath = path.join(dir, ".proofseam/pool-alias.json");
        assert.isTrue(fs.existsSync(receiptPath));
        const priorReceipt = fs.readFileSync(receiptPath, "utf8");
        fs.linkSync(receiptPath, aliasPath);

        putFile(dir)(
          "proofseam.json",
          makeConfig(".proofseam/pool-alias.json")
        );
        putFile(dir)("traces/ref.jsonl", "not-valid-jsonl\n");

        const second = yield* runCli(["check", "--cwd", dir, "--json"]);
        assert.strictEqual(second.exitCode, 2, second.output);
        assert.strictEqual(fs.readFileSync(aliasPath, "utf8"), priorReceipt);
        assert.isDefined(second.check);
        assert.isFalse(second.check.ok);
        const checks = second.check.checks ?? [];
        const byKey = (kind: string, id: string) =>
          Arr.findFirst(checks, (c) => c.kind === kind && c.id === id);

        const boundary = byKey("gate:boundary", ".proofseam/boundary.json");
        assert.isTrue(boundary._tag === "Some" && boundary.value.ok);

        const poolDiff = byKey("trace-diff", "pool");
        assert.isTrue(poolDiff._tag === "Some" && !poolDiff.value.ok);

        const poolAudit = byKey("trace-audit", "formal/trace-seams.json");
        assert.isTrue(poolAudit._tag === "Some" && !poolAudit.value.ok);
        if (poolAudit._tag === "Some") {
          assert.include(
            poolAudit.value.summary,
            "stale receipt: producer trace-diff failed for .proofseam/pool-alias.json"
          );
        }
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
