import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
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

const BAD_PATHS = [
  "",
  ".",
  "./a.json",
  "../a.json",
  "a/../b.json",
  "/abs/a.json",
  "C:/abs/a.json",
  "a\\b.json",
  "a//b.json",
  "a/b/",
  "a\u0000b.json",
  "a\nb.json",
  "a\u001fb.json",
  "a\u007fb.json",
] as const;

const GOOD_PATHS = [
  "a.json",
  ".proofseam/boundary.json",
  ".github/contract-lock.json",
  "formal/trace-seams.json",
] as const;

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

it.effect(
  "decodes ProofseamConfig gates, contractLocks, and traceChecks strictly and fail-closed",
  () =>
    Effect.gen(function* () {
      assert.isTrue(Result.isSuccess(C.decodeProofseamConfig('{"version":1}')));
      const fullConfig = {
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
            observed: ".proofseam/observed.json",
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
              tolerance: "ulp:2:f64",
              fieldTolerance: { "state.n": "exact" },
              minTicks: 1,
              maxTicks: 10,
              seed: 42,
              timeoutMs: 5000,
              auditTimeoutMs: 5000,
              requireStateRevisit: false,
              outReceipt: ".proofseam/pool.json",
              outVector: ".proofseam/pool-vec.json",
            },
          ],
          audits: [
            {
              manifest: "formal/trace-seams.json",
              receipts: [".proofseam/pool.json"],
              auditTimeoutMs: 5000,
            },
          ],
        },
      };
      assert.isTrue(
        Result.isSuccess(C.decodeProofseamConfig(JSON.stringify(fullConfig)))
      );

      const pathVerdict = yield* exhaustive({
        axes: {
          target: [
            "boundary.input",
            "seam.manifest",
            "seam.baseManifest",
            "lock.manifest",
            "lock.baseManifest",
            "lock.observed",
            "diff.refTrace",
            "diff.portTrace",
            "diff.refEntry",
            "diff.portEntry",
            "diff.negativeControlTrace",
            "diff.negativeControlEntry",
            "diff.outReceipt",
            "diff.outVector",
            "audit.manifest",
            "audit.receipt",
          ] as const,
          candidate: [...BAD_PATHS, ...GOOD_PATHS],
        },
        prop: ({ target, candidate }) =>
          Effect.sync(() => {
            const good = Arr.contains(GOOD_PATHS, candidate);
            const configFor = () => {
              switch (target) {
                case "boundary.input":
                  return {
                    version: 1,
                    gates: [{ kind: "boundary", input: candidate }],
                  };
                case "seam.manifest":
                  return {
                    version: 1,
                    gates: [{ kind: "seam-manifest", manifest: candidate }],
                  };
                case "seam.baseManifest":
                  return {
                    version: 1,
                    gates: [
                      {
                        kind: "seam-manifest",
                        manifest: "s.json",
                        baseManifest: candidate,
                      },
                    ],
                  };
                case "lock.manifest":
                  return {
                    version: 1,
                    contractLocks: [{ manifest: candidate }],
                  };
                case "lock.baseManifest":
                  return {
                    version: 1,
                    contractLocks: [
                      { manifest: "l.json", baseManifest: candidate },
                    ],
                  };
                case "lock.observed":
                  return {
                    version: 1,
                    contractLocks: [
                      { manifest: "l.json", observed: candidate },
                    ],
                  };
                case "diff.refTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: candidate,
                          portTrace: "p.jsonl",
                        },
                      ],
                    },
                  };
                case "diff.portTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: candidate,
                        },
                      ],
                    },
                  };
                case "diff.refEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          refEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.portEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          portEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.negativeControlTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          negativeControlTrace: candidate,
                        },
                      ],
                    },
                  };
                case "diff.negativeControlEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          negativeControlCmd: "node neg.js",
                          negativeControlEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.outReceipt":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          outReceipt: candidate,
                        },
                      ],
                    },
                  };
                case "diff.outVector":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          outVector: candidate,
                        },
                      ],
                    },
                  };
                case "audit.manifest":
                  return {
                    version: 1,
                    traceChecks: { audits: [{ manifest: candidate }] },
                  };
                case "audit.receipt":
                  return {
                    version: 1,
                    traceChecks: {
                      audits: [{ manifest: "m.json", receipts: [candidate] }],
                    },
                  };
              }
            };
            const res = C.decodeProofseamConfig(JSON.stringify(configFor()));
            assert.strictEqual(
              Result.isSuccess(res),
              good,
              `${target}:${JSON.stringify(candidate)}`
            );
          }),
      });
      assert.strictEqual(
        pathVerdict._tag,
        "Passed",
        JSON.stringify(pathVerdict)
      );

      const invalidRaws: ReadonlyArray<readonly [string, string]> = [
        ["empty-gates", '{"version":1,"gates":[]}'],
        ["empty-locks", '{"version":1,"contractLocks":[]}'],
        ["empty-trace", '{"version":1,"traceChecks":{}}'],
        ["empty-diffs", '{"version":1,"traceChecks":{"diffs":[]}}'],
        ["empty-audits", '{"version":1,"traceChecks":{"audits":[]}}'],
        [
          "dup-boundary",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json"},{"kind":"boundary","input":"a.json"}]}',
        ],
        [
          "dup-seam",
          '{"version":1,"gates":[{"kind":"seam-manifest","manifest":"s.json"},{"kind":"seam-manifest","manifest":"s.json"}]}',
        ],
        [
          "dup-lock",
          '{"version":1,"contractLocks":[{"manifest":"l.json"},{"manifest":"l.json"}]}',
        ],
        [
          "dup-diff",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"x","refTrace":"r.jsonl","portTrace":"p.jsonl"},{"seam":"x","refTrace":"r2.jsonl","portTrace":"p2.jsonl"}]}}',
        ],
        [
          "dup-audit",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json"},{"manifest":"m.json"}]}}',
        ],
        [
          "dup-receipt",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","receipts":["r.json","r.json"]}]}}',
        ],
        [
          "excess-gate",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json","extra":true}]}',
        ],
        [
          "excess-lock",
          '{"version":1,"contractLocks":[{"manifest":"l.json","extra":1}]}',
        ],
        [
          "excess-trace",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json"}],"extra":1}}',
        ],
        [
          "excess-diff",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","extra":1}]}}',
        ],
        [
          "excess-audit",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","extra":1}]}}',
        ],
        ["proto-top", '{"version":1,"__proto__":{"polluted":true}}'],
        [
          "proto-nested",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json","__proto__":{"a":1}}]}',
        ],
        [
          "ctor-nested",
          '{"version":1,"contractLocks":[{"manifest":"l.json","constructor":{}}]}',
        ],
        [
          "prototype-nested",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","prototype":{}}]}}',
        ],
        [
          "diff-missing-ref",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","portTrace":"p.jsonl"}]}}',
        ],
        [
          "diff-both-ref",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","refCmd":"cmd","portTrace":"p.jsonl"}]}}',
        ],
        [
          "diff-both-port",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","portCmd":"cmd"}]}}',
        ],
        [
          "diff-both-neg",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","negativeControlTrace":"n.jsonl","negativeControlCmd":"cmd"}]}}',
        ],
        [
          "diff-neg-entry-alone",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","negativeControlEntry":"e.ts"}]}}',
        ],
        [
          "diff-float32-exact",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","float32":true,"tolerance":"exact"}]}}',
        ],
        [
          "diff-bad-tol",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","tolerance":"ulp:01"}]}}',
        ],
        [
          "diff-bad-tol-abs",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","tolerance":"abs:-1"}]}}',
        ],
        [
          "diff-empty-ftol",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","fieldTolerance":{}}]}}',
        ],
        [
          "diff-bad-ftol-key",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","fieldTolerance":{"a,b":"exact"}}]}}',
        ],
        [
          "diff-min-gt-max",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","minTicks":5,"maxTicks":2}]}}',
        ],
        [
          "diff-same-out",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","outReceipt":"o.json","outVector":"o.json"}]}}',
        ],
        [
          "diff-timeout-zero",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","auditTimeoutMs":0}]}}',
        ],
        [
          "diff-timeout-big",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","auditTimeoutMs":3600001}]}}',
        ],
        [
          "audit-timeout-zero",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","auditTimeoutMs":0}]}}',
        ],
        [
          "diff-blank-cmd",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refCmd":"   ","portTrace":"p.jsonl"}]}}',
        ],
        [
          "dup-json-key",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json"}],"gates":[{"kind":"boundary","input":"b.json"}]}',
        ],
      ];
      for (const [label, raw] of invalidRaws) {
        const res = C.decodeProofseamConfig(raw);
        assert.isTrue(Result.isFailure(res), `${label}: ${raw}`);
      }

      const validTols = [
        "exact",
        "abs:0.01",
        "abs:1e-6",
        "ulp:0",
        "ulp:4",
        "ulp:2:f32",
        "ulp:3:f64",
      ] as const;
      const tolVerdict = yield* checkTape({
        seed: 0x347_0001,
        runs: 30,
        gen: (t) => ({
          tol: t.pick(validTols) ?? "exact",
          float32: t.int(0, 1) === 1,
        }),
        prop: ({ tol, float32 }) =>
          Effect.sync(() => {
            const res = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                traceChecks: {
                  diffs: [
                    {
                      seam: "s",
                      refTrace: "r.jsonl",
                      portTrace: "p.jsonl",
                      tolerance: tol,
                      float32,
                    },
                  ],
                },
              })
            );
            const expected = !float32 || Str.startsWith("ulp:")(tol);
            assert.strictEqual(
              Result.isSuccess(res),
              expected,
              `${tol}/${String(float32)}`
            );
          }),
      });
      assert.strictEqual(tolVerdict._tag, "Passed", JSON.stringify(tolVerdict));
    }),
  TIMEOUT
);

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
                            receipts: [],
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
                  refCmd: "sleep 5",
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
