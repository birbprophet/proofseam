import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { runCli } from "../index.ts";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";

const CONTRACT_CASES = [
  "envelopePass",
  "envelopeDuplicateKey",
  "flagModePass",
  "flagModeEscalation",
  "flagModeSymlinkEscape",
  "flagModeNarrowedBase",
  "flagModeMissingObserved",
  "flagModeMissingManifestFlag",
  "contractLockForeignBaseReceipt",
  "contractLockForeignKnownViolations",
  "boundaryForeignManifestFlag",
  "statefulDriftForeignBaseReceipt",
] as const;

type ContractCase = (typeof CONTRACT_CASES)[number];

export const testContractLockGate = () =>
  Effect.gen(function* () {
    const seen = new Set<ContractCase>();
    const dir = fs.mkdtempSync(
      path.join(fs.realpathSync(os.tmpdir()), "ps-cl-cli-")
    );
    try {
      const verdict = yield* checkTape({
        seed: 0xc11_0002,
        runs: 180,
        gen: (t) => ({
          kind: t.pick(CONTRACT_CASES) ?? "envelopePass",
          id: t.int(1, 25),
        }),
        prop: ({ kind, id }) =>
          Effect.gen(function* () {
            seen.add(kind);
            const repo = path.join(dir, `repo-${String(id)}-${kind}`);
            const wfRel = ".github/workflows/ci.yml";
            fs.mkdirSync(path.join(repo, ".github/workflows"), {
              recursive: true,
            });
            const wfYaml = `name: ci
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
            const oracle = C.computeInvariantOracleDigest({
              id: `inv.${String(id)}`,
              category: "boundary",
              oracleText: "strict_parser_closed",
            });
            const wfRule: C.WorkflowContractRule = {
              id: "ci",
              path: wfRel,
              maxPermissions: { contents: "read" },
              requireExplicitWorkflowPermissions: true,
              requireExplicitJobPermissions: true,
              requiredConcurrencyGroupPatterns: ["github.workflow"],
              requireCancelInProgress: true,
              requirePinnedActionShas: true,
              requiredJobs: ["check"],
            };
            const manifestRes = C.makeContractLockManifest({
              workflows: [wfRule],
              invariants: [
                {
                  id: `inv.${String(id)}`,
                  category: "boundary",
                  oracleDigest: oracle,
                  sourcePath: "packages/core/src/contract/strict-json.ts",
                  minAssertions: 10,
                  description: "Boundary lock",
                },
              ],
            });
            assert(Result.isSuccess(manifestRes));
            const manifest = manifestRes.success;
            const obs: ReadonlyArray<C.ObservedInvariant> = [
              {
                id: `inv.${String(id)}`,
                category: "boundary",
                oracleDigest: oracle,
                sourcePath: "packages/core/src/contract/strict-json.ts",
                assertions: 20,
                passed: true,
              },
            ];

            const manifestFile = path.join(repo, "contract-lock.json");
            const obsFile = path.join(repo, "observed.json");
            fs.writeFileSync(manifestFile, C.canonicalJson(manifest), "utf8");
            fs.writeFileSync(obsFile, C.canonicalJson(obs), "utf8");
            fs.writeFileSync(path.join(repo, wfRel), wfYaml, "utf8");
            const source = path.join(
              repo,
              "packages/core/src/contract/strict-json.ts"
            );
            fs.mkdirSync(path.dirname(source), { recursive: true });
            fs.writeFileSync(source, "export {};\n", "utf8");

            if (
              kind === "contractLockForeignBaseReceipt" ||
              kind === "contractLockForeignKnownViolations" ||
              kind === "boundaryForeignManifestFlag" ||
              kind === "statefulDriftForeignBaseReceipt"
            ) {
              let usageArgv: ReadonlyArray<string>;
              switch (kind) {
                case "contractLockForeignBaseReceipt":
                  usageArgv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--base-receipt",
                    manifestFile,
                    "--json",
                  ];
                  break;
                case "contractLockForeignKnownViolations":
                  usageArgv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--known-violations",
                    obsFile,
                    "--json",
                  ];
                  break;
                case "boundaryForeignManifestFlag":
                  usageArgv = [
                    "gate",
                    "boundary",
                    manifestFile,
                    "--manifest",
                    manifestFile,
                    "--json",
                  ];
                  break;
                case "statefulDriftForeignBaseReceipt":
                  usageArgv = [
                    "gate",
                    "stateful-drift",
                    manifestFile,
                    "--base-receipt",
                    manifestFile,
                    "--json",
                  ];
                  break;
              }
              const usageRes = yield* Effect.result(
                runCli(usageArgv).pipe(Effect.provide(NodeServices.layer))
              );
              assert.isTrue(Result.isFailure(usageRes));
              if (Result.isFailure(usageRes))
                assert.strictEqual(usageRes.failure.code, "usage");
              return;
            }

            let argv: ReadonlyArray<string>;
            let expectedExit: number;
            switch (kind) {
              case "envelopePass": {
                const envFile = path.join(repo, "env.json");
                fs.writeFileSync(
                  envFile,
                  C.canonicalJson({
                    manifest,
                    workflows: { [wfRel]: wfYaml },
                    observedInvariants: obs,
                  }),
                  "utf8"
                );
                argv = [
                  "gate",
                  "contract-lock",
                  envFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 0;
                break;
              }
              case "envelopeDuplicateKey": {
                const dupFile = path.join(repo, "dup.json");
                const mJson = C.canonicalJson(manifest);
                fs.writeFileSync(
                  dupFile,
                  `{"manifest":${mJson},"manifest":${mJson}}`,
                  "utf8"
                );
                argv = ["gate", "contract-lock", dupFile, "--json"];
                expectedExit = 2;
                break;
              }
              case "flagModePass":
                argv = [
                  "gate",
                  "contract-lock",
                  "--manifest",
                  manifestFile,
                  "--observed",
                  obsFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 0;
                break;
              case "flagModeEscalation":
                fs.writeFileSync(
                  path.join(repo, wfRel),
                  Str.replace(
                    "    permissions:\n      contents: read",
                    "    permissions:\n      contents: write"
                  )(wfYaml),
                  "utf8"
                );
                argv = [
                  "gate",
                  "contract-lock",
                  "--manifest",
                  manifestFile,
                  "--observed",
                  obsFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 2;
                break;
              case "flagModeSymlinkEscape": {
                const outside = path.join(dir, `outside-${String(id)}.yml`);
                fs.writeFileSync(outside, wfYaml, "utf8");
                fs.unlinkSync(path.join(repo, wfRel));
                fs.symlinkSync(outside, path.join(repo, wfRel));
                argv = [
                  "gate",
                  "contract-lock",
                  "--manifest",
                  manifestFile,
                  "--observed",
                  obsFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 2;
                break;
              }
              case "flagModeNarrowedBase": {
                const tighterBase = C.makeContractLockManifest({
                  workflows: [
                    {
                      ...wfRule,
                      requiredJobs: ["check", "extra"],
                    },
                  ],
                  invariants: manifest.invariants,
                });
                assert(Result.isSuccess(tighterBase));
                const baseFile = path.join(repo, "base-lock.json");
                fs.writeFileSync(
                  baseFile,
                  C.canonicalJson(tighterBase.success),
                  "utf8"
                );
                argv = [
                  "gate",
                  "contract-lock",
                  "--manifest",
                  manifestFile,
                  "--base-manifest",
                  baseFile,
                  "--observed",
                  obsFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 2;
                break;
              }
              case "flagModeMissingObserved":
                argv = [
                  "gate",
                  "contract-lock",
                  "--manifest",
                  manifestFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 2;
                break;
              case "flagModeMissingManifestFlag":
                argv = [
                  "gate",
                  "contract-lock",
                  "--observed",
                  obsFile,
                  "--cwd",
                  repo,
                  "--json",
                ];
                expectedExit = 2;
                break;
            }
            const res = yield* runCli(argv).pipe(
              Effect.provide(NodeServices.layer)
            );
            assert.strictEqual(res.exitCode, expectedExit);
            assert.strictEqual(res.gate?.gate, "contract-lock");
            assert.strictEqual(res.gate?.ok, expectedExit === 0);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...CONTRACT_CASES]);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
