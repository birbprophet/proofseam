import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  EVAL_FAULTS,
  EXPECTED_EVAL_CODE,
  makeManifest,
  makeValidWorkflowYaml,
  SHA_CHECKOUT,
  SHA_SETUP,
  type EvalFault,
} from "./fixtures.fake.ts";

export const registerWorkflowEvalTests = (): void => {
  it.effect(
    "contract-lock evaluates GitHub Actions workflow invariants and locked oracle entries fail-closed",
    () =>
      Effect.gen(function* () {
        const seen = new Set<EvalFault>();
        const verdict = yield* checkTape({
          seed: 0xc0a7_10c1,
          runs: 500,
          gen: (t) => ({
            fault: t.pick(EVAL_FAULTS) ?? "compliant",
            id: t.int(1, 40),
          }),
          prop: ({ fault, id }) =>
            Effect.sync(() => {
              seen.add(fault);
              const wfPath = `.github/workflows/ci-${String(id)}.yml`;
              const jobName = `gate_${String(id)}`;
              const oracle = C.computeInvariantOracleDigest({
                id: `inv.conservation.${String(id)}`,
                category: "conservation",
                oracleText: "sum(in) == sum(out) && no_negative_balances",
              });
              const lockedInv: C.LockedInvariantEntry = {
                id: `inv.conservation.${String(id)}`,
                category: "conservation",
                oracleDigest: oracle,
                sourcePath: "packages/core/src/contract/contract-lock.ts",
                minAssertions: 50,
                description: "Conservation oracle",
              };
              const baseRule = {
                id: `wf-${String(id)}`,
                path: wfPath,
                maxPermissions: { contents: "read" as const },
                requireExplicitWorkflowPermissions: true,
                requireExplicitJobPermissions: true,
                requiredConcurrencyGroupPatterns: [
                  "github.workflow",
                  "${{ github.workflow }}-*",
                ],
                requireCancelInProgress: true,
                requirePinnedActionShas: true,
                allowedLocalActions:
                  fault === "disallowedLocalAction" ? false : true,
                requiredJobs: [jobName],
                requiredGateSteps: [
                  {
                    job: jobName,
                    stepName: "Security Gate",
                    runIncludes: "vp exec toolchain ready",
                  },
                ],
              };
              const manifest = makeManifest({
                workflowRule: baseRule,
                invariants: [lockedInv],
              });
              const yaml = makeValidWorkflowYaml(jobName);
              const obs: C.ObservedInvariant = {
                id: lockedInv.id,
                category: "conservation",
                oracleDigest: oracle,
                sourcePath: lockedInv.sourcePath,
                assertions: 60,
                passed: true,
              };

              let res: C.ContractLockVerdict;
              switch (fault) {
                case "compliant":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [obs],
                  });
                  break;
                case "nonLockedTestsRemovedOrAdded":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [
                      obs,
                      {
                        id: "untracked.scratch.test",
                        oracleDigest: C.sha256Digest("any-oracle"),
                        passed: false,
                      },
                    ],
                  });
                  break;
                case "stricterJobPermissions":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "    permissions:\n      contents: read",
                        "    permissions: {}"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "moreAssertionsThanMin":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [{ ...obs, assertions: 500 }],
                  });
                  break;
                case "missingWorkflowFile":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {},
                    observedInvariants: [obs],
                  });
                  break;
                case "workflowDuplicateKey":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: `${yaml}\npermissions:\n  contents: write\n`,
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "workflowTabIndent":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "  contents: read",
                        "\tcontents: read"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "workflowAnchor":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "  contents: read",
                        "  contents: &a read"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "missingWorkflowPermissions":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "permissions:\n  contents: read\n",
                        ""
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "missingJobPermissions":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "    permissions:\n      contents: read\n",
                        ""
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "escalatedContentsWrite":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "      contents: read",
                        "      contents: write"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "escalatedStatusesWrite":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "      contents: read",
                        "      contents: read\n      statuses: write"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "escalatedWriteAll":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "    permissions:\n      contents: read",
                        "    permissions: write-all"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "escalatedReadAll":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "    permissions:\n      contents: read",
                        "    permissions: read-all"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "invalidPermissionLevel":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "      contents: read",
                        "      contents: admin"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "missingConcurrency":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "concurrency:\n  group: ${{ github.workflow }}-${{ github.event.pull_request.number || github.ref }}\n  cancel-in-progress: true\n",
                        ""
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "concurrencyGroupMismatch":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "group: ${{ github.workflow }}-${{ github.event.pull_request.number || github.ref }}",
                        "group: static-lock"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "cancelInProgressMismatch":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "cancel-in-progress: true",
                        "cancel-in-progress: false"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "unpinnedActionTag":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        `actions/checkout@${SHA_CHECKOUT}`,
                        "actions/checkout@v4"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "unpinnedActionShortSha":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        `actions/checkout@${SHA_CHECKOUT}`,
                        "actions/checkout@11d5960"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "unpinnedReusableJob":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: `${yaml}  reused:\n    permissions:\n      contents: read\n    uses: org/repo/.github/workflows/sub.yml@main\n`,
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "unpinnedDockerAction":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        `voidzero-dev/setup-vp@${SHA_SETUP}`,
                        "docker://alpine:latest"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "disallowedLocalAction":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        `voidzero-dev/setup-vp@${SHA_SETUP}`,
                        "./.github/actions/local"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "missingRequiredJob":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(`${jobName}:`, "other_job:")(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "missingRequiredGateStep":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: {
                      [wfPath]: Str.replace(
                        "vp exec toolchain ready",
                        "echo skipped"
                      )(yaml),
                    },
                    observedInvariants: [obs],
                  });
                  break;
                case "lockedInvariantDeleted":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [],
                  });
                  break;
                case "lockedInvariantRenamed":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [{ ...obs, id: `${obs.id}.renamed` }],
                  });
                  break;
                case "lockedInvariantFailed":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [{ ...obs, passed: false }],
                  });
                  break;
                case "lockedInvariantOracleMismatch":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [
                      {
                        ...obs,
                        oracleDigest: C.sha256Digest("weakened-oracle"),
                      },
                    ],
                  });
                  break;
                case "lockedInvariantCategoryChanged":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [{ ...obs, category: "boundary" }],
                  });
                  break;
                case "lockedInvariantSourceChanged":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [
                      {
                        ...obs,
                        sourcePath: "packages/core/src/contract/text.ts",
                      },
                    ],
                  });
                  break;
                case "lockedInvariantAssertionsBelowMin":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [{ ...obs, assertions: 10 }],
                  });
                  break;
                case "duplicateObservedInvariant":
                  res = C.evaluateContractLock({
                    manifest,
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [obs, obs],
                  });
                  break;
                case "tamperedManifestDigest":
                  res = C.evaluateContractLock({
                    manifest: {
                      ...manifest,
                      manifestDigest: C.sha256Digest("tampered"),
                    },
                    workflows: { [wfPath]: yaml },
                    observedInvariants: [obs],
                  });
                  break;
                case "duplicateJsonKeyEnvelope":
                  res = C.evaluateContractLockJson(
                    `{"manifest":${C.canonicalJson(manifest)},"manifest":${C.canonicalJson(manifest)}}`
                  );
                  break;
              }

              const expectedCode = EXPECTED_EVAL_CODE[fault];
              if (expectedCode === undefined) {
                assert.isTrue(
                  res.accepted,
                  `Expected ${fault} to pass, got ${JSON.stringify(res.violations)}`
                );
                assert.strictEqual(res.violations.length, 0);
                return;
              }
              assert.isFalse(res.accepted, `Expected ${fault} to fail`);
              assert.isTrue(
                Arr.some(res.violations, (v) => v.code === expectedCode),
                `Expected ${expectedCode} for ${fault}, got ${JSON.stringify(res.violations)}`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...EVAL_FAULTS]);
      }),
    30_000
  );
};
