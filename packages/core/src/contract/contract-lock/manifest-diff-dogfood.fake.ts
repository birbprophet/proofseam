import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { makeManifest, SHA_CHECKOUT } from "./fixtures.fake.ts";

const DIFF_FAULTS = [
  "identical",
  "additiveWorkflowAndInvariant",
  "tightenedPermissions",
  "raisedMinAssertions",
  "addedRequiredJobAndPattern",
  "workflowLockDeleted",
  "workflowPathChanged",
  "explicitWorkflowPermsWeakened",
  "explicitJobPermsWeakened",
  "pinnedShasWeakened",
  "localActionsWeakened",
  "maxPermissionsRaised",
  "jobMaxPermissionsRaised",
  "concurrencyPatternDropped",
  "cancelInProgressChanged",
  "requiredJobDropped",
  "requiredGateStepDropped",
  "invariantLockDeleted",
  "invariantCategoryChanged",
  "invariantOracleChanged",
  "invariantSourcePathChanged",
  "invariantMinAssertionsLowered",
] as const;

type DiffFault = (typeof DIFF_FAULTS)[number];

const EXPECTED_DIFF_CODE: Readonly<
  Partial<Record<DiffFault, C.ContractLockViolationCode>>
> = {
  workflowLockDeleted: "workflow-lock-deleted",
  workflowPathChanged: "workflow-lock-weakened",
  explicitWorkflowPermsWeakened: "workflow-lock-weakened",
  explicitJobPermsWeakened: "workflow-lock-weakened",
  pinnedShasWeakened: "workflow-lock-weakened",
  localActionsWeakened: "workflow-lock-weakened",
  maxPermissionsRaised: "workflow-lock-weakened",
  jobMaxPermissionsRaised: "workflow-lock-weakened",
  concurrencyPatternDropped: "workflow-lock-weakened",
  cancelInProgressChanged: "workflow-lock-weakened",
  requiredJobDropped: "workflow-lock-weakened",
  requiredGateStepDropped: "workflow-lock-weakened",
  invariantLockDeleted: "invariant-lock-deleted",
  invariantCategoryChanged: "invariant-lock-weakened",
  invariantOracleChanged: "invariant-lock-weakened",
  invariantSourcePathChanged: "invariant-lock-weakened",
  invariantMinAssertionsLowered: "invariant-lock-weakened",
};

const DOGFOOD_MUTATIONS = [
  "none",
  "escalateContentsWrite",
  "escalateStatusesWrite",
  "unpinCheckoutAction",
  "dropConcurrency",
] as const;

export const registerManifestDiffAndDogfoodTests = (): void => {
  it.effect(
    "diffContractLockManifests enforces monotonic base-vs-head contract lock evolution",
    () =>
      Effect.gen(function* () {
        const seen = new Set<DiffFault>();
        const verdict = yield* checkTape({
          seed: 0xc0a7_d1ff,
          runs: 400,
          gen: (t) => ({
            fault: t.pick(DIFF_FAULTS) ?? "identical",
            id: t.int(1, 30),
          }),
          prop: ({ fault, id }) =>
            Effect.sync(() => {
              seen.add(fault);
              const wfRule: C.WorkflowContractRule = {
                id: `wf-${String(id)}`,
                path: `.github/workflows/ci-${String(id)}.yml`,
                maxPermissions: {
                  contents: "read",
                  checks: "read",
                },
                jobMaxPermissions: {
                  build: { contents: "read" },
                },
                requireExplicitWorkflowPermissions: true,
                requireExplicitJobPermissions: true,
                requiredConcurrencyGroupPatterns: ["github.workflow"],
                requireCancelInProgress: true,
                requirePinnedActionShas: true,
                allowedLocalActions: false,
                requiredJobs: ["build"],
                requiredGateSteps: [
                  { job: "build", stepName: "Gate", runIncludes: "ready" },
                ],
              };
              const inv: C.LockedInvariantEntry = {
                id: `inv.sec.${String(id)}`,
                category: "security",
                oracleDigest: C.computeInvariantOracleDigest({
                  id: `inv.sec.${String(id)}`,
                  category: "security",
                  oracleText: "grant_exhaustive",
                }),
                sourcePath: "packages/core/src/contract/contract-lock.ts",
                minAssertions: 25,
                description: "Security lock",
              };
              const base = makeManifest({
                workflowRule: wfRule,
                invariants: [inv],
              });

              const makeHead = (
                wfs: ReadonlyArray<C.WorkflowContractRule>,
                invs: ReadonlyArray<C.LockedInvariantEntry>
              ) => {
                const r = C.makeContractLockManifest({
                  workflows: wfs,
                  invariants: invs,
                });
                if (Result.isFailure(r)) throw new Error(r.failure.message);
                return r.success;
              };

              let head: C.ContractLockManifest;
              switch (fault) {
                case "identical":
                  head = base;
                  break;
                case "additiveWorkflowAndInvariant":
                  head = makeHead(
                    [
                      wfRule,
                      {
                        ...wfRule,
                        id: `wf-extra-${String(id)}`,
                        path: `.github/workflows/extra-${String(id)}.yml`,
                      },
                    ],
                    [
                      inv,
                      {
                        ...inv,
                        id: `inv.extra.${String(id)}`,
                      },
                    ]
                  );
                  break;
                case "tightenedPermissions":
                  head = makeHead(
                    [
                      {
                        ...wfRule,
                        maxPermissions: { contents: "read" },
                        jobMaxPermissions: { build: {} },
                      },
                    ],
                    [inv]
                  );
                  break;
                case "raisedMinAssertions":
                  head = makeHead([wfRule], [{ ...inv, minAssertions: 100 }]);
                  break;
                case "addedRequiredJobAndPattern":
                  head = makeHead(
                    [
                      {
                        ...wfRule,
                        requiredJobs: ["build", "audit"],
                        requiredConcurrencyGroupPatterns: [
                          "github.workflow",
                          "github.ref",
                        ],
                      },
                    ],
                    [inv]
                  );
                  break;
                case "workflowLockDeleted":
                  head = makeHead([], [inv]);
                  break;
                case "workflowPathChanged":
                  head = makeHead(
                    [{ ...wfRule, path: ".github/workflows/decoy.yml" }],
                    [inv]
                  );
                  break;
                case "explicitWorkflowPermsWeakened":
                  head = makeHead(
                    [{ ...wfRule, requireExplicitWorkflowPermissions: false }],
                    [inv]
                  );
                  break;
                case "explicitJobPermsWeakened":
                  head = makeHead(
                    [{ ...wfRule, requireExplicitJobPermissions: false }],
                    [inv]
                  );
                  break;
                case "pinnedShasWeakened":
                  head = makeHead(
                    [{ ...wfRule, requirePinnedActionShas: false }],
                    [inv]
                  );
                  break;
                case "localActionsWeakened":
                  head = makeHead(
                    [{ ...wfRule, allowedLocalActions: true }],
                    [inv]
                  );
                  break;
                case "maxPermissionsRaised":
                  head = makeHead(
                    [
                      {
                        ...wfRule,
                        maxPermissions: {
                          contents: "write",
                          checks: "read",
                        },
                      },
                    ],
                    [inv]
                  );
                  break;
                case "jobMaxPermissionsRaised":
                  head = makeHead(
                    [
                      {
                        ...wfRule,
                        jobMaxPermissions: {
                          build: {
                            contents: "read",
                            statuses: "write",
                          },
                        },
                      },
                    ],
                    [inv]
                  );
                  break;
                case "concurrencyPatternDropped":
                  head = makeHead(
                    [{ ...wfRule, requiredConcurrencyGroupPatterns: [] }],
                    [inv]
                  );
                  break;
                case "cancelInProgressChanged":
                  head = makeHead(
                    [{ ...wfRule, requireCancelInProgress: false }],
                    [inv]
                  );
                  break;
                case "requiredJobDropped":
                  head = makeHead([{ ...wfRule, requiredJobs: [] }], [inv]);
                  break;
                case "requiredGateStepDropped":
                  head = makeHead(
                    [{ ...wfRule, requiredGateSteps: [] }],
                    [inv]
                  );
                  break;
                case "invariantLockDeleted":
                  head = makeHead([wfRule], []);
                  break;
                case "invariantCategoryChanged":
                  head = makeHead([wfRule], [{ ...inv, category: "boundary" }]);
                  break;
                case "invariantOracleChanged":
                  head = makeHead(
                    [wfRule],
                    [{ ...inv, oracleDigest: C.sha256Digest("mutated-oracle") }]
                  );
                  break;
                case "invariantSourcePathChanged":
                  head = makeHead(
                    [wfRule],
                    [
                      {
                        ...inv,
                        sourcePath: "packages/core/src/contract/text.ts",
                      },
                    ]
                  );
                  break;
                case "invariantMinAssertionsLowered":
                  head = makeHead([wfRule], [{ ...inv, minAssertions: 5 }]);
                  break;
              }

              const diff = C.diffContractLockManifests({ base, head });
              const expectedCode = EXPECTED_DIFF_CODE[fault];
              if (expectedCode === undefined) {
                assert.isTrue(
                  diff.accepted,
                  `Expected diff ${fault} to pass, got ${JSON.stringify(diff.violations)}`
                );
                return;
              }
              assert.isFalse(diff.accepted, `Expected diff ${fault} to fail`);
              assert.isTrue(
                Arr.some(diff.violations, (v) => v.code === expectedCode),
                `Expected ${expectedCode} for diff ${fault}, got ${JSON.stringify(diff.violations)}`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...DIFF_FAULTS]);
      }),
    30_000
  );

  it.effect(
    "contract-lock dogfoods checked-in workflows and rejects security regressions under perturbation",
    () =>
      Effect.gen(function* () {
        const repoRoot = path.resolve(import.meta.dirname, "../../../../..");
        const readyPath = ".github/workflows/ready.yml";
        const stitchPath = ".github/workflows/stitch-guard.yml";
        const decodeUtf8 = new TextDecoder("utf-8", { fatal: true });
        const readyYaml = decodeUtf8.decode(
          fs.readFileSync(path.join(repoRoot, readyPath))
        );
        const stitchYaml = decodeUtf8.decode(
          fs.readFileSync(path.join(repoRoot, stitchPath))
        );
        const pinned = (yaml: string, rule: C.WorkflowContractRule) =>
          Effect.fromResult(
            C.pinWorkflow({ source: { path: rule.path, yaml }, rule })
          );
        const manifestRes = C.makeContractLockManifest({
          workflows: [
            yield* pinned(readyYaml, {
              id: "repo-ready",
              path: readyPath,
              maxPermissions: { contents: "read" },
              requireExplicitWorkflowPermissions: true,
              requireExplicitJobPermissions: true,
              requiredConcurrencyGroupPatterns: [
                "github.workflow",
                "github.event.pull_request.number || github.ref",
              ],
              requirePinnedActionShas: true,
              requiredJobs: ["select", "static", "shards", "ready"],
            }),
            yield* pinned(stitchYaml, {
              id: "repo-stitch-guard",
              path: stitchPath,
              maxPermissions: { contents: "read" },
              requireExplicitWorkflowPermissions: true,
              requireExplicitJobPermissions: true,
              requiredConcurrencyGroupPatterns: ["github.workflow"],
              requireCancelInProgress: true,
              requirePinnedActionShas: true,
              requiredJobs: ["stitch-guard"],
            }),
          ],
          invariants: [],
        });
        const manifest = yield* Effect.fromResult(manifestRes);
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0xc0a7_d09f,
          runs: 60,
          gen: (t) => ({
            target: t.pick(["ready", "stitch"] as const) ?? "ready",
            mutation: t.pick(DOGFOOD_MUTATIONS) ?? "none",
          }),
          prop: ({ target, mutation }) =>
            Effect.sync(() => {
              seen.add(mutation);
              const mutate = (src: string) => {
                if (mutation === "escalateContentsWrite")
                  return Str.replace("contents: read", "contents: write")(src);
                if (mutation === "escalateStatusesWrite")
                  return Str.replace(
                    "contents: read",
                    "contents: read\n  statuses: write"
                  )(src);
                if (mutation === "unpinCheckoutAction")
                  return Str.replace(
                    `actions/checkout@${SHA_CHECKOUT}`,
                    "actions/checkout@v4"
                  )(src);
                if (mutation === "dropConcurrency")
                  return Str.replace("concurrency:", "x_concurrency:")(src);
                return src;
              };
              const res = C.evaluateContractLock({
                manifest,
                workflows: {
                  [readyPath]:
                    target === "ready" ? mutate(readyYaml) : readyYaml,
                  [stitchPath]:
                    target === "stitch" ? mutate(stitchYaml) : stitchYaml,
                },
              });
              if (mutation === "none") {
                assert.isTrue(
                  res.accepted,
                  `Dogfood workflow check failed: ${JSON.stringify(res.violations)}`
                );
                return;
              }
              assert.isFalse(
                res.accepted,
                `Expected dogfood mutation ${mutation} on ${target} to fail`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...DOGFOOD_MUTATIONS]);
      }),
    30_000
  );
};
