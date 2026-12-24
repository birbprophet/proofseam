import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const SHA_CHECKOUT = "11d5960a326750d5838078e36cf38b85af677262";
const SHA_SETUP = "cab1ab9eaff52d4857875f4f2c016e36af8f2c76";

const makeValidWorkflowYaml = (jobName: string) => `name: ci
on:
  pull_request: {}
permissions:
  contents: read
concurrency:
  group: \${{ github.workflow }}-\${{ github.event.pull_request.number || github.ref }}
  cancel-in-progress: true
jobs:
  ${jobName}:
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${SHA_CHECKOUT}
      - uses: voidzero-dev/setup-vp@${SHA_SETUP}
      - name: Security Gate
        run: |
          set -euo pipefail
          vp exec toolchain ready
`;

const makeManifest = (input: {
  readonly workflowRule: Parameters<
    typeof C.makeContractLockManifest
  >[0]["workflows"] extends ReadonlyArray<infer W> | undefined
    ? W
    : never;
  readonly invariants: ReadonlyArray<C.LockedInvariantEntry>;
}): C.ContractLockManifest => {
  const res = C.makeContractLockManifest({
    workflows: [input.workflowRule],
    invariants: input.invariants,
  });
  if (Result.isFailure(res)) throw new Error(res.failure.message);
  return res.success;
};

const EVAL_FAULTS = [
  "compliant",
  "nonLockedTestsRemovedOrAdded",
  "stricterJobPermissions",
  "moreAssertionsThanMin",
  "missingWorkflowFile",
  "workflowDuplicateKey",
  "workflowTabIndent",
  "workflowAnchor",
  "missingWorkflowPermissions",
  "missingJobPermissions",
  "escalatedContentsWrite",
  "escalatedStatusesWrite",
  "escalatedWriteAll",
  "escalatedReadAll",
  "invalidPermissionLevel",
  "missingConcurrency",
  "concurrencyGroupMismatch",
  "cancelInProgressMismatch",
  "unpinnedActionTag",
  "unpinnedActionShortSha",
  "unpinnedReusableJob",
  "unpinnedDockerAction",
  "disallowedLocalAction",
  "missingRequiredJob",
  "missingRequiredGateStep",
  "lockedInvariantDeleted",
  "lockedInvariantRenamed",
  "lockedInvariantFailed",
  "lockedInvariantOracleMismatch",
  "lockedInvariantCategoryChanged",
  "lockedInvariantSourceChanged",
  "lockedInvariantAssertionsBelowMin",
  "duplicateObservedInvariant",
  "tamperedManifestDigest",
  "duplicateJsonKeyEnvelope",
] as const;

type EvalFault = (typeof EVAL_FAULTS)[number];

const EXPECTED_EVAL_CODE: Readonly<
  Partial<Record<EvalFault, C.ContractLockViolationCode>>
> = {
  missingWorkflowFile: "workflow-missing",
  workflowDuplicateKey: "workflow-parse-error",
  workflowTabIndent: "workflow-parse-error",
  workflowAnchor: "workflow-parse-error",
  missingWorkflowPermissions: "missing-workflow-permissions",
  missingJobPermissions: "missing-job-permissions",
  escalatedContentsWrite: "permission-escalation",
  escalatedStatusesWrite: "permission-escalation",
  escalatedWriteAll: "permission-escalation",
  escalatedReadAll: "permission-escalation",
  invalidPermissionLevel: "invalid-permissions",
  missingConcurrency: "missing-concurrency",
  concurrencyGroupMismatch: "concurrency-group-mismatch",
  cancelInProgressMismatch: "cancel-in-progress-mismatch",
  unpinnedActionTag: "unpinned-action-sha",
  unpinnedActionShortSha: "unpinned-action-sha",
  unpinnedReusableJob: "unpinned-action-sha",
  unpinnedDockerAction: "unpinned-action-sha",
  disallowedLocalAction: "unpinned-action-sha",
  missingRequiredJob: "missing-required-job",
  missingRequiredGateStep: "missing-required-gate",
  lockedInvariantDeleted: "locked-invariant-missing",
  lockedInvariantRenamed: "locked-invariant-missing",
  lockedInvariantFailed: "locked-invariant-failed",
  lockedInvariantOracleMismatch: "locked-invariant-oracle-mismatch",
  lockedInvariantCategoryChanged: "locked-invariant-weakened",
  lockedInvariantSourceChanged: "locked-invariant-weakened",
  lockedInvariantAssertionsBelowMin: "locked-invariant-weakened",
  duplicateObservedInvariant: "duplicate-observed-invariant",
  tamperedManifestDigest: "invalid-manifest",
  duplicateJsonKeyEnvelope: "invalid-manifest",
};

const PERMISSION_DECLARATIONS = [
  "omitted",
  "null",
  "empty",
  "contentsRead",
  "contentsWrite",
  "readAll",
  "writeAll",
] as const;

type PermissionDeclaration = (typeof PERMISSION_DECLARATIONS)[number];

const DECLARATION_YAML: Readonly<Record<PermissionDeclaration, string>> = {
  omitted: "",
  null: "permissions:\n",
  empty: "permissions: {}\n",
  contentsRead: "permissions: { contents: read }\n",
  contentsWrite: "permissions: { contents: write }\n",
  readAll: "permissions: read-all\n",
  writeAll: "permissions: write-all\n",
};

const JOB_CAPS = ["none", "contentsRead", "allWrite", "uncapped"] as const;

type JobCap = (typeof JOB_CAPS)[number];

const ALL_WRITE: C.PermissionMap = Rec.fromEntries(
  Arr.map(
    C.GITHUB_PERMISSION_SCOPES,
    (scope) => [scope, "write" as const] as const
  )
);

const JOB_CAP_MAPS: Readonly<
  Record<Exclude<JobCap, "uncapped">, C.PermissionMap>
> = {
  none: {},
  contentsRead: { contents: "read" },
  allWrite: ALL_WRITE,
};

const WITHIN_CAP: Readonly<
  Record<JobCap, ReadonlyArray<PermissionDeclaration>>
> = {
  none: ["empty"],
  contentsRead: ["empty", "contentsRead"],
  allWrite: ["empty", "contentsRead", "contentsWrite", "readAll", "writeAll"],
  uncapped: ["empty", "contentsRead", "contentsWrite", "readAll", "writeAll"],
};

const isUndeclared = (declaration: PermissionDeclaration): boolean =>
  declaration === "omitted" || declaration === "null";

it.effect(
  "contract-lock bounds effective inherited workflow permissions by the job cap and rejects indeterminate grants",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0xc0a7_14e7,
        runs: 1200,
        gen: (t) => ({
          workflow: t.pick(PERMISSION_DECLARATIONS) ?? "omitted",
          job: t.pick(PERMISSION_DECLARATIONS) ?? "omitted",
          cap: t.pick(JOB_CAPS) ?? "contentsRead",
        }),
        prop: ({ workflow, job, cap }) =>
          Effect.gen(function* () {
            const manifest = yield* Effect.fromResult(
              C.makeContractLockManifest({
                workflows: [
                  {
                    id: "inherited",
                    path: ".github/workflows/inherited.yml",
                    maxPermissions: ALL_WRITE,
                    ...(cap === "uncapped"
                      ? {}
                      : { jobMaxPermissions: { build: JOB_CAP_MAPS[cap] } }),
                    requireExplicitWorkflowPermissions: false,
                    requireExplicitJobPermissions: false,
                    requirePinnedActionShas: true,
                  },
                ],
              })
            );
            const jobPermissions =
              job === "omitted" ? "" : `    ${DECLARATION_YAML[job]}`;
            const res = C.evaluateContractLock({
              manifest,
              workflows: {
                ".github/workflows/inherited.yml": `name: ci
${DECLARATION_YAML[workflow]}jobs:
  build:
    runs-on: ubuntu-latest
${jobPermissions}    steps:
      - run: echo ok
`,
              },
            });
            const inherited = isUndeclared(job);
            const effective = inherited ? workflow : job;
            const source = inherited ? "inherited" : "explicit";
            if (isUndeclared(effective)) {
              seen.add("indeterminate");
              assert.deepStrictEqual(
                Arr.map(res.violations, (v) => [v.code, v.detail]),
                [["missing-job-permissions", "job.build"]]
              );
              assert.isFalse(res.accepted);
              return;
            }
            if (Arr.contains(WITHIN_CAP[cap], effective)) {
              seen.add(`${source}:bounded`);
              assert.isTrue(res.accepted, JSON.stringify(res.violations));
              return;
            }
            seen.add(`${source}:exceeds`);
            assert.isFalse(res.accepted);
            assert.isTrue(
              Arr.every(
                res.violations,
                (v) =>
                  v.code === "permission-escalation" &&
                  Str.startsWith("job.build:")(v.detail ?? "")
              ),
              JSON.stringify(res.violations)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers(
        [...seen],
        [
          "indeterminate",
          "inherited:bounded",
          "inherited:exceeds",
          "explicit:bounded",
          "explicit:exceeds",
        ]
      );
    }),
  30_000
);

const EQUIVALENT_JOB_KEYS = [
  "build:",
  "build :",
  "'build':",
  '"build":',
  '"\\u0062uild":',
  '"buil\\u0064" :',
] as const;

const AMBIGUOUS_JOB_KEYS = [
  '"\\x62uild":',
  '"\\U00000062uild":',
  '"\\142uild":',
  '"\\u62uild":',
  '"\\ud800build":',
  '"\\u0000build":',
  "&a build:",
  "!!str build:",
  "!local build:",
  "*build :",
  "? build:",
  "{ build: }:",
  "build\u00a0:",
] as const;

const CAPPED_JOB_BODY =
  "    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n";

const AMBIGUOUS_DOCUMENTS = {
  lineSeparator: (doc: string) => `# note\u2028permissions: write-all\n${doc}`,
  paragraphSeparator: (doc: string) => `# note\u2029name: ci\n${doc}`,
  nextLine: (doc: string) => `# note\u0085name: ci\n${doc}`,
  carriageReturn: (doc: string) => `# note\rname: ci\n${doc}`,
  byteOrderMark: (doc: string) => `\ufeff${doc}`,
  secondDocument: (doc: string) => `name: ci\n---\n${doc}`,
  documentMarkerText: (doc: string) => `--- name\n${doc}`,
  flowAnchorKey: (doc: string) => `env: { &a A: b }\n${doc}`,
  flowTagKey: (doc: string) => `env: { !!str A: b }\n${doc}`,
  flowUnspacedColon: (doc: string) => `env: { A:b }\n${doc}`,
  flowInnerQuote: (doc: string) => `env: { A: it's, B: 'c' }\n${doc}`,
  flowSequencePair: (doc: string) => `env: [A: b]\n${doc}`,
  taggedValue: (doc: string) => `name: !!str ci\n${doc}`,
  nestedPlainMapping: (doc: string) => `name: a: b\n${doc}`,
} as const;

type AmbiguousDocument = keyof typeof AMBIGUOUS_DOCUMENTS;

const AMBIGUOUS_DOCUMENT_NAMES = Rec.keys(
  AMBIGUOUS_DOCUMENTS
) as ReadonlyArray<AmbiguousDocument>;

const SUPPORTED_ESCAPES = '"\\/bfnrtu';

const UNSUPPORTED_ESCAPES = Arr.filter(
  Arr.makeBy(0x7f - 0x20, (i) => String.fromCharCode(0x20 + i)),
  (ch) => !Str.includes(ch)(SUPPORTED_ESCAPES)
);

it.effect(
  "contract-lock never lets an alternate YAML spelling of a job key escape its permission cap",
  () =>
    Effect.gen(function* () {
      const manifest = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: [
            {
              id: "spelled",
              path: ".github/workflows/spelled.yml",
              maxPermissions: { contents: "write" },
              jobMaxPermissions: { build: { contents: "read" } },
              requireExplicitWorkflowPermissions: false,
              requireExplicitJobPermissions: false,
              requirePinnedActionShas: true,
            },
          ],
        })
      );
      const codesOf = (yaml: string) =>
        Arr.map(
          C.evaluateContractLock({
            manifest,
            workflows: { ".github/workflows/spelled.yml": yaml },
          }).violations,
          (v) => v.code
        );
      const workflowWith = (key: string) =>
        `permissions:\n  contents: write\njobs:\n  ${key}\n${CAPPED_JOB_BODY}`;
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0xc0a7_e5c5,
        runs: 1500,
        gen: (t) => ({
          kind:
            t.pick([
              "equivalent",
              "ambiguous",
              "escape",
              "document",
            ] as const) ?? "equivalent",
          equivalent: t.pick(EQUIVALENT_JOB_KEYS) ?? "build:",
          ambiguous: t.pick(AMBIGUOUS_JOB_KEYS) ?? '"\\x62uild":',
          escape: t.pick(UNSUPPORTED_ESCAPES) ?? "x",
          at: t.int(0, 5),
          document: t.pick(AMBIGUOUS_DOCUMENT_NAMES) ?? "secondDocument",
        }),
        prop: ({ kind, equivalent, ambiguous, escape, at, document }) =>
          Effect.sync(() => {
            if (kind === "equivalent") {
              seen.add(equivalent);
              assert.deepStrictEqual(codesOf(workflowWith(equivalent)), [
                "permission-escalation",
              ]);
              return;
            }
            if (kind === "ambiguous") {
              seen.add(ambiguous);
              assert.deepStrictEqual(codesOf(workflowWith(ambiguous)), [
                "workflow-parse-error",
              ]);
              return;
            }
            if (kind === "escape") {
              seen.add(`escape:${escape}`);
              const key = `"${Str.slice(0, at)("build")}\\${escape}${Str.slice(at)("build")}":`;
              assert.deepStrictEqual(codesOf(workflowWith(key)), [
                "workflow-parse-error",
              ]);
              return;
            }
            seen.add(document);
            const source = AMBIGUOUS_DOCUMENTS[document](
              `jobs:\n  build:\n    permissions: { contents: read }\n${CAPPED_JOB_BODY}`
            );
            assert.deepStrictEqual(codesOf(source), ["workflow-parse-error"]);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers(
        [...seen],
        [
          ...EQUIVALENT_JOB_KEYS,
          ...AMBIGUOUS_JOB_KEYS,
          ...Arr.map(UNSUPPORTED_ESCAPES, (ch) => `escape:${ch}`),
          ...AMBIGUOUS_DOCUMENT_NAMES,
        ]
      );
    }),
  30_000
);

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
                    { ...obs, oracleDigest: C.sha256Digest("weakened-oracle") },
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
                head = makeHead([{ ...wfRule, requiredGateSteps: [] }], [inv]);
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

const DOGFOOD_MUTATIONS = [
  "none",
  "escalateContentsWrite",
  "escalateStatusesWrite",
  "unpinCheckoutAction",
  "dropConcurrency",
] as const;

it.effect(
  "contract-lock dogfoods checked-in workflows and rejects security regressions under perturbation",
  () =>
    Effect.gen(function* () {
      const repoRoot = path.resolve(import.meta.dirname, "../../../..");
      const readyPath = ".github/workflows/ready.yml";
      const stitchPath = ".github/workflows/stitch-guard.yml";
      const readyYaml = fs.readFileSync(path.join(repoRoot, readyPath), "utf8");
      const stitchYaml = fs.readFileSync(
        path.join(repoRoot, stitchPath),
        "utf8"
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
                [readyPath]: target === "ready" ? mutate(readyYaml) : readyYaml,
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
