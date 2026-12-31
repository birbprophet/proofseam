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

import { exhaustive } from "../exhaustive.fake.ts";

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
      const spellingCases = [
        ...Arr.map(EQUIVALENT_JOB_KEYS, (key) => ({
          kind: "equivalent" as const,
          key,
          label: key,
        })),
        ...Arr.map(AMBIGUOUS_JOB_KEYS, (key) => ({
          kind: "ambiguous" as const,
          key,
          label: key,
        })),
        ...Arr.map(UNSUPPORTED_ESCAPES, (ch) => ({
          kind: "escape" as const,
          ch,
          label: `escape:${ch}`,
        })),
        ...Arr.map(AMBIGUOUS_DOCUMENT_NAMES, (name) => ({
          kind: "document" as const,
          name,
          label: name,
        })),
      ];
      assert.strictEqual(spellingCases.length, 119);
      const seen = new Set<string>();
      const baseSeed = 0xc0a7_e5c5;
      const completedPairs = new Set<string>();
      const allVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, spellingCases.length - 1) },
        prop: ({ index }) =>
          Effect.gen(function* () {
            const entry = spellingCases[index];
            assert.isDefined(entry, String(index));
            let completed = 0;
            const verdict = yield* checkTape({
              seed: (baseSeed + index * 13) >>> 0,
              runs: 13,
              gen: (t) => ({
                at: t.int(0, 5),
                stepTag: `ok${String(t.int(1, 9999))}`,
              }),
              prop: ({ at: randomAt, stepTag }) =>
                Effect.sync(() => {
                  const body = Str.replace(
                    "echo ok",
                    `echo ${stepTag}`
                  )(CAPPED_JOB_BODY);
                  if (entry.kind === "equivalent") {
                    assert.deepStrictEqual(
                      codesOf(
                        `permissions:\n  contents: write\njobs:\n  ${entry.key}\n${body}`
                      ),
                      ["permission-escalation"]
                    );
                  } else if (entry.kind === "ambiguous") {
                    assert.deepStrictEqual(
                      codesOf(
                        `permissions:\n  contents: write\njobs:\n  ${entry.key}\n${body}`
                      ),
                      ["workflow-parse-error"]
                    );
                  } else if (entry.kind === "escape") {
                    const at = completed < 6 ? completed : randomAt;
                    const key = `"${Str.slice(0, at)("build")}\\${entry.ch}${Str.slice(at)("build")}":`;
                    assert.deepStrictEqual(
                      codesOf(
                        `permissions:\n  contents: write\njobs:\n  ${key}\n${body}`
                      ),
                      ["workflow-parse-error"]
                    );
                    completedPairs.add(`${entry.ch}:${String(at)}`);
                  } else {
                    const source = AMBIGUOUS_DOCUMENTS[entry.name](
                      `jobs:\n  build:\n    permissions: { contents: read }\n${body}`
                    );
                    assert.deepStrictEqual(codesOf(source), [
                      "workflow-parse-error",
                    ]);
                  }
                  completed += 1;
                  seen.add(entry.label);
                }),
            });
            assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
            assert.strictEqual(completed, 13, entry.label);
          }),
      });
      assert.strictEqual(allVerdict._tag, "Passed", JSON.stringify(allVerdict));
      assert.sameMembers(
        [...completedPairs],
        Arr.flatMap(UNSUPPORTED_ESCAPES, (ch) =>
          Arr.map([0, 1, 2, 3, 4, 5], (at) => `${ch}:${String(at)}`)
        )
      );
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

const INVALID_GOVERNANCE_PATHS = [
  "",
  "/AGENTS.md",
  "../AGENTS.md",
  "skills/../AGENTS.md",
  "./AGENTS.md",
  "skills/./SKILL.md",
  "skills//SKILL.md",
  "skills/",
  "skills\\SKILL.md",
  "C:/AGENTS.md",
  "AGENTS.md\0",
  "AGENTS.md\n",
  "a\u0080b",
  "a\u0085b",
  "a\u009fb",
  "__proto__",
  "constructor",
  "prototype",
  "skills/__proto__/SKILL.md",
] as const;

const INVALID_GOVERNANCE_DIGESTS = [
  "",
  Str.repeat(63)("a"),
  Str.repeat(65)("a"),
  Str.repeat(64)("A"),
  `sha256:${Str.repeat(64)("a")}`,
  `${Str.repeat(63)("a")}g`,
] as const;

const GOVERNANCE_EVAL_FAULTS = [
  "compliant",
  "governanceOnly",
  "statusPresentMatch",
  "statusPresentDrift",
  "digestDrift",
  "missingFile",
  "missingMap",
  "symlinkEscape",
  "unreadable",
  "oversizedStatus",
  "oversizedContent",
  "oversizedManifest",
  "duplicatePath",
  "duplicatePathJson",
  "protoKey",
  "constructorKey",
  "prototypeKey",
  "excessManifestKey",
  "excessEntryKey",
] as const;
type GovernanceEvalFault = (typeof GOVERNANCE_EVAL_FAULTS)[number];

const GOVERNANCE_DIFF_FAULTS = [
  "identical",
  "additiveFromOmitted",
  "additiveExtraEntry",
  "removedEntry",
  "removedAllEntries",
  "changedDigest",
  "duplicateInBase",
  "duplicateInHead",
  "forbiddenInBase",
  "forbiddenInHead",
] as const;
type GovernanceDiffFault = (typeof GOVERNANCE_DIFF_FAULTS)[number];

it.effect(
  "contract-lock preserves legacy manifests without governanceFiles and validates governance paths and digests",
  () =>
    Effect.gen(function* () {
      const repoRoot = path.resolve(import.meta.dirname, "../../../..");
      const raw = fs.readFileSync(
        path.join(repoRoot, ".github/contract-lock.json"),
        "utf8"
      );
      const decoded = C.decodeContractLockManifestJson(raw);
      assert(Result.isSuccess(decoded));
      assert.isDefined(decoded.success.governanceFiles);
      const legacyJson = JSON.stringify({
        schemaVersion: decoded.success.schemaVersion,
        workflows: decoded.success.workflows,
        invariants: decoded.success.invariants,
        manifestDigest: C.computeContractLockDigest({
          schemaVersion: decoded.success.schemaVersion,
          workflows: decoded.success.workflows,
          invariants: decoded.success.invariants,
        }),
      });
      const legacyDecoded = C.decodeContractLockManifestJson(legacyJson);
      assert(Result.isSuccess(legacyDecoded));
      assert.isUndefined(legacyDecoded.success.governanceFiles);
      assert.strictEqual(
        C.computeContractLockDigest({
          schemaVersion: legacyDecoded.success.schemaVersion,
          workflows: legacyDecoded.success.workflows,
          invariants: legacyDecoded.success.invariants,
        }),
        legacyDecoded.success.manifestDigest
      );
      const legacy = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: legacyDecoded.success.workflows,
          invariants: legacyDecoded.success.invariants,
        })
      );
      assert.strictEqual(
        legacy.manifestDigest,
        legacyDecoded.success.manifestDigest
      );
      const legacyEval = C.evaluateContractLock({
        manifest: legacy,
        workflows: Rec.fromEntries(
          Arr.map(legacy.workflows, (w) => [
            w.path,
            fs.readFileSync(path.join(repoRoot, w.path), "utf8"),
          ])
        ),
      });
      assert.isUndefined(legacyEval.checkedGovernanceFiles);

      const sha = C.computeGovernanceSha256("policy v1\n");
      assert.match(sha, /^[0-9a-f]{64}$/u);

      for (const badPath of INVALID_GOVERNANCE_PATHS) {
        const res = C.makeContractLockManifest({
          governanceFiles: [{ path: badPath, sha256: sha }],
        });
        assert.isTrue(Result.isFailure(res), `Expected bad path ${badPath}`);
      }
      for (const badDigest of INVALID_GOVERNANCE_DIGESTS) {
        const res = C.makeContractLockManifest({
          governanceFiles: [{ path: "AGENTS.md", sha256: badDigest }],
        });
        assert.isTrue(
          Result.isFailure(res),
          `Expected bad digest ${badDigest}`
        );
      }

      const tooMany = Arr.makeBy(C.MAX_GOVERNANCE_FILES + 1, (i) => ({
        path: `skills/s${Str.padStart(4, "0")(String(i))}/SKILL.md`,
        sha256: sha,
      }));
      assert.isTrue(
        Result.isFailure(
          C.makeContractLockManifest({ governanceFiles: tooMany })
        )
      );
    })
);

it.effect(
  "contract-lock evaluates governanceFiles fail-closed with permutation-invariant diagnostics and digests",
  () =>
    Effect.gen(function* () {
      const agentsText = "# AGENTS\n";
      const secText = "# SECURITY\n";
      const agentsSha = C.computeGovernanceSha256(agentsText);
      const secSha = C.computeGovernanceSha256(secText);
      const driftedSha = C.computeGovernanceSha256("# TAMPERED\n");
      const wfPath = ".github/workflows/ci.yml";
      const wfYaml = makeValidWorkflowYaml("gate");
      const wfRule: C.WorkflowContractRule = {
        id: "ci",
        path: wfPath,
        maxPermissions: { contents: "read" },
        requireExplicitWorkflowPermissions: true,
        requireExplicitJobPermissions: true,
        requiredConcurrencyGroupPatterns: ["github.workflow"],
        requireCancelInProgress: true,
        requirePinnedActionShas: true,
        requiredJobs: ["gate"],
      };
      const baseManifest = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: [wfRule],
          governanceFiles: [
            { path: "SECURITY.md", sha256: secSha },
            { path: "AGENTS.md", sha256: agentsSha },
          ],
        })
      );
      assert.deepStrictEqual(
        Arr.map(baseManifest.governanceFiles ?? [], (g) => g.path),
        ["AGENTS.md", "SECURITY.md"]
      );

      const seen = new Set<GovernanceEvalFault>();
      const verdict = yield* checkTape({
        seed: 0x342_e0a1,
        runs: 260,
        gen: (t) => ({
          fault: t.pick(GOVERNANCE_EVAL_FAULTS) ?? "compliant",
        }),
        prop: ({ fault }) =>
          Effect.sync(() => {
            seen.add(fault);
            const run = (m: C.ContractLockManifest, extra = {}) =>
              C.evaluateContractLock({
                manifest: m,
                workflows: { [wfPath]: wfYaml },
                governanceFileContents: {
                  "AGENTS.md": agentsText,
                  "SECURITY.md": secText,
                },
                ...extra,
              });
            let res: C.ContractLockVerdict;
            switch (fault) {
              case "compliant":
                res = run(baseManifest);
                assert.isTrue(res.accepted, JSON.stringify(res.violations));
                assert.deepStrictEqual(res.checkedGovernanceFiles, [
                  "AGENTS.md",
                  "SECURITY.md",
                ]);
                return;
              case "governanceOnly": {
                const only = C.makeContractLockManifest({
                  governanceFiles: [{ path: "AGENTS.md", sha256: agentsSha }],
                });
                assert(Result.isSuccess(only));
                res = C.evaluateContractLock({
                  manifest: only.success,
                  governanceFileContents: { "AGENTS.md": agentsText },
                });
                assert.isTrue(res.accepted, JSON.stringify(res.violations));
                return;
              }
              case "statusPresentMatch":
                res = run(baseManifest, {
                  governanceFileStatuses: {
                    "AGENTS.md": { status: "present", sha256: agentsSha },
                    "SECURITY.md": { status: "present", sha256: secSha },
                  },
                });
                assert.isTrue(res.accepted, JSON.stringify(res.violations));
                return;
              case "statusPresentDrift":
                res = run(baseManifest, {
                  governanceFileStatuses: {
                    "AGENTS.md": { status: "present", sha256: driftedSha },
                    "SECURITY.md": { status: "present", sha256: secSha },
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "governance-digest-drift" &&
                      v.target === "AGENTS.md"
                  )
                );
                return;
              case "digestDrift":
                res = run(baseManifest, {
                  governanceFileContents: {
                    "AGENTS.md": "# TAMPERED\n",
                    "SECURITY.md": secText,
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) => v.code === "governance-digest-drift"
                  )
                );
                return;
              case "missingFile":
                res = run(baseManifest, {
                  governanceFileContents: { "SECURITY.md": secText },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "governance-file-missing" &&
                      v.target === "AGENTS.md"
                  )
                );
                return;
              case "missingMap":
                res = C.evaluateContractLock({
                  manifest: baseManifest,
                  workflows: { [wfPath]: wfYaml },
                });
                assert.isFalse(res.accepted);
                assert.strictEqual(res.violations.length, 2);
                assert.isTrue(
                  Arr.every(
                    res.violations,
                    (v) => v.code === "governance-file-missing"
                  )
                );
                return;
              case "symlinkEscape":
                res = run(baseManifest, {
                  governanceFileStatuses: {
                    "AGENTS.md": { status: "symlink-escape" },
                    "SECURITY.md": { status: "present", sha256: secSha },
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) => v.code === "governance-symlink-escape"
                  )
                );
                return;
              case "unreadable":
                res = run(baseManifest, {
                  governanceFileStatuses: {
                    "AGENTS.md": { status: "unreadable" },
                    "SECURITY.md": { status: "present", sha256: secSha },
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) => v.code === "governance-file-unreadable"
                  )
                );
                return;
              case "oversizedStatus":
                res = run(baseManifest, {
                  governanceFileStatuses: {
                    "AGENTS.md": { status: "oversized" },
                    "SECURITY.md": { status: "present", sha256: secSha },
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) => v.code === "governance-file-oversized"
                  )
                );
                return;
              case "oversizedContent":
                res = run(baseManifest, {
                  governanceFileContents: {
                    "AGENTS.md": Str.repeat(C.MAX_GOVERNANCE_FILE_BYTES + 1)(
                      "x"
                    ),
                    "SECURITY.md": secText,
                  },
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) => v.code === "governance-file-oversized"
                  )
                );
                return;
              case "oversizedManifest": {
                const big = `${Str.repeat(C.MAX_CONTRACT_LOCK_MANIFEST_BYTES + 1)(" ")}${JSON.stringify(baseManifest)}`;
                const dec = C.decodeContractLockManifestJson(big);
                assert.isTrue(Result.isFailure(dec));
                if (Result.isFailure(dec))
                  assert.include(dec.failure, "maximum size");
                return;
              }
              case "duplicatePath": {
                const dup = {
                  ...baseManifest,
                  governanceFiles: [
                    { path: "AGENTS.md", sha256: agentsSha },
                    { path: "AGENTS.md", sha256: driftedSha },
                    { path: "SECURITY.md", sha256: secSha },
                  ],
                };
                res = C.evaluateContractLock({ manifest: dup });
                assert.isFalse(res.accepted);
                assert.strictEqual(
                  res.violations[0]?.code,
                  "duplicate-governance-path"
                );
                assert.strictEqual(res.violations[0]?.target, "AGENTS.md");
                assert.isTrue(
                  Result.isFailure(
                    C.makeContractLockManifest({
                      governanceFiles: dup.governanceFiles,
                    })
                  )
                );
                return;
              }
              case "duplicatePathJson": {
                const dup = {
                  ...baseManifest,
                  governanceFiles: [
                    { path: "SECURITY.md", sha256: secSha },
                    { path: "AGENTS.md", sha256: driftedSha },
                    { path: "AGENTS.md", sha256: agentsSha },
                  ],
                };
                res = C.evaluateContractLockJson(
                  JSON.stringify({ manifest: dup })
                );
                assert.isFalse(res.accepted);
                assert.strictEqual(
                  res.violations[0]?.code,
                  "duplicate-governance-path"
                );
                return;
              }
              case "protoKey": {
                const raw = `{"__proto__":{"polluted":true},"schemaVersion":"contract-lock/1","workflows":[],"invariants":[],"manifestDigest":"${baseManifest.manifestDigest}"}`;
                const dec = C.decodeContractLockManifestJson(raw);
                assert.isTrue(Result.isFailure(dec));
                if (Result.isFailure(dec))
                  assert.include(dec.failure, "forbidden key");
                res = C.evaluateContractLockJson(`{"manifest":${raw}}`);
                assert.isFalse(res.accepted);
                assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
                assert.include(res.violations[0]?.message ?? "", "forbidden");
                return;
              }
              case "constructorKey": {
                const parsed = C.parseStrictJson(
                  JSON.stringify({ ...baseManifest, constructor: { bad: 1 } })
                );
                assert(Result.isSuccess(parsed));
                assert.isTrue(
                  Result.isFailure(C.decodeContractLockManifest(parsed.success))
                );
                const evaluated = C.evaluateContractLockJson(
                  JSON.stringify({ manifest: parsed.success })
                );
                assert.isFalse(evaluated.accepted);
                assert.include(
                  evaluated.violations[0]?.message ?? "",
                  "forbidden"
                );
                return;
              }
              case "prototypeKey": {
                const bad = {
                  ...baseManifest,
                  prototype: { polluted: true },
                } as C.ContractLockManifest;
                assert.isTrue(
                  Result.isFailure(C.decodeContractLockManifest(bad))
                );
                res = C.evaluateContractLock({ manifest: bad });
                assert.isFalse(res.accepted);
                assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
                assert.include(res.violations[0]?.message ?? "", "forbidden");
                return;
              }
              case "excessManifestKey": {
                const bad = {
                  ...baseManifest,
                  unexpected: true,
                } as C.ContractLockManifest;
                assert.isTrue(
                  Result.isFailure(C.decodeContractLockManifest(bad))
                );
                return;
              }
              case "excessEntryKey": {
                assert.isTrue(
                  Result.isFailure(
                    C.decodeContractLockManifest({
                      ...baseManifest,
                      governanceFiles: [
                        { path: "AGENTS.md", sha256: agentsSha, extra: 1 },
                      ],
                    })
                  )
                );
                return;
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...GOVERNANCE_EVAL_FAULTS]);

      const m1 = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: [wfRule],
          governanceFiles: [
            { path: "AGENTS.md", sha256: agentsSha },
            { path: "SECURITY.md", sha256: secSha },
          ],
        })
      );
      const m2 = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: [wfRule],
          governanceFiles: [
            { path: "SECURITY.md", sha256: secSha },
            { path: "AGENTS.md", sha256: agentsSha },
          ],
        })
      );
      assert.strictEqual(m1.manifestDigest, m2.manifestDigest);
      const v1 = C.evaluateContractLock({
        manifest: m1,
        workflows: { [wfPath]: wfYaml },
        governanceFileContents: { "AGENTS.md": "# drifted\n" },
      });
      const v2 = C.evaluateContractLock({
        manifest: m2,
        workflows: { [wfPath]: wfYaml },
        governanceFileContents: { "AGENTS.md": "# drifted\n" },
      });
      assert.deepStrictEqual(v1.violations, v2.violations);
      assert.strictEqual(v1.verdictDigest, v2.verdictDigest);

      const dupA = C.evaluateContractLock({
        manifest: {
          ...m1,
          governanceFiles: [
            { path: "AGENTS.md", sha256: agentsSha },
            { path: "SECURITY.md", sha256: secSha },
            { path: "AGENTS.md", sha256: driftedSha },
          ],
        },
      });
      const dupB = C.evaluateContractLock({
        manifest: {
          ...m1,
          governanceFiles: [
            { path: "AGENTS.md", sha256: driftedSha },
            { path: "SECURITY.md", sha256: secSha },
            { path: "AGENTS.md", sha256: agentsSha },
          ],
        },
      });
      assert.deepStrictEqual(dupA.violations, dupB.violations);
      assert.strictEqual(dupA.verdictDigest, dupB.verdictDigest);

      const c1Manifest = {
        ...m1,
        governanceFiles: [{ path: "a\u0085b", sha256: agentsSha }],
      };
      assert.isTrue(
        Result.isFailure(
          C.makeContractLockManifest({
            governanceFiles: c1Manifest.governanceFiles,
          })
        )
      );
      assert.isTrue(Result.isFailure(C.decodeContractLockManifest(c1Manifest)));

      const hugeDesc = Str.repeat(C.MAX_CONTRACT_LOCK_MANIFEST_BYTES)("x");
      const oversizedInv = {
        ...m1,
        invariants: [
          {
            id: "inv-big",
            category: "security" as const,
            oracleDigest: agentsSha,
            sourcePath: "AGENTS.md",
            minAssertions: 1,
            description: hugeDesc,
          },
        ],
      };
      const oversizedJson = JSON.stringify(oversizedInv);
      const decOversizedObj = C.decodeContractLockManifest(oversizedInv);
      assert.isTrue(Result.isFailure(decOversizedObj));
      if (Result.isFailure(decOversizedObj))
        assert.include(decOversizedObj.failure.message, "maximum size");
      const decOversizedJson = C.decodeContractLockManifestJson(oversizedJson);
      assert.isTrue(Result.isFailure(decOversizedJson));
      if (Result.isFailure(decOversizedJson))
        assert.include(decOversizedJson.failure, "maximum size");
      const diffOversizedBase = C.diffContractLockManifests({
        base: oversizedInv,
        head: m1,
      });
      assert.isFalse(diffOversizedBase.accepted);
      assert.include(
        diffOversizedBase.violations[0]?.message ?? "",
        "maximum size"
      );
      const diffOversizedHead = C.diffContractLockManifests({
        base: m1,
        head: oversizedInv,
      });
      assert.isFalse(diffOversizedHead.accepted);
      assert.include(
        diffOversizedHead.violations[0]?.message ?? "",
        "maximum size"
      );
      const evalOversizedHead = C.evaluateContractLock({
        manifest: oversizedInv,
      });
      assert.isFalse(evalOversizedHead.accepted);
      assert.include(
        evalOversizedHead.violations[0]?.message ?? "",
        "maximum size"
      );
      const evalOversizedBase = C.evaluateContractLock({
        manifest: m1,
        baseManifest: oversizedInv,
      });
      assert.isFalse(evalOversizedBase.accepted);
      assert.include(
        evalOversizedBase.violations[0]?.message ?? "",
        "maximum size"
      );
      const evalJsonOversizedHead = C.evaluateContractLockJson(
        JSON.stringify({ manifest: oversizedInv })
      );
      assert.isFalse(evalJsonOversizedHead.accepted);
      assert.include(
        evalJsonOversizedHead.violations[0]?.message ?? "",
        "maximum size"
      );
      const evalJsonOversizedBase = C.evaluateContractLockJson(
        JSON.stringify({ manifest: m1, baseManifest: oversizedInv })
      );
      assert.isFalse(evalJsonOversizedBase.accepted);
      assert.include(
        evalJsonOversizedBase.violations[0]?.message ?? "",
        "maximum size"
      );

      const excessA = { ...m1, z: 1, a: 2 } as C.ContractLockManifest;
      const excessB = { ...m1, a: 2, z: 1 } as C.ContractLockManifest;
      const decExcessA = C.decodeContractLockManifest(excessA);
      const decExcessB = C.decodeContractLockManifest(excessB);
      assert.isTrue(Result.isFailure(decExcessA));
      assert.isTrue(Result.isFailure(decExcessB));
      if (Result.isFailure(decExcessA) && Result.isFailure(decExcessB))
        assert.strictEqual(
          decExcessA.failure.message,
          decExcessB.failure.message
        );
      const evalExcessA = C.evaluateContractLock({ manifest: excessA });
      const evalExcessB = C.evaluateContractLock({ manifest: excessB });
      assert.isFalse(evalExcessA.accepted);
      assert.deepStrictEqual(evalExcessA.violations, evalExcessB.violations);
      assert.strictEqual(evalExcessA.verdictDigest, evalExcessB.verdictDigest);
      const diffExcessA = C.diffContractLockManifests({
        base: excessA,
        head: m1,
      });
      const diffExcessB = C.diffContractLockManifests({
        base: excessB,
        head: m1,
      });
      assert.deepStrictEqual(diffExcessA.violations, diffExcessB.violations);
      assert.strictEqual(diffExcessA.verdictDigest, diffExcessB.verdictDigest);
      const jsonExcessA = C.evaluateContractLockJson(
        JSON.stringify({ manifest: excessA })
      );
      const jsonExcessB = C.evaluateContractLockJson(
        JSON.stringify({ manifest: excessB })
      );
      assert.deepStrictEqual(jsonExcessA.violations, jsonExcessB.violations);
      assert.strictEqual(jsonExcessA.verdictDigest, jsonExcessB.verdictDigest);

      const badGovEntry1 = { path: "", sha256: Str.repeat(64)("a") };
      const badGovEntry2 = { path: "b", sha256: "bad" };
      const badGovA = {
        ...m1,
        governanceFiles: [badGovEntry1, badGovEntry2],
      } as C.ContractLockManifest;
      const badGovB = {
        ...m1,
        governanceFiles: [badGovEntry2, badGovEntry1],
      } as C.ContractLockManifest;
      const evalBadGovA = C.evaluateContractLock({ manifest: badGovA });
      const evalBadGovB = C.evaluateContractLock({ manifest: badGovB });
      assert.isFalse(evalBadGovA.accepted);
      assert.strictEqual(evalBadGovA.violations.length, 2);
      assert.deepStrictEqual(evalBadGovA.violations, evalBadGovB.violations);
      assert.strictEqual(evalBadGovA.verdictDigest, evalBadGovB.verdictDigest);
      const diffBadGovA = C.diffContractLockManifests({
        base: badGovA,
        head: m1,
      });
      const diffBadGovB = C.diffContractLockManifests({
        base: badGovB,
        head: m1,
      });
      assert.strictEqual(diffBadGovA.violations.length, 2);
      assert.deepStrictEqual(diffBadGovA.violations, diffBadGovB.violations);
      assert.strictEqual(diffBadGovA.verdictDigest, diffBadGovB.verdictDigest);
      const jsonBadGovA = C.evaluateContractLockJson(
        JSON.stringify({ manifest: badGovA })
      );
      const jsonBadGovB = C.evaluateContractLockJson(
        JSON.stringify({ manifest: badGovB })
      );
      assert.strictEqual(jsonBadGovA.violations.length, 2);
      assert.deepStrictEqual(jsonBadGovA.violations, jsonBadGovB.violations);
      assert.strictEqual(jsonBadGovA.verdictDigest, jsonBadGovB.verdictDigest);

      const decBadGovA = C.decodeContractLockManifest(badGovA);
      const decBadGovB = C.decodeContractLockManifest(badGovB);
      assert.isTrue(Result.isFailure(decBadGovA));
      assert.isTrue(Result.isFailure(decBadGovB));
      if (Result.isFailure(decBadGovA) && Result.isFailure(decBadGovB))
        assert.strictEqual(
          decBadGovA.failure.message,
          decBadGovB.failure.message
        );

      const decJsonBadGovA = C.decodeContractLockManifestJson(
        JSON.stringify(badGovA)
      );
      const decJsonBadGovB = C.decodeContractLockManifestJson(
        JSON.stringify(badGovB)
      );
      assert.isTrue(Result.isFailure(decJsonBadGovA));
      assert.isTrue(Result.isFailure(decJsonBadGovB));
      if (Result.isFailure(decJsonBadGovA) && Result.isFailure(decJsonBadGovB))
        assert.strictEqual(decJsonBadGovA.failure, decJsonBadGovB.failure);

      const circular: Record<string, unknown> = {};
      circular["self"] = circular;
      const circularManifest = {
        ...m1,
        extra: circular,
      } as C.ContractLockManifest;
      const decCircular = C.decodeContractLockManifest(circularManifest);
      assert.isTrue(Result.isFailure(decCircular));
      if (Result.isFailure(decCircular))
        assert.include(decCircular.failure.message, "circular");
      const evalCircular = C.evaluateContractLock({
        manifest: circularManifest,
      });
      assert.isFalse(evalCircular.accepted);
      assert.strictEqual(evalCircular.violations[0]?.code, "invalid-manifest");
      assert.include(evalCircular.violations[0]?.message ?? "", "circular");
      const evalCircularBase = C.evaluateContractLock({
        manifest: m1,
        baseManifest: circularManifest,
      });
      assert.isFalse(evalCircularBase.accepted);
      assert.strictEqual(
        evalCircularBase.violations[0]?.code,
        "invalid-manifest"
      );
      assert.include(evalCircularBase.violations[0]?.message ?? "", "circular");
      const diffCircularBase = C.diffContractLockManifests({
        base: circularManifest,
        head: m1,
      });
      assert.isFalse(diffCircularBase.accepted);
      assert.strictEqual(
        diffCircularBase.violations[0]?.code,
        "invalid-manifest"
      );
      assert.include(diffCircularBase.violations[0]?.message ?? "", "circular");
      const diffCircularHead = C.diffContractLockManifests({
        base: m1,
        head: circularManifest,
      });
      assert.isFalse(diffCircularHead.accepted);
      assert.strictEqual(
        diffCircularHead.violations[0]?.code,
        "invalid-manifest"
      );
      assert.include(diffCircularHead.violations[0]?.message ?? "", "circular");

      type DeepNode = number | readonly [DeepNode];
      let deepArray: DeepNode = 1;
      for (let i = 0; i < 15_000; i += 1) deepArray = [deepArray];
      const deepManifest = {
        ...m1,
        extra: deepArray,
      } as C.ContractLockManifest;
      const decDeep = C.decodeContractLockManifest(deepManifest);
      assert.isTrue(Result.isFailure(decDeep));
      if (Result.isFailure(decDeep))
        assert.include(decDeep.failure.message, "depth");
      const evalDeep = C.evaluateContractLock({ manifest: deepManifest });
      assert.isFalse(evalDeep.accepted);
      assert.strictEqual(evalDeep.violations[0]?.code, "invalid-manifest");
      assert.include(evalDeep.violations[0]?.message ?? "", "depth");
      const evalDeepBase = C.evaluateContractLock({
        manifest: m1,
        baseManifest: deepManifest,
      });
      assert.isFalse(evalDeepBase.accepted);
      assert.strictEqual(evalDeepBase.violations[0]?.code, "invalid-manifest");
      assert.include(evalDeepBase.violations[0]?.message ?? "", "depth");
      const diffDeepBase = C.diffContractLockManifests({
        base: deepManifest,
        head: m1,
      });
      assert.isFalse(diffDeepBase.accepted);
      assert.strictEqual(diffDeepBase.violations[0]?.code, "invalid-manifest");
      assert.include(diffDeepBase.violations[0]?.message ?? "", "depth");
      const diffDeepHead = C.diffContractLockManifests({
        base: m1,
        head: deepManifest,
      });
      assert.isFalse(diffDeepHead.accepted);
      assert.strictEqual(diffDeepHead.violations[0]?.code, "invalid-manifest");
      assert.include(diffDeepHead.violations[0]?.message ?? "", "depth");
      const decDeepJson = C.decodeContractLockManifestJson(
        `${Str.repeat(15_000)("[")}1${Str.repeat(15_000)("]")}`
      );
      assert.isTrue(Result.isFailure(decDeepJson));
      if (Result.isFailure(decDeepJson))
        assert.include(decDeepJson.failure, "depth");

      const extraSymbol = Symbol("extra");
      const symbolManifest = {
        ...m1,
        [extraSymbol]: 1,
      } as C.ContractLockManifest;
      const symbolEntry: C.GovernanceFileLock = {
        path: "AGENTS.md",
        sha256: agentsSha,
      };
      Object.defineProperty(symbolEntry, extraSymbol, {
        value: 1,
        enumerable: true,
        writable: true,
        configurable: true,
      });
      const symbolEntryManifest: C.ContractLockManifest = {
        ...m1,
        governanceFiles: [symbolEntry],
      };
      for (const candidate of [symbolManifest, symbolEntryManifest]) {
        const decSym = C.decodeContractLockManifest(candidate);
        assert.isTrue(Result.isFailure(decSym));
        if (Result.isFailure(decSym))
          assert.include(decSym.failure.message, "symbol");
        const evalSym = C.evaluateContractLock({ manifest: candidate });
        assert.isFalse(evalSym.accepted);
        assert.strictEqual(evalSym.violations[0]?.code, "invalid-manifest");
        assert.include(evalSym.violations[0]?.message ?? "", "symbol");
        const evalSymBase = C.evaluateContractLock({
          manifest: m1,
          baseManifest: candidate,
        });
        assert.isFalse(evalSymBase.accepted);
        assert.strictEqual(evalSymBase.violations[0]?.code, "invalid-manifest");
        assert.include(evalSymBase.violations[0]?.message ?? "", "symbol");
        const diffSymBase = C.diffContractLockManifests({
          base: candidate,
          head: m1,
        });
        assert.isFalse(diffSymBase.accepted);
        assert.strictEqual(diffSymBase.violations[0]?.code, "invalid-manifest");
        assert.include(diffSymBase.violations[0]?.message ?? "", "symbol");
        const diffSymHead = C.diffContractLockManifests({
          base: m1,
          head: candidate,
        });
        assert.isFalse(diffSymHead.accepted);
        assert.strictEqual(diffSymHead.violations[0]?.code, "invalid-manifest");
        assert.include(diffSymHead.violations[0]?.message ?? "", "symbol");
      }

      const legacyConstructorRule: C.WorkflowContractRule = {
        ...wfRule,
        jobMaxPermissions: Rec.fromEntries([
          ["constructor", { contents: "read" as const }],
        ]),
      };
      const legacyConstructor = yield* Effect.fromResult(
        C.makeContractLockManifest({ workflows: [legacyConstructorRule] })
      );
      const legacyConstructorJson = JSON.stringify(legacyConstructor);
      const decLegacyCtor = C.decodeContractLockManifest(legacyConstructor);
      assert.isTrue(Result.isSuccess(decLegacyCtor));
      const decLegacyCtorJson = C.decodeContractLockManifestJson(
        legacyConstructorJson
      );
      assert.isTrue(Result.isSuccess(decLegacyCtorJson));
      const evalLegacyCtor = C.evaluateContractLock({
        manifest: legacyConstructor,
        workflows: { [wfPath]: wfYaml },
      });
      assert.isTrue(evalLegacyCtor.accepted);
      assert.isUndefined(evalLegacyCtor.checkedGovernanceFiles);
      const evalLegacyCtorJson = C.evaluateContractLockJson(
        JSON.stringify({
          manifest: legacyConstructor,
          workflows: { [wfPath]: wfYaml },
        })
      );
      assert.isTrue(evalLegacyCtorJson.accepted);
      const diffLegacyCtor = C.diffContractLockManifests({
        base: legacyConstructor,
        head: legacyConstructor,
      });
      assert.isTrue(diffLegacyCtor.accepted);

      const emptyGov = yield* Effect.fromResult(
        C.makeContractLockManifest({ workflows: [wfRule], governanceFiles: [] })
      );
      const omittedGov = yield* Effect.fromResult(
        C.makeContractLockManifest({ workflows: [wfRule] })
      );
      assert.notStrictEqual(emptyGov.manifestDigest, omittedGov.manifestDigest);
      assert.deepStrictEqual(
        C.evaluateContractLock({
          manifest: emptyGov,
          workflows: { [wfPath]: wfYaml },
        }).checkedGovernanceFiles,
        []
      );
      assert.isUndefined(
        C.evaluateContractLock({
          manifest: omittedGov,
          workflows: { [wfPath]: wfYaml },
        }).checkedGovernanceFiles
      );
      const emptyGovCtor = {
        ...emptyGov,
        workflows: [legacyConstructorRule],
      };
      assert.isTrue(
        Result.isFailure(C.decodeContractLockManifest(emptyGovCtor))
      );
      const govEntryPollution = {
        ...m1,
        governanceFiles: [
          { path: "AGENTS.md", sha256: agentsSha, constructor: { bad: 1 } },
        ],
      };
      assert.isTrue(
        Result.isFailure(C.decodeContractLockManifest(govEntryPollution))
      );
      const evalGovEntryPollution = C.evaluateContractLock({
        manifest: govEntryPollution,
      });
      assert.isFalse(evalGovEntryPollution.accepted);
      assert.include(
        evalGovEntryPollution.violations[0]?.message ?? "",
        "forbidden"
      );
      const govEntryProtoRes = C.parseStrictJson(
        `{"__proto__":{"polluted":true},"path":"AGENTS.md","sha256":"${agentsSha}"}`
      );
      assert(Result.isSuccess(govEntryProtoRes));
      const protoInGov = {
        ...m1,
        governanceFiles: [govEntryProtoRes.success],
      };
      assert.isTrue(
        Result.isFailure(
          C.decodeContractLockManifestJson(
            `{"schemaVersion":"contract-lock/1","workflows":[],"invariants":[],"governanceFiles":[{"__proto__":{"polluted":true},"path":"AGENTS.md","sha256":"${agentsSha}"}],"manifestDigest":"${m1.manifestDigest}"}`
          )
        )
      );
      assert.isTrue(Result.isFailure(C.decodeContractLockManifest(protoInGov)));
    }),
  30_000
);

it.effect(
  "diffContractLockManifests enforces monotonic preservation of governanceFiles",
  () =>
    Effect.gen(function* () {
      const shaA = C.computeGovernanceSha256("agents v1\n");
      const shaB = C.computeGovernanceSha256("security v1\n");
      const shaC = C.computeGovernanceSha256("agents v2\n");
      const wfRule: C.WorkflowContractRule = {
        id: "ci",
        path: ".github/workflows/ci.yml",
        maxPermissions: { contents: "read" },
        requireExplicitWorkflowPermissions: true,
        requireExplicitJobPermissions: true,
        requiredConcurrencyGroupPatterns: ["github.workflow"],
        requireCancelInProgress: true,
        requirePinnedActionShas: true,
        requiredJobs: ["gate"],
      };
      const baseWithGov = yield* Effect.fromResult(
        C.makeContractLockManifest({
          workflows: [wfRule],
          governanceFiles: [
            { path: "AGENTS.md", sha256: shaA },
            { path: "SECURITY.md", sha256: shaB },
          ],
        })
      );
      const baseNoGov = yield* Effect.fromResult(
        C.makeContractLockManifest({ workflows: [wfRule] })
      );
      const seen = new Set<GovernanceDiffFault>();
      const verdict = yield* checkTape({
        seed: 0x342_d1ff,
        runs: 120,
        gen: (t) => ({
          fault: t.pick(GOVERNANCE_DIFF_FAULTS) ?? "identical",
        }),
        prop: ({ fault }) =>
          Effect.gen(function* () {
            seen.add(fault);
            if (fault === "identical") {
              const res = C.diffContractLockManifests({
                base: baseWithGov,
                head: baseWithGov,
              });
              assert.isTrue(res.accepted);
              return;
            }
            if (fault === "additiveFromOmitted") {
              const res = C.diffContractLockManifests({
                base: baseNoGov,
                head: baseWithGov,
              });
              assert.isTrue(res.accepted);
              return;
            }
            if (fault === "additiveExtraEntry") {
              const head = yield* Effect.fromResult(
                C.makeContractLockManifest({
                  workflows: [wfRule],
                  governanceFiles: [
                    { path: "AGENTS.md", sha256: shaA },
                    { path: "SECURITY.md", sha256: shaB },
                    { path: "skills/proofseam/SKILL.md", sha256: shaC },
                  ],
                })
              );
              const res = C.diffContractLockManifests({
                base: baseWithGov,
                head,
              });
              assert.isTrue(res.accepted);
              return;
            }
            if (fault === "removedEntry") {
              const head = yield* Effect.fromResult(
                C.makeContractLockManifest({
                  workflows: [wfRule],
                  governanceFiles: [{ path: "AGENTS.md", sha256: shaA }],
                })
              );
              const res = C.diffContractLockManifests({
                base: baseWithGov,
                head,
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) =>
                    v.code === "governance-lock-deleted" &&
                    v.target === "SECURITY.md"
                )
              );
              return;
            }
            if (fault === "removedAllEntries") {
              const res = C.diffContractLockManifests({
                base: baseWithGov,
                head: baseNoGov,
              });
              assert.isFalse(res.accepted);
              assert.strictEqual(res.violations.length, 2);
              assert.isTrue(
                Arr.every(
                  res.violations,
                  (v) => v.code === "governance-lock-deleted"
                )
              );
              return;
            }
            if (fault === "changedDigest") {
              const head = yield* Effect.fromResult(
                C.makeContractLockManifest({
                  workflows: [wfRule],
                  governanceFiles: [
                    { path: "AGENTS.md", sha256: shaC },
                    { path: "SECURITY.md", sha256: shaB },
                  ],
                })
              );
              const res = C.diffContractLockManifests({
                base: baseWithGov,
                head,
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) =>
                    v.code === "governance-lock-weakened" &&
                    v.target === "AGENTS.md"
                )
              );
              return;
            }
            if (fault === "duplicateInBase" || fault === "duplicateInHead") {
              const dup = {
                ...baseWithGov,
                governanceFiles: [
                  { path: "AGENTS.md", sha256: shaA },
                  { path: "AGENTS.md", sha256: shaC },
                ],
              };
              const res = C.diffContractLockManifests({
                base: fault === "duplicateInBase" ? dup : baseWithGov,
                head: fault === "duplicateInHead" ? dup : baseWithGov,
              });
              assert.isFalse(res.accepted);
              assert.strictEqual(
                res.violations[0]?.code,
                "duplicate-governance-path"
              );
              return;
            }
            const bad = {
              ...baseWithGov,
              constructor: { polluted: true },
            } as C.ContractLockManifest;
            const res = C.diffContractLockManifests({
              base: fault === "forbiddenInBase" ? bad : baseWithGov,
              head: fault === "forbiddenInHead" ? bad : baseWithGov,
            });
            assert.isFalse(res.accepted);
            assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...GOVERNANCE_DIFF_FAULTS]);
    }),
  30_000
);
