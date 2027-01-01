import * as C from "@proofseam/core/contract";
import * as Result from "effect/Result";

export const SHA_CHECKOUT = "11d5960a326750d5838078e36cf38b85af677262";
export const SHA_SETUP = "cab1ab9eaff52d4857875f4f2c016e36af8f2c76";

export const makeValidWorkflowYaml = (jobName: string) => `name: ci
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

export const makeManifest = (input: {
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

export const EVAL_FAULTS = [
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

export type EvalFault = (typeof EVAL_FAULTS)[number];

export const EXPECTED_EVAL_CODE: Readonly<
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

export const GOVERNANCE_EVAL_FAULTS = [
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
export type GovernanceEvalFault = (typeof GOVERNANCE_EVAL_FAULTS)[number];

export interface GovernanceEvalContext {
  readonly agentsText: string;
  readonly secText: string;
  readonly agentsSha: C.Sha256Digest;
  readonly secSha: C.Sha256Digest;
  readonly driftedSha: C.Sha256Digest;
  readonly wfPath: string;
  readonly wfYaml: string;
  readonly wfRule: C.WorkflowContractRule;
  readonly baseManifest: C.ContractLockManifest;
  readonly m1: C.ContractLockManifest;
}
