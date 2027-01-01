import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import {
  digestOf,
  Sha256Digest as H,
  Nat,
  WellFormedString as NE,
  Pos,
} from "../text.ts";
import { PIN_VIOLATION_CODES, type StepSelector } from "../workflow-pins.ts";
import {
  confinedPath,
  CONTRACT_LOCK_SCHEMA_VERSION,
  isJsonObj,
} from "./graph-limits.ts";

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, Record: R } = S;

export const ContractRepoPath = NE.check(
  S.makeFilter((p: string) => confinedPath(p) || "path escapes repo root")
);

export const GITHUB_PERMISSION_LEVELS = ["none", "read", "write"] as const;
export const PermissionLevel = Lit(GITHUB_PERMISSION_LEVELS);
export type PermissionLevel = typeof PermissionLevel.Type;

export const GITHUB_PERMISSION_SCOPES = [
  "actions",
  "attestations",
  "checks",
  "contents",
  "deployments",
  "discussions",
  "id-token",
  "issues",
  "models",
  "packages",
  "pages",
  "pull-requests",
  "repository-projects",
  "security-events",
  "statuses",
] as const;

export const PERM_RANK: Readonly<Record<PermissionLevel, number>> = {
  none: 0,
  read: 1,
  write: 2,
};

export const permRank = (lvl: PermissionLevel | undefined): number =>
  lvl === undefined ? 0 : PERM_RANK[lvl];

const SCOPE_NAME_RE = /^[a-z][a-z0-9-]*$/u;
const PermissionScopeKey = NE.check(S.isPattern(SCOPE_NAME_RE));
export const PermissionMap = R(PermissionScopeKey, PermissionLevel);
export type PermissionMap = typeof PermissionMap.Type;

export const InvariantCategory = Lit([
  "boundary",
  "security",
  "conservation",
  "workflow",
  "protocol",
]);
export type InvariantCategory = typeof InvariantCategory.Type;

export const WorkflowGateStepRule = St({
  job: NE,
  stepName: Opt(NE),
  runIncludes: Opt(NE),
  usesPrefix: Opt(NE),
}).check(
  S.makeFilter(
    (r) =>
      r.stepName !== undefined ||
      r.runIncludes !== undefined ||
      r.usesPrefix !== undefined ||
      "workflow gate step rule requires stepName, runIncludes, or usesPrefix"
  )
);
export type WorkflowGateStepRule = typeof WorkflowGateStepRule.Type;

export const LockedInvariantEntry = St({
  id: NE,
  category: InvariantCategory,
  oracleDigest: H,
  sourcePath: ContractRepoPath,
  minAssertions: Pos,
  description: NE,
});
export type LockedInvariantEntry = typeof LockedInvariantEntry.Type;

export const byEntryKey = Order.mapInput(
  Order.String,
  (e: readonly [string, unknown]) => e[0]
);

export const canonicalPermissionMap = (
  m: PermissionMap
): ReadonlyArray<S.Json> =>
  Arr.map(Arr.sort(Rec.toEntries(m), byEntryKey), ([k, v]) => [k, v]);

export const canonicalGateStep = (
  s: WorkflowGateStepRule
): ReadonlyArray<S.Json> => [
  s.job,
  s.stepName ?? null,
  s.runIncludes ?? null,
  s.usesPrefix ?? null,
];

export const gateStepKey = (s: WorkflowGateStepRule): string =>
  canonicalJson(canonicalGateStep(s));

export const computeInvariantOracleDigest = (input: {
  readonly id: string;
  readonly category: InvariantCategory;
  readonly oracleText: string;
}): H =>
  digestOf("contract-lock-oracle/1", [
    input.id,
    input.category,
    input.oracleText,
  ]);

export const ObservedInvariant = St({
  id: NE,
  category: Opt(InvariantCategory),
  oracleDigest: H,
  sourcePath: Opt(ContractRepoPath),
  assertions: Opt(Nat),
  passed: B,
});
export type ObservedInvariant = typeof ObservedInvariant.Type;

export const ContractLockViolationCode = Lit([
  "invalid-manifest",
  "workflow-missing",
  "workflow-parse-error",
  "missing-workflow-permissions",
  "missing-job-permissions",
  "invalid-permissions",
  "permission-escalation",
  "missing-concurrency",
  "concurrency-group-mismatch",
  "cancel-in-progress-mismatch",
  "unpinned-action-sha",
  "missing-required-job",
  "missing-required-gate",
  "missing-ordered-step",
  "duplicate-ordered-step",
  "step-order-violation",
  "locked-invariant-missing",
  "locked-invariant-failed",
  "locked-invariant-oracle-mismatch",
  "locked-invariant-weakened",
  "duplicate-observed-invariant",
  "workflow-lock-deleted",
  "workflow-lock-weakened",
  "invariant-lock-deleted",
  "invariant-lock-weakened",
  "governance-file-missing",
  "governance-digest-drift",
  "governance-lock-deleted",
  "governance-lock-weakened",
  "governance-symlink-escape",
  "governance-file-unreadable",
  "governance-file-oversized",
  "duplicate-governance-path",
  ...PIN_VIOLATION_CODES,
]);
export type ContractLockViolationCode = typeof ContractLockViolationCode.Type;

export const ContractLockFinding = St({
  code: ContractLockViolationCode,
  target: NE,
  detail: Opt(NE),
  message: NE,
});
export type ContractLockFinding = typeof ContractLockFinding.Type;

export const ContractLockVerdict = St({
  schemaVersion: L(CONTRACT_LOCK_SCHEMA_VERSION),
  accepted: B,
  manifestDigest: Opt(H),
  baseManifestDigest: Opt(H),
  checkedWorkflows: A(NE),
  checkedInvariants: A(NE),
  checkedGovernanceFiles: Opt(A(NE)),
  violations: A(ContractLockFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ContractLockVerdict = typeof ContractLockVerdict.Type;

export const findingOrder: Order.Order<ContractLockFinding> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String, Order.String]),
  (f: ContractLockFinding) =>
    [f.target, f.code, f.detail ?? "", f.message] as const
);

export const buildContractVerdict = (input: {
  readonly manifestDigest?: H | undefined;
  readonly baseManifestDigest?: H | undefined;
  readonly checkedWorkflows: ReadonlyArray<string>;
  readonly checkedInvariants: ReadonlyArray<string>;
  readonly checkedGovernanceFiles?: ReadonlyArray<string> | undefined;
  readonly violations: ReadonlyArray<ContractLockFinding>;
}): ContractLockVerdict => {
  const checkedWorkflows = Arr.dedupe(
    Arr.sort(input.checkedWorkflows, Order.String)
  );
  const checkedInvariants = Arr.dedupe(
    Arr.sort(input.checkedInvariants, Order.String)
  );
  const checkedGovernanceFiles =
    input.checkedGovernanceFiles === undefined
      ? undefined
      : Arr.dedupe(Arr.sort(input.checkedGovernanceFiles, Order.String));
  const violations = Arr.dedupeWith(
    Arr.sort(input.violations, findingOrder),
    (a: ContractLockFinding, b: ContractLockFinding) =>
      a.code === b.code &&
      a.target === b.target &&
      a.detail === b.detail &&
      a.message === b.message
  );
  const accepted = violations.length === 0;
  const verdictDigest = digestOf("contract-lock-verdict/1", [
    CONTRACT_LOCK_SCHEMA_VERSION,
    accepted,
    input.manifestDigest ?? null,
    input.baseManifestDigest ?? null,
    checkedWorkflows,
    checkedInvariants,
    Arr.map(violations, (v) => [v.code, v.target, v.detail ?? "", v.message]),
    ...(checkedGovernanceFiles === undefined ? [] : [checkedGovernanceFiles]),
  ]);
  return {
    schemaVersion: CONTRACT_LOCK_SCHEMA_VERSION,
    accepted,
    ...(input.manifestDigest === undefined
      ? {}
      : { manifestDigest: input.manifestDigest }),
    ...(input.baseManifestDigest === undefined
      ? {}
      : { baseManifestDigest: input.baseManifestDigest }),
    checkedWorkflows,
    checkedInvariants,
    ...(checkedGovernanceFiles === undefined ? {} : { checkedGovernanceFiles }),
    violations,
    verdictDigest,
  };
};

const matchesStep = (step: unknown, sel: StepSelector): boolean => {
  if (!isJsonObj(step)) return false;
  if (sel.stepName !== undefined && step["name"] !== sel.stepName) return false;
  if (sel.runIncludes !== undefined) {
    const run = step["run"];
    if (typeof run !== "string" || !Str.includes(sel.runIncludes)(run))
      return false;
  }
  if (sel.usesPrefix !== undefined) {
    const uses = step["uses"];
    if (typeof uses !== "string" || !Str.startsWith(sel.usesPrefix)(uses))
      return false;
  }
  return true;
};

export const stepMatches = (input: {
  readonly step: unknown;
  readonly selector: StepSelector;
}): boolean => matchesStep(input.step, input.selector);

export const describeSelector = (s: StepSelector): string =>
  Arr.join(
    [
      ...(s.stepName === undefined ? [] : [`name '${s.stepName}'`]),
      ...(s.runIncludes === undefined ? [] : [`run '${s.runIncludes}'`]),
      ...(s.usesPrefix === undefined ? [] : [`uses '${s.usesPrefix}'`]),
    ],
    " and "
  );

export const canonicalSelector = (s: StepSelector): ReadonlyArray<S.Json> => [
  s.stepName ?? null,
  s.runIncludes ?? null,
  s.usesPrefix ?? null,
];

export const selectorKey = (s: StepSelector): string =>
  canonicalJson(canonicalSelector(s));

export const schemaOps = { matchesStep };
