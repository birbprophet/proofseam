import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  strict,
  strictlySortedStrings,
} from "./text.ts";
import {
  canonicalPins,
  checkWorkflowPins,
  loosenedPins,
  type LockedStep,
  PIN_VIOLATION_CODES,
  type StepSelector,
  WorkflowPins,
} from "./workflow-pins.ts";
import { parseWorkflowYaml } from "./workflow-yaml.ts";

export const CONTRACT_LOCK_SCHEMA_VERSION = "contract-lock/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, Union: U, Record: R } = S;
const { keysSorted, sortBy, uniqueBy } = kit;

const confinedPath = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !Arr.contains(Str.split("/")(p), "..");

const ContractRepoPath = NE.check(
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

const PERM_RANK: Readonly<Record<PermissionLevel, number>> = {
  none: 0,
  read: 1,
  write: 2,
};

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

export const WorkflowStepSelector = St({
  stepName: Opt(NE),
  runIncludes: Opt(NE),
  usesPrefix: Opt(NE),
}).check(
  S.makeFilter(
    (s) =>
      s.stepName !== undefined ||
      s.runIncludes !== undefined ||
      s.usesPrefix !== undefined ||
      "workflow step selector requires stepName, runIncludes, or usesPrefix"
  )
);
export type WorkflowStepSelector = typeof WorkflowStepSelector.Type;

const canonicalSelector = (s: WorkflowStepSelector): ReadonlyArray<S.Json> => [
  s.stepName ?? null,
  s.runIncludes ?? null,
  s.usesPrefix ?? null,
];

const selectorKey = (s: WorkflowStepSelector): string =>
  canonicalJson(canonicalSelector(s));

export const WorkflowStepOrderRule = St({
  job: NE,
  sequence: A(WorkflowStepSelector),
}).check(
  S.makeFilter((r) => {
    if (r.sequence.length < 2)
      return "step order sequence requires at least two steps";
    if (!uniqueBy(r.sequence, selectorKey))
      return "step order sequence repeats a step selector";
    return undefined;
  })
);
export type WorkflowStepOrderRule = typeof WorkflowStepOrderRule.Type;

export const WorkflowContractRule = St({
  id: NE,
  path: ContractRepoPath,
  maxPermissions: PermissionMap,
  jobMaxPermissions: Opt(R(NE, PermissionMap)),
  requireExplicitWorkflowPermissions: B,
  requireExplicitJobPermissions: B,
  requiredConcurrencyGroupPatterns: A(NE),
  requireCancelInProgress: Opt(U([B, NE])),
  requirePinnedActionShas: B,
  allowedLocalActions: Opt(B),
  requiredJobs: A(NE),
  requiredGateSteps: Opt(A(WorkflowGateStepRule)),
  requiredStepOrder: Opt(S.NonEmptyArray(WorkflowStepOrderRule)),
  pins: Opt(WorkflowPins),
}).check(
  S.makeFilter((w) => {
    if (!strictlySortedStrings(w.requiredJobs))
      return "requiredJobs must be strictly sorted and unique";
    if (!strictlySortedStrings(w.requiredConcurrencyGroupPatterns))
      return "requiredConcurrencyGroupPatterns must be strictly sorted and unique";
    return undefined;
  })
);
export type WorkflowContractRule = typeof WorkflowContractRule.Type;

export const LockedInvariantEntry = St({
  id: NE,
  category: InvariantCategory,
  oracleDigest: H,
  sourcePath: ContractRepoPath,
  minAssertions: Pos,
  description: NE,
});
export type LockedInvariantEntry = typeof LockedInvariantEntry.Type;

export const lockedStepsOf = (
  w: WorkflowContractRule
): ReadonlyArray<LockedStep> => [
  ...(w.requiredGateSteps ?? []),
  ...Arr.flatMap(w.requiredStepOrder ?? [], ({ job, sequence }) =>
    Arr.map(sequence, (selector) => ({ job, ...selector }))
  ),
];

export const lockedJobsOf = (w: WorkflowContractRule): ReadonlyArray<string> =>
  Arr.dedupe([
    ...w.requiredJobs,
    ...Arr.map(lockedStepsOf(w), (step) => step.job),
    ...Arr.map(w.pins?.jobs ?? [], (pin) => pin.job),
    ...Arr.map(w.pins?.steps ?? [], (pin) => pin.job),
  ]);

const delegatedConditions = (
  rule: WorkflowContractRule,
  invariants: ReadonlyArray<LockedInvariantEntry>
): ReadonlySet<string> => {
  const jobs = lockedJobsOf(rule);
  return new Set(
    Arr.filter(
      Arr.map(
        Arr.filter(
          invariants,
          (i) => i.category === "workflow" && i.sourcePath === rule.path
        ),
        (i) => i.id
      ),
      (id) =>
        Arr.some(
          jobs,
          (job) => id === `job:${job}` || Str.startsWith(`step:${job}/`)(id)
        )
    )
  );
};

const byEntryKey = Order.mapInput(
  Order.String,
  (e: readonly [string, unknown]) => e[0]
);

const canonicalPermissionMap = (m: PermissionMap): ReadonlyArray<S.Json> =>
  Arr.map(Arr.sort(Rec.toEntries(m), byEntryKey), ([k, v]) => [k, v]);

const canonicalGateStep = (s: WorkflowGateStepRule): ReadonlyArray<S.Json> => [
  s.job,
  s.stepName ?? null,
  s.runIncludes ?? null,
  s.usesPrefix ?? null,
];

const gateStepKey = (s: WorkflowGateStepRule): string =>
  canonicalJson(canonicalGateStep(s));

const canonicalStepOrder = (
  r: WorkflowStepOrderRule
): ReadonlyArray<S.Json> => [r.job, Arr.map(r.sequence, canonicalSelector)];

const stepOrderKey = (r: WorkflowStepOrderRule): string =>
  canonicalJson(canonicalStepOrder(r));

const canonicalWorkflowRule = (
  w: WorkflowContractRule
): ReadonlyArray<S.Json> => [
  w.id,
  w.path,
  canonicalPermissionMap(w.maxPermissions),
  w.jobMaxPermissions === undefined
    ? null
    : Arr.map(
        Arr.sort(Rec.toEntries(w.jobMaxPermissions), byEntryKey),
        ([job, perms]) => [job, canonicalPermissionMap(perms)]
      ),
  w.requireExplicitWorkflowPermissions,
  w.requireExplicitJobPermissions,
  [...w.requiredConcurrencyGroupPatterns],
  w.requireCancelInProgress ?? null,
  w.requirePinnedActionShas,
  w.allowedLocalActions ?? true,
  [...w.requiredJobs],
  Arr.map(sortBy(w.requiredGateSteps ?? [], gateStepKey), canonicalGateStep),
  ...(w.requiredStepOrder === undefined
    ? []
    : [Arr.map(sortBy(w.requiredStepOrder, stepOrderKey), canonicalStepOrder)]),
  ...(w.pins === undefined ? [] : [canonicalPins(w.pins)]),
];

export const computeContractLockDigest = (input: {
  readonly schemaVersion: typeof CONTRACT_LOCK_SCHEMA_VERSION;
  readonly workflows: ReadonlyArray<WorkflowContractRule>;
  readonly invariants: ReadonlyArray<LockedInvariantEntry>;
}): H =>
  digestOf("contract-lock/1", [
    input.schemaVersion,
    Arr.map(input.workflows, canonicalWorkflowRule),
    Arr.map(input.invariants, (inv) => [
      inv.id,
      inv.category,
      inv.oracleDigest,
      inv.sourcePath,
      inv.minAssertions,
      inv.description,
    ]),
  ]);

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

export const ContractLockManifest = St({
  schemaVersion: L(CONTRACT_LOCK_SCHEMA_VERSION),
  workflows: A(WorkflowContractRule),
  invariants: A(LockedInvariantEntry),
  manifestDigest: H,
}).check(
  S.makeFilter((m) => {
    if (m.workflows.length === 0 && m.invariants.length === 0)
      return "contract lock manifest must lock at least one workflow or invariant";
    if (!keysSorted(m.workflows, (w) => w.id))
      return "workflow rules must be strictly sorted and unique by id";
    if (!keysSorted(m.invariants, (i) => i.id))
      return "locked invariants must be strictly sorted and unique by id";
    const expected = computeContractLockDigest(m);
    if (m.manifestDigest !== expected) return "manifest digest mismatch";
    return undefined;
  })
);
export type ContractLockManifest = typeof ContractLockManifest.Type;

export const makeContractLockManifest = (input: {
  readonly workflows?: ReadonlyArray<
    Omit<
      WorkflowContractRule,
      "requiredJobs" | "requiredConcurrencyGroupPatterns"
    > & {
      readonly requiredJobs?: ReadonlyArray<string>;
      readonly requiredConcurrencyGroupPatterns?: ReadonlyArray<string>;
    }
  >;
  readonly invariants?: ReadonlyArray<LockedInvariantEntry>;
}): Result.Result<ContractLockManifest, S.SchemaError> => {
  const workflows: Array<WorkflowContractRule> = sortBy(
    Arr.map(input.workflows ?? [], (w) => ({
      ...w,
      requiredJobs: Arr.dedupe(Arr.sort(w.requiredJobs ?? [], Order.String)),
      requiredConcurrencyGroupPatterns: Arr.dedupe(
        Arr.sort(w.requiredConcurrencyGroupPatterns ?? [], Order.String)
      ),
      ...(w.requiredGateSteps === undefined
        ? {}
        : { requiredGateSteps: sortBy(w.requiredGateSteps, gateStepKey) }),
    })),
    (w) => w.id
  );
  const invariants = sortBy(input.invariants ?? [], (i) => i.id);
  const body = {
    schemaVersion: CONTRACT_LOCK_SCHEMA_VERSION,
    workflows,
    invariants,
  };
  return S.decodeResult(ContractLockManifest)(
    { ...body, manifestDigest: computeContractLockDigest(body) },
    strict
  );
};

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

export const ContractLockGateInput = St({
  schemaVersion: Opt(L(CONTRACT_LOCK_SCHEMA_VERSION)),
  manifest: ContractLockManifest,
  baseManifest: Opt(ContractLockManifest),
  workflows: Opt(R(ContractRepoPath, S.String)),
  localFiles: Opt(R(ContractRepoPath, S.String)),
  sourcePaths: Opt(A(ContractRepoPath)),
  observedInvariants: Opt(A(ObservedInvariant)),
});
export type ContractLockGateInput = typeof ContractLockGateInput.Type;

const findingOrder: Order.Order<ContractLockFinding> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String, Order.String]),
  (f: ContractLockFinding) =>
    [f.target, f.code, f.detail ?? "", f.message] as const
);

const buildContractVerdict = (input: {
  readonly manifestDigest?: H | undefined;
  readonly baseManifestDigest?: H | undefined;
  readonly checkedWorkflows: ReadonlyArray<string>;
  readonly checkedInvariants: ReadonlyArray<string>;
  readonly violations: ReadonlyArray<ContractLockFinding>;
}): ContractLockVerdict => {
  const checkedWorkflows = Arr.dedupe(
    Arr.sort(input.checkedWorkflows, Order.String)
  );
  const checkedInvariants = Arr.dedupe(
    Arr.sort(input.checkedInvariants, Order.String)
  );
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
    violations,
    verdictDigest,
  };
};

const isJsonObj = (v: unknown): v is S.JsonObject =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const objKeys = (v: S.JsonObject): ReadonlyArray<string> =>
  Arr.map(Rec.toEntries(v), ([k]) => k);
const hasOwn = (v: S.JsonObject, key: string): boolean =>
  Arr.contains(objKeys(v), key);

const jsonText = (v: S.Json | undefined): string =>
  v === undefined ? "undefined" : canonicalJson(v);

const matchGlob = (pattern: string, text: string): boolean => {
  if (!Str.includes("*")(pattern)) return Str.includes(pattern)(text);
  let pIdx = 0;
  let tIdx = 0;
  let starIdx = -1;
  let matchIdx = 0;
  while (tIdx < text.length) {
    if (pIdx < pattern.length && pattern[pIdx] === text[tIdx]) {
      pIdx += 1;
      tIdx += 1;
    } else if (pIdx < pattern.length && pattern[pIdx] === "*") {
      starIdx = pIdx;
      matchIdx = tIdx;
      pIdx += 1;
    } else if (starIdx !== -1) {
      pIdx = starIdx + 1;
      matchIdx += 1;
      tIdx = matchIdx;
    } else {
      return false;
    }
  }
  while (pIdx < pattern.length && pattern[pIdx] === "*") pIdx += 1;
  return pIdx === pattern.length;
};

const PINNED_ACTION_RE =
  /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_./-]+)?@[0-9a-f]{40}$/u;
const PINNED_DOCKER_RE = /^docker:\/\/[^\s@]+@sha256:[0-9a-f]{64}$/u;

const isPinnedUsesRef = (
  uses: string,
  allowedLocalActions: boolean
): boolean => {
  const trimmed = Str.trim(uses);
  if (trimmed === "" || Str.includes("${{")(trimmed)) return false;
  if (Str.startsWith("./")(trimmed)) {
    return (
      allowedLocalActions &&
      !Str.includes("..")(trimmed) &&
      !Str.includes("\\")(trimmed)
    );
  }
  if (Str.startsWith("docker://")(trimmed)) {
    return PINNED_DOCKER_RE.test(trimmed);
  }
  return PINNED_ACTION_RE.test(trimmed);
};

const permRank = (lvl: PermissionLevel | undefined): number =>
  lvl === undefined ? 0 : PERM_RANK[lvl];

const checkPermissionsObject = (input: {
  readonly raw: S.Json | undefined;
  readonly hasKey: boolean;
  readonly requireExplicit: boolean;
  readonly upperBound: PermissionMap;
  readonly target: string;
  readonly scopeLabel: string;
  readonly missingCode:
    | "missing-workflow-permissions"
    | "missing-job-permissions";
  readonly violations: Array<ContractLockFinding>;
}): void => {
  if (!input.hasKey || input.raw === undefined || input.raw === null) {
    if (input.requireExplicit) {
      input.violations.push({
        code: input.missingCode,
        target: input.target,
        detail: input.scopeLabel,
        message: `${input.scopeLabel} missing explicit permissions declaration`,
      });
    }
    return;
  }
  if (typeof input.raw === "string") {
    if (input.raw === "write-all") {
      for (const scope of GITHUB_PERMISSION_SCOPES) {
        if (permRank(input.upperBound[scope]) < PERM_RANK.write) {
          input.violations.push({
            code: "permission-escalation",
            target: input.target,
            detail: `${input.scopeLabel}:${scope}`,
            message: `${input.scopeLabel} uses write-all exceeding maxPermissions[${scope}]=${input.upperBound[scope] ?? "none"}`,
          });
          return;
        }
      }
      return;
    }
    if (input.raw === "read-all") {
      for (const scope of GITHUB_PERMISSION_SCOPES) {
        if (permRank(input.upperBound[scope]) < PERM_RANK.read) {
          input.violations.push({
            code: "permission-escalation",
            target: input.target,
            detail: `${input.scopeLabel}:${scope}`,
            message: `${input.scopeLabel} uses read-all exceeding maxPermissions[${scope}]=${input.upperBound[scope] ?? "none"}`,
          });
          return;
        }
      }
      return;
    }
    input.violations.push({
      code: "invalid-permissions",
      target: input.target,
      detail: input.scopeLabel,
      message: `${input.scopeLabel} has invalid permissions shorthand: ${input.raw}`,
    });
    return;
  }
  if (!isJsonObj(input.raw)) {
    input.violations.push({
      code: "invalid-permissions",
      target: input.target,
      detail: input.scopeLabel,
      message: `${input.scopeLabel} permissions must be a mapping`,
    });
    return;
  }
  for (const [scope, level] of Rec.toEntries(input.raw)) {
    if (typeof level !== "string" || !S.is(PermissionLevel)(level)) {
      input.violations.push({
        code: "invalid-permissions",
        target: input.target,
        detail: `${input.scopeLabel}:${scope}`,
        message: `${input.scopeLabel} permission ${scope} has invalid level ${jsonText(level)}`,
      });
      continue;
    }
    const maxLevel = input.upperBound[scope] ?? "none";
    if (permRank(level) > permRank(maxLevel)) {
      input.violations.push({
        code: "permission-escalation",
        target: input.target,
        detail: `${input.scopeLabel}:${scope}`,
        message: `${input.scopeLabel} grants ${scope}: ${level}, exceeding upper bound ${maxLevel}`,
      });
    }
  }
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

const describeSelector = (s: WorkflowStepSelector): string =>
  Arr.join(
    [
      ...(s.stepName === undefined ? [] : [`name '${s.stepName}'`]),
      ...(s.runIncludes === undefined ? [] : [`run '${s.runIncludes}'`]),
      ...(s.usesPrefix === undefined ? [] : [`uses '${s.usesPrefix}'`]),
    ],
    " and "
  );

const checkStepOrder = (input: {
  readonly order: WorkflowStepOrderRule;
  readonly jobs: S.JsonObject;
  readonly target: string;
  readonly path: string;
  readonly violations: Array<ContractLockFinding>;
}): void => {
  const { order, jobs, target, violations } = input;
  const where = `Workflow ${input.path} job '${order.job}'`;
  const jobVal = hasOwn(jobs, order.job) ? jobs[order.job] : undefined;
  const steps = isJsonObj(jobVal) ? jobVal["steps"] : undefined;
  const listed = Arr.isArray(steps) ? steps : [];
  let previous: { readonly index: number; readonly label: string } | undefined;
  for (const selector of order.sequence) {
    const label = describeSelector(selector);
    const hits: Array<number> = [];
    for (const [index, step] of listed.entries())
      if (matchesStep(step, selector)) hits.push(index);
    const index = hits[0];
    if (index === undefined) {
      violations.push({
        code: "missing-ordered-step",
        target,
        detail: `${order.job}: ${label}`,
        message: `${where} has no step matching ${label}`,
      });
      continue;
    }
    if (hits.length > 1) {
      violations.push({
        code: "duplicate-ordered-step",
        target,
        detail: `${order.job}: ${label}`,
        message: `${where} has ${String(hits.length)} steps matching ${label}, expected exactly one`,
      });
      continue;
    }
    if (previous !== undefined && index <= previous.index) {
      violations.push({
        code: "step-order-violation",
        target,
        detail: `${order.job}: ${label}`,
        message: `${where} step ${String(index)} matching ${label} must come after step ${String(previous.index)} matching ${previous.label}`,
      });
    }
    previous = { index, label };
  }
};

const evaluateWorkflowRule = (input: {
  readonly rule: WorkflowContractRule;
  readonly rawYaml: string | undefined;
  readonly localFiles: Rec.ReadonlyRecord<string, string>;
  readonly delegated: ReadonlySet<string>;
  readonly violations: Array<ContractLockFinding>;
}): void => {
  const { rule, rawYaml, violations } = input;
  const target = `${rule.id}:${rule.path}`;
  if (rawYaml === undefined) {
    violations.push({
      code: "workflow-missing",
      target,
      message: `Locked workflow file missing: ${rule.path}`,
    });
    return;
  }
  const parsed = parseWorkflowYaml(rawYaml);
  if (Result.isFailure(parsed)) {
    violations.push({
      code: "workflow-parse-error",
      target,
      detail: parsed.failure.code,
      message: `Failed to parse workflow ${rule.path} at line ${String(parsed.failure.line)}: ${parsed.failure.message}`,
    });
    return;
  }
  const doc = parsed.success;
  if (!isJsonObj(doc)) {
    violations.push({
      code: "workflow-parse-error",
      target,
      message: `Workflow ${rule.path} root must be a YAML mapping`,
    });
    return;
  }

  checkPermissionsObject({
    raw: doc["permissions"],
    hasKey: hasOwn(doc, "permissions"),
    requireExplicit: rule.requireExplicitWorkflowPermissions,
    upperBound: rule.maxPermissions,
    target,
    scopeLabel: "workflow",
    missingCode: "missing-workflow-permissions",
    violations,
  });

  const concurrency = doc["concurrency"];
  if (
    rule.requiredConcurrencyGroupPatterns.length > 0 ||
    rule.requireCancelInProgress !== undefined
  ) {
    if (concurrency === undefined || concurrency === null) {
      violations.push({
        code: "missing-concurrency",
        target,
        message: `Workflow ${rule.path} missing required concurrency block`,
      });
    } else {
      let groupVal: S.Json | undefined;
      if (typeof concurrency === "string") groupVal = concurrency;
      else if (isJsonObj(concurrency)) groupVal = concurrency["group"];
      if (typeof groupVal !== "string" || Str.trim(groupVal) === "") {
        violations.push({
          code: "missing-concurrency",
          target,
          message: `Workflow ${rule.path} missing concurrency.group string`,
        });
      } else {
        for (const pat of rule.requiredConcurrencyGroupPatterns) {
          if (!matchGlob(pat, groupVal)) {
            violations.push({
              code: "concurrency-group-mismatch",
              target,
              detail: pat,
              message: `Workflow ${rule.path} concurrency.group '${groupVal}' does not satisfy required pattern '${pat}'`,
            });
          }
        }
      }
      if (rule.requireCancelInProgress !== undefined) {
        const actualCancel = isJsonObj(concurrency)
          ? concurrency["cancel-in-progress"]
          : undefined;
        if (actualCancel !== rule.requireCancelInProgress) {
          violations.push({
            code: "cancel-in-progress-mismatch",
            target,
            message: `Workflow ${rule.path} concurrency.cancel-in-progress expected ${String(rule.requireCancelInProgress)}, got ${jsonText(actualCancel)}`,
          });
        }
      }
    }
  }

  const jobs = doc["jobs"];
  if (!isJsonObj(jobs) || objKeys(jobs).length === 0) {
    violations.push({
      code: "missing-required-job",
      target,
      message: `Workflow ${rule.path} defines no jobs`,
    });
    return;
  }

  for (const reqJob of rule.requiredJobs) {
    if (!hasOwn(jobs, reqJob)) {
      violations.push({
        code: "missing-required-job",
        target,
        detail: reqJob,
        message: `Workflow ${rule.path} missing required job '${reqJob}'`,
      });
    }
  }

  const allowLocal = rule.allowedLocalActions ?? true;
  for (const [jobId, jobVal] of Rec.toEntries(jobs)) {
    if (!isJsonObj(jobVal)) {
      violations.push({
        code: "workflow-parse-error",
        target,
        detail: jobId,
        message: `Workflow ${rule.path} job '${jobId}' must be a mapping`,
      });
      continue;
    }
    const jobBound = rule.jobMaxPermissions?.[jobId] ?? rule.maxPermissions;
    const effectivePermissions = rule.requireExplicitJobPermissions
      ? jobVal["permissions"]
      : (jobVal["permissions"] ?? doc["permissions"]);
    checkPermissionsObject({
      raw: effectivePermissions,
      hasKey: effectivePermissions !== undefined,
      requireExplicit: true,
      upperBound: jobBound,
      target,
      scopeLabel: `job.${jobId}`,
      missingCode: "missing-job-permissions",
      violations,
    });

    if (rule.requirePinnedActionShas) {
      const jobUses = jobVal["uses"];
      if (jobUses !== undefined && jobUses !== null) {
        if (
          typeof jobUses !== "string" ||
          !isPinnedUsesRef(jobUses, allowLocal)
        ) {
          violations.push({
            code: "unpinned-action-sha",
            target,
            detail: `job.${jobId}`,
            message: `Workflow ${rule.path} job '${jobId}' uses unpinned ref: ${jsonText(jobUses)}`,
          });
        }
      }
      const steps = jobVal["steps"];
      if (Arr.isArray(steps)) {
        for (let idx = 0; idx < steps.length; idx += 1) {
          const step = steps[idx];
          if (!isJsonObj(step)) continue;
          const uses = step["uses"];
          if (uses === undefined || uses === null) continue;
          if (typeof uses !== "string" || !isPinnedUsesRef(uses, allowLocal)) {
            violations.push({
              code: "unpinned-action-sha",
              target,
              detail: `job.${jobId}.steps[${String(idx)}]`,
              message: `Workflow ${rule.path} job '${jobId}' step ${String(idx)} uses unpinned action: ${jsonText(uses)}`,
            });
          }
        }
      }
    }
  }

  for (const gate of rule.requiredGateSteps ?? []) {
    const jobVal = jobs[gate.job];
    if (!isJsonObj(jobVal)) {
      violations.push({
        code: "missing-required-gate",
        target,
        detail: gate.job,
        message: `Workflow ${rule.path} missing job '${gate.job}' for required gate step`,
      });
      continue;
    }
    const steps = jobVal["steps"];
    const matched =
      Arr.isArray(steps) && Arr.some(steps, (step) => matchesStep(step, gate));
    if (!matched) {
      violations.push({
        code: "missing-required-gate",
        target,
        detail:
          gate.stepName ?? gate.runIncludes ?? gate.usesPrefix ?? gate.job,
        message: `Workflow ${rule.path} job '${gate.job}' missing required gate step`,
      });
    }
  }

  for (const order of rule.requiredStepOrder ?? [])
    checkStepOrder({ order, jobs, target, path: rule.path, violations });

  const findings = checkWorkflowPins({
    doc,
    jobs,
    pins: rule.pins,
    lockedJobs: lockedJobsOf(rule),
    lockedSteps: lockedStepsOf(rule),
    files: input.localFiles,
    checkLocal: allowLocal || !rule.requirePinnedActionShas,
    isPinnedRemote: rule.requirePinnedActionShas
      ? (uses) => typeof uses === "string" && isPinnedUsesRef(uses, allowLocal)
      : undefined,
    delegated: (id) => input.delegated.has(id),
    matches: stepMatches,
  });
  for (const { code, detail, message } of findings)
    violations.push({
      code,
      target,
      detail,
      message: `Workflow ${rule.path}: ${message}`,
    });
};

const preservesStepOrder = (
  base: WorkflowStepOrderRule,
  head: WorkflowStepOrderRule
): boolean => {
  if (base.job !== head.job) return false;
  const wanted = Arr.map(base.sequence, selectorKey);
  let matched = 0;
  for (const selector of head.sequence)
    if (selectorKey(selector) === wanted[matched]) matched += 1;
  return matched === wanted.length;
};

const checkPermissionUpperBoundMonotonic = (input: {
  readonly base: PermissionMap;
  readonly head: PermissionMap;
  readonly target: string;
  readonly label: string;
  readonly violations: Array<ContractLockFinding>;
}): void => {
  const scopes = new Set<string>([
    ...Rec.keys(input.base),
    ...Rec.keys(input.head),
  ]);
  for (const scope of scopes) {
    const baseLevel = input.base[scope] ?? "none";
    const headLevel = input.head[scope] ?? "none";
    if (permRank(headLevel) > permRank(baseLevel)) {
      input.violations.push({
        code: "workflow-lock-weakened",
        target: input.target,
        detail: `${input.label}:${scope}`,
        message: `${input.label} permission bound raised for ${scope}: ${baseLevel} -> ${headLevel}`,
      });
    }
  }
};

export const diffContractLockManifests = (input: {
  readonly base: ContractLockManifest;
  readonly head: ContractLockManifest;
}): ContractLockVerdict => {
  const violations: Array<ContractLockFinding> = [];
  const baseDec = S.decodeResult(ContractLockManifest)(input.base, strict);
  if (Result.isFailure(baseDec)) {
    return buildContractVerdict({
      checkedWorkflows: [],
      checkedInvariants: [],
      violations: [
        {
          code: "invalid-manifest",
          target: "<base-manifest>",
          message: `Invalid base ContractLockManifest: ${baseDec.failure.message}`,
        },
      ],
    });
  }
  const headDec = S.decodeResult(ContractLockManifest)(input.head, strict);
  if (Result.isFailure(headDec)) {
    return buildContractVerdict({
      baseManifestDigest: baseDec.success.manifestDigest,
      checkedWorkflows: [],
      checkedInvariants: [],
      violations: [
        {
          code: "invalid-manifest",
          target: "<head-manifest>",
          message: `Invalid head ContractLockManifest: ${headDec.failure.message}`,
        },
      ],
    });
  }
  const base = baseDec.success;
  const head = headDec.success;

  const headWorkflows = new Map(
    Arr.map(head.workflows, (w) => [w.id, w] as const)
  );
  for (const bw of base.workflows) {
    const hw = headWorkflows.get(bw.id);
    if (hw === undefined) {
      violations.push({
        code: "workflow-lock-deleted",
        target: bw.id,
        message: `Locked workflow rule deleted: ${bw.id}`,
      });
      continue;
    }
    if (hw.path !== bw.path) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `Locked workflow path changed for ${bw.id}: ${bw.path} -> ${hw.path}`,
      });
    }
    if (
      bw.requireExplicitWorkflowPermissions &&
      !hw.requireExplicitWorkflowPermissions
    ) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `requireExplicitWorkflowPermissions weakened for ${bw.id}`,
      });
    }
    if (bw.requireExplicitJobPermissions && !hw.requireExplicitJobPermissions) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `requireExplicitJobPermissions weakened for ${bw.id}`,
      });
    }
    if (bw.requirePinnedActionShas && !hw.requirePinnedActionShas) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `requirePinnedActionShas weakened for ${bw.id}`,
      });
    }
    if (bw.allowedLocalActions === false && hw.allowedLocalActions !== false) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `allowedLocalActions weakened from false for ${bw.id}`,
      });
    }
    checkPermissionUpperBoundMonotonic({
      base: bw.maxPermissions,
      head: hw.maxPermissions,
      target: bw.id,
      label: "maxPermissions",
      violations,
    });
    const jobIds = new Set<string>([
      ...Rec.keys(bw.jobMaxPermissions ?? {}),
      ...Rec.keys(hw.jobMaxPermissions ?? {}),
    ]);
    for (const jobId of jobIds) {
      checkPermissionUpperBoundMonotonic({
        base: bw.jobMaxPermissions?.[jobId] ?? bw.maxPermissions,
        head: hw.jobMaxPermissions?.[jobId] ?? hw.maxPermissions,
        target: bw.id,
        label: `jobMaxPermissions.${jobId}`,
        violations,
      });
    }
    const headPatterns = new Set(hw.requiredConcurrencyGroupPatterns);
    for (const pat of bw.requiredConcurrencyGroupPatterns) {
      if (!headPatterns.has(pat)) {
        violations.push({
          code: "workflow-lock-weakened",
          target: bw.id,
          detail: pat,
          message: `Required concurrency.group pattern dropped from ${bw.id}: ${pat}`,
        });
      }
    }
    if (
      bw.requireCancelInProgress !== undefined &&
      hw.requireCancelInProgress !== bw.requireCancelInProgress
    ) {
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        message: `requireCancelInProgress changed for ${bw.id}`,
      });
    }
    const headJobs = new Set(hw.requiredJobs);
    for (const job of bw.requiredJobs) {
      if (!headJobs.has(job)) {
        violations.push({
          code: "workflow-lock-weakened",
          target: bw.id,
          detail: job,
          message: `Required job dropped from ${bw.id}: ${job}`,
        });
      }
    }
    const headGateKeys = new Set(
      Arr.map(hw.requiredGateSteps ?? [], gateStepKey)
    );
    for (const gate of bw.requiredGateSteps ?? []) {
      if (!headGateKeys.has(gateStepKey(gate))) {
        violations.push({
          code: "workflow-lock-weakened",
          target: bw.id,
          detail: gate.job,
          message: `Required gate step dropped from ${bw.id} job ${gate.job}`,
        });
      }
    }
    for (const order of bw.requiredStepOrder ?? []) {
      const kept = Arr.some(hw.requiredStepOrder ?? [], (candidate) =>
        preservesStepOrder(order, candidate)
      );
      if (!kept) {
        violations.push({
          code: "workflow-lock-weakened",
          target: bw.id,
          detail: `${order.job}: ${Arr.join(Arr.map(order.sequence, describeSelector), " -> ")}`,
          message: `Required step order dropped or weakened in ${bw.id} job ${order.job}`,
        });
      }
    }
    const loosened = loosenedPins({
      base: bw.pins,
      head: hw.pins,
      lockedJobs: lockedJobsOf(bw),
    });
    for (const detail of loosened)
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        detail,
        message: `Pinned ${detail} dropped or changed in ${bw.id}`,
      });
    const delegatedBefore = delegatedConditions(bw, base.invariants);
    const lockedBefore = lockedJobsOf(bw);
    for (const id of delegatedConditions(hw, head.invariants)) {
      const [, job = ""] = /^(?:job|step):([^/]+)/u.exec(id) ?? [];
      if (delegatedBefore.has(id) || !Arr.contains(lockedBefore, job)) continue;
      violations.push({
        code: "workflow-lock-weakened",
        target: bw.id,
        detail: id,
        message: `New invariant ${id} would let ${bw.id} accept a condition that the base lock refuses`,
      });
    }
  }

  const headInvs = new Map(Arr.map(head.invariants, (i) => [i.id, i] as const));
  for (const bi of base.invariants) {
    const hi = headInvs.get(bi.id);
    if (hi === undefined) {
      violations.push({
        code: "invariant-lock-deleted",
        target: bi.id,
        message: `Locked invariant deleted or renamed: ${bi.id}`,
      });
      continue;
    }
    if (hi.category !== bi.category) {
      violations.push({
        code: "invariant-lock-weakened",
        target: bi.id,
        message: `Locked invariant ${bi.id} category changed: ${bi.category} -> ${hi.category}`,
      });
    }
    if (hi.oracleDigest !== bi.oracleDigest) {
      violations.push({
        code: "invariant-lock-weakened",
        target: bi.id,
        message: `Locked invariant ${bi.id} oracleDigest altered`,
      });
    }
    if (hi.sourcePath !== bi.sourcePath) {
      violations.push({
        code: "invariant-lock-weakened",
        target: bi.id,
        message: `Locked invariant ${bi.id} sourcePath changed: ${bi.sourcePath} -> ${hi.sourcePath}`,
      });
    }
    if (hi.minAssertions < bi.minAssertions) {
      violations.push({
        code: "invariant-lock-weakened",
        target: bi.id,
        message: `Locked invariant ${bi.id} minAssertions lowered: ${String(bi.minAssertions)} -> ${String(hi.minAssertions)}`,
      });
    }
  }

  return buildContractVerdict({
    manifestDigest: head.manifestDigest,
    baseManifestDigest: base.manifestDigest,
    checkedWorkflows: Arr.map(head.workflows, (w) => w.id),
    checkedInvariants: Arr.map(head.invariants, (i) => i.id),
    violations,
  });
};

export const evaluateContractLock = (
  input: ContractLockGateInput
): ContractLockVerdict => {
  const manifestDec = S.decodeResult(ContractLockManifest)(
    input.manifest,
    strict
  );
  if (Result.isFailure(manifestDec)) {
    return buildContractVerdict({
      checkedWorkflows: [],
      checkedInvariants: [],
      violations: [
        {
          code: "invalid-manifest",
          target: "<manifest>",
          message: `Invalid ContractLockManifest: ${manifestDec.failure.message}`,
        },
      ],
    });
  }
  const manifest = manifestDec.success;
  const violations: Array<ContractLockFinding> = [];
  let baseManifestDigest: H | undefined;
  const unpinnedBase = new Map<string, WorkflowContractRule>();

  if (input.baseManifest !== undefined) {
    const diff = diffContractLockManifests({
      base: input.baseManifest,
      head: manifest,
    });
    baseManifestDigest = diff.baseManifestDigest;
    violations.push(...diff.violations);
    if (baseManifestDigest !== undefined)
      for (const rule of input.baseManifest.workflows)
        if (rule.pins === undefined) unpinnedBase.set(rule.id, rule);
  }

  const workflowMap: Rec.ReadonlyRecord<string, string> = input.workflows ?? {};
  for (const rule of manifest.workflows) {
    const rawYaml = Rec.has(workflowMap, rule.path)
      ? workflowMap[rule.path]
      : undefined;
    evaluateWorkflowRule({
      rule,
      rawYaml,
      localFiles: input.localFiles ?? {},
      delegated: delegatedConditions(rule, manifest.invariants),
      violations,
    });
    const before = unpinnedBase.get(rule.id);
    if (rule.pins === undefined || before === undefined) continue;
    const refused: Array<ContractLockFinding> = [];
    evaluateWorkflowRule({
      rule: { ...before, path: rule.path },
      rawYaml,
      localFiles: input.localFiles ?? {},
      delegated: delegatedConditions(
        before,
        input.baseManifest?.invariants ?? []
      ),
      violations: refused,
    });
    violations.push(
      ...Arr.filter(refused, (v) => v.code !== "unpinned-local-action")
    );
  }

  const observed = input.observedInvariants ?? [];
  if (!uniqueBy(observed, (o) => o.id)) {
    const seen = new Set<string>();
    for (const o of observed) {
      if (seen.has(o.id)) {
        violations.push({
          code: "duplicate-observed-invariant",
          target: o.id,
          message: `Duplicate observed invariant entry: ${o.id}`,
        });
      }
      seen.add(o.id);
    }
  }
  const obsById = new Map(Arr.map(observed, (o) => [o.id, o] as const));
  if (input.sourcePaths !== undefined) {
    const present = new Set(input.sourcePaths);
    for (const { id, sourcePath } of [...manifest.invariants, ...observed])
      if (sourcePath !== undefined && !present.has(sourcePath))
        violations.push({
          code: "locked-source-missing",
          target: id,
          detail: sourcePath,
          message: `Invariant ${id} names a source file that does not exist: ${sourcePath}`,
        });
  }

  for (const locked of manifest.invariants) {
    const obs = obsById.get(locked.id);
    if (obs === undefined) {
      violations.push({
        code: "locked-invariant-missing",
        target: locked.id,
        message: `Locked invariant missing or renamed in head observations: ${locked.id}`,
      });
      continue;
    }
    if (!obs.passed) {
      violations.push({
        code: "locked-invariant-failed",
        target: locked.id,
        message: `Locked invariant failed: ${locked.id}`,
      });
    }
    if (obs.oracleDigest !== locked.oracleDigest) {
      violations.push({
        code: "locked-invariant-oracle-mismatch",
        target: locked.id,
        message: `Locked invariant ${locked.id} oracleDigest mismatch: expected ${locked.oracleDigest}, got ${obs.oracleDigest}`,
      });
    }
    if (obs.category !== undefined && obs.category !== locked.category) {
      violations.push({
        code: "locked-invariant-weakened",
        target: locked.id,
        message: `Locked invariant ${locked.id} category mismatch: expected ${locked.category}, got ${obs.category}`,
      });
    }
    if (obs.sourcePath !== undefined && obs.sourcePath !== locked.sourcePath) {
      violations.push({
        code: "locked-invariant-weakened",
        target: locked.id,
        message: `Locked invariant ${locked.id} sourcePath mismatch: expected ${locked.sourcePath}, got ${obs.sourcePath}`,
      });
    }
    if (obs.assertions === undefined || obs.assertions < locked.minAssertions) {
      violations.push({
        code: "locked-invariant-weakened",
        target: locked.id,
        message: `Locked invariant ${locked.id} assertions ${String(obs.assertions ?? 0)} < required minimum ${String(locked.minAssertions)}`,
      });
    }
  }

  return buildContractVerdict({
    manifestDigest: manifest.manifestDigest,
    baseManifestDigest,
    checkedWorkflows: Arr.map(manifest.workflows, (w) => w.id),
    checkedInvariants: Arr.map(manifest.invariants, (i) => i.id),
    violations,
  });
};

export const decodeContractLockManifest = (input: unknown) =>
  S.decodeUnknownResult(ContractLockManifest)(input, strict);

export const decodeContractLockManifestJson = (
  raw: string
): Result.Result<ContractLockManifest, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const decoded = decodeContractLockManifest(parsed.success);
  return Result.isFailure(decoded)
    ? Result.fail(decoded.failure.message)
    : Result.succeed(decoded.success);
};

export const evaluateContractLockJson = (raw: string): ContractLockVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return buildContractVerdict({
      checkedWorkflows: [],
      checkedInvariants: [],
      violations: [
        {
          code: "invalid-manifest",
          target: "<input>",
          message: parsed.failure.message,
        },
      ],
    });
  }
  const decoded = S.decodeUnknownResult(ContractLockGateInput)(
    parsed.success,
    strict
  );
  if (Result.isFailure(decoded)) {
    return buildContractVerdict({
      checkedWorkflows: [],
      checkedInvariants: [],
      violations: [
        {
          code: "invalid-manifest",
          target: "<input>",
          message: `Invalid contract-lock gate input: ${decoded.failure.message}`,
        },
      ],
    });
  }
  return evaluateContractLock(decoded.success);
};
