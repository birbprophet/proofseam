import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { kit, strict } from "../text.ts";
import { loosenedPins, type StepSelector } from "../workflow-pins.ts";
import { evalOps as Eh } from "./eval-helpers.ts";
import * as Gl from "./graph-limits.ts";
import * as Rl from "./rules.ts";
import * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";

const { pushFinding: pf, vMsg: vm } = V;

const wfReporter = (
  violations: Array<Sc.ContractLockFinding>,
  path: string,
  target: string
) => ({
  groupMismatch: (groupVal: string, pat: string) =>
    pf(
      violations,
      "concurrency-group-mismatch",
      target,
      vm.groupMismatch(path, groupVal, pat),
      pat
    ),
  cancelMismatch: (expected: boolean | string, actual: S.Json | undefined) =>
    pf(
      violations,
      "cancel-in-progress-mismatch",
      target,
      vm.cancelMismatch(path, expected, actual)
    ),
  missingJob: (reqJob: string) =>
    pf(
      violations,
      "missing-required-job",
      target,
      vm.missingJob(path, reqJob),
      reqJob
    ),
  badJob: (jobId: string) =>
    pf(
      violations,
      "workflow-parse-error",
      target,
      `Workflow ${path} job '${jobId}' must be a mapping`,
      jobId
    ),
  unpinnedJob: (jobId: string, jobUses: S.Json) =>
    pf(
      violations,
      "unpinned-action-sha",
      target,
      vm.unpinnedJob(path, jobId, jobUses),
      `job.${jobId}`
    ),
  unpinnedStep: (jobId: string, idx: number, uses: S.Json) =>
    pf(
      violations,
      "unpinned-action-sha",
      target,
      vm.unpinnedStep(path, jobId, idx, uses),
      `job.${jobId}.steps[${String(idx)}]`
    ),
  dupOrder: (where: string, job: string, count: number, label: string) =>
    pf(
      violations,
      "duplicate-ordered-step",
      target,
      vm.dupOrder(where, count, label),
      `${job}: ${label}`
    ),
  orderViolation: (
    where: string,
    job: string,
    idx: number,
    label: string,
    prevIdx: number,
    prevLabel: string
  ) =>
    pf(
      violations,
      "step-order-violation",
      target,
      vm.orderViolation(where, idx, label, prevIdx, prevLabel),
      `${job}: ${label}`
    ),
});

const diffReporter = (violations: Array<Sc.ContractLockFinding>) => ({
  pinWeak: (id: string) =>
    pf(violations, "workflow-lock-weakened", id, vm.pinWeakened(id)),
  patDrop: (id: string, pat: string) =>
    pf(violations, "workflow-lock-weakened", id, vm.patDropped(id, pat), pat),
  jobDrop: (id: string, job: string) =>
    pf(violations, "workflow-lock-weakened", id, vm.jobDropped(id, job), job),
  orderDrop: (
    id: string,
    order: {
      readonly job: string;
      readonly sequence: ReadonlyArray<StepSelector>;
    }
  ) =>
    pf(
      violations,
      "workflow-lock-weakened",
      id,
      vm.orderDropped(id, order.job),
      V.orderDetail(order.job, order.sequence)
    ),
  delegated: (id: string, wfId: string) =>
    pf(
      violations,
      "workflow-lock-weakened",
      wfId,
      vm.delegatedAdded(id, wfId),
      id
    ),
  invOracle: (id: string) =>
    pf(violations, "invariant-lock-weakened", id, vm.invOracleAltered(id)),
  invMin: (id: string, baseMin: number, headMin: number) =>
    pf(
      violations,
      "invariant-lock-weakened",
      id,
      vm.invMinAssertions(id, baseMin, headMin)
    ),
  govDigest: (path: string, baseSha: string, headSha: string) =>
    pf(
      violations,
      "governance-lock-weakened",
      path,
      vm.govDigestChanged(path, baseSha, headSha),
      headSha
    ),
});

const gateReporter = (violations: Array<Sc.ContractLockFinding>) => ({
  sourceMissing: (id: string, sourcePath: string) =>
    pf(
      violations,
      "locked-source-missing",
      id,
      vm.sourceMissing(id, sourcePath),
      sourcePath
    ),
  obsFailed: (id: string) =>
    pf(violations, "locked-invariant-failed", id, vm.obsFailed(id)),
  obsOracle: (locked: Sc.LockedInvariantEntry, obs: Sc.ObservedInvariant) =>
    pf(
      violations,
      "locked-invariant-oracle-mismatch",
      locked.id,
      vm.obsOracleMismatch(locked.id, locked.oracleDigest, obs.oracleDigest)
    ),
  obsAssertions: (locked: Sc.LockedInvariantEntry, obs: Sc.ObservedInvariant) =>
    pf(
      violations,
      "locked-invariant-weakened",
      locked.id,
      vm.obsAssertions(locked.id, obs.assertions, locked.minAssertions)
    ),
  govDrift: (path: string, expected: string, actual: string) =>
    pf(
      violations,
      "governance-digest-drift",
      path,
      vm.govDrift(path, expected, actual),
      actual
    ),
  govOversized: (path: string) =>
    pf(violations, "governance-file-oversized", path, vm.govOversized(path)),
  govMissing: (path: string) =>
    pf(violations, "governance-file-missing", path, vm.govMissing(path)),
});

const checkPermMapEntries = (
  input: CheckPermInput,
  onLevel: (
    scope: string,
    level: Sc.PermissionLevel,
    maxLevel: Sc.PermissionLevel
  ) => void
): void => {
  const { raw, upperBound, target, scopeLabel, violations } = input;
  if (raw === undefined || raw === null) return;
  if (typeof raw === "string") {
    Eh.checkPermissionsString({
      raw,
      upperBound,
      target,
      scopeLabel,
      violations,
    });
    return;
  }
  if (!Gl.isJsonObj(raw)) {
    pf(
      violations,
      "invalid-permissions",
      target,
      vm.invalidPermMapping(scopeLabel),
      scopeLabel
    );
    return;
  }
  for (const [scope, level] of Rec.toEntries(raw)) {
    if (typeof level !== "string" || !S.is(Sc.PermissionLevel)(level)) {
      pf(
        violations,
        "invalid-permissions",
        target,
        vm.invalidPermLevel(scopeLabel, scope, level),
        `${scopeLabel}:${scope}`
      );
      continue;
    }
    onLevel(scope, level, upperBound[scope] ?? "none");
  }
};

const makeManifestDecoder = <M, MI, GL, GLI>(
  manifestSchema: S.Codec<M, MI>,
  govLockSchema: S.Codec<GL, GLI>,
  hasForbiddenManifest: (v: unknown) => boolean
) => {
  const precheck = (value: unknown): string | undefined =>
    V.checkNonAnchoredManifestPrecheck(value, hasForbiddenManifest, (v) =>
      Eh.governanceEntryValidationFindings(v, govLockSchema, "<manifest>")
    );
  const canonical = S.Unknown.check(
    S.makeFilter((v: unknown) => precheck(v))
  ).pipe(S.decodeTo(manifestSchema));
  return (input: unknown) =>
    S.decodeUnknownResult(canonical)(
      precheck(input) !== undefined ? input : Gl.canonicalizeKeys(input),
      strict
    );
};

const sha256Hex = (content: string | Uint8Array): string =>
  createHash("sha256").update(content).digest("hex");

export interface CheckPermInput {
  readonly raw: S.Json | undefined;
  readonly hasKey: boolean;
  readonly requireExplicit: boolean;
  readonly upperBound: Sc.PermissionMap;
  readonly target: string;
  readonly scopeLabel: string;
  readonly missingCode:
    | "missing-workflow-permissions"
    | "missing-job-permissions";
  readonly violations: Array<Sc.ContractLockFinding>;
}

export interface CheckOrderInput<SO> {
  readonly order: SO;
  readonly jobs: S.JsonObject;
  readonly target: string;
  readonly path: string;
  readonly violations: Array<Sc.ContractLockFinding>;
}

export interface EvalWfInput<W> {
  readonly rule: W;
  readonly rawYaml: string | undefined;
  readonly localFiles: Rec.ReadonlyRecord<string, string>;
  readonly delegated: ReadonlySet<string>;
  readonly violations: Array<Sc.ContractLockFinding>;
}

export interface CheckMonoInput {
  readonly base: Sc.PermissionMap;
  readonly head: Sc.PermissionMap;
  readonly target: string;
  readonly label: string;
  readonly violations: Array<Sc.ContractLockFinding>;
}

const pushMissingPerm = (input: CheckPermInput): void =>
  pf(
    input.violations,
    input.missingCode,
    input.target,
    vm.missingPerm(input.scopeLabel),
    input.scopeLabel
  );

const pushPermEsc = (
  input: CheckPermInput,
  scope: string,
  level: string,
  maxLevel: string
): void =>
  pf(
    input.violations,
    "permission-escalation",
    input.target,
    vm.permEscalation(input.scopeLabel, scope, level, maxLevel),
    `${input.scopeLabel}:${scope}`
  );

const pushPermMono = (
  input: CheckMonoInput,
  scope: string,
  baseLevel: string,
  headLevel: string
): void =>
  pf(
    input.violations,
    "workflow-lock-weakened",
    input.target,
    vm.permBoundRaised(input.label, scope, baseLevel, headLevel),
    `${input.label}:${scope}`
  );

const forEachStepUses = (
  jobVal: S.JsonObject,
  onUses: (idx: number, uses: S.Json) => void
): void => {
  const steps = jobVal["steps"];
  if (!Arr.isArray(steps)) return;
  for (let idx = 0; idx < steps.length; idx += 1) {
    const step = steps[idx];
    if (!Gl.isJsonObj(step)) continue;
    const uses = step["uses"];
    if (uses === undefined || uses === null) continue;
    onUses(idx, uses);
  }
};

const headMaps = <
  W extends { readonly id: string },
  G extends { readonly path: string },
>(head: {
  readonly workflows: ReadonlyArray<W>;
  readonly invariants: ReadonlyArray<Sc.LockedInvariantEntry>;
  readonly governanceFiles?: ReadonlyArray<G> | undefined;
}) => ({
  headWorkflows: new Map(Arr.map(head.workflows, (w) => [w.id, w] as const)),
  headInvs: new Map(Arr.map(head.invariants, (i) => [i.id, i] as const)),
  headGovByPath: new Map(
    Arr.map(head.governanceFiles ?? [], (g) => [g.path, g] as const)
  ),
});

const wfPermInput = (
  doc: S.JsonObject,
  rule: Rl.WorkflowLike,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): CheckPermInput => ({
  raw: doc["permissions"],
  hasKey: Gl.graphOps.hasOwn(doc, "permissions"),
  requireExplicit: rule.requireExplicitWorkflowPermissions,
  upperBound: rule.maxPermissions,
  target,
  scopeLabel: "workflow",
  missingCode: "missing-workflow-permissions",
  violations,
});

const jobPermBase = (
  rule: Rl.WorkflowLike,
  jobId: string,
  target: string,
  violations: Array<Sc.ContractLockFinding>,
  raw: S.Json | undefined
) => ({
  raw,
  hasKey: raw !== undefined,
  upperBound: V.jobPermBound(
    rule.jobMaxPermissions,
    rule.maxPermissions,
    jobId
  ),
  target,
  scopeLabel: `job.${jobId}`,
  missingCode: "missing-job-permissions" as const,
  violations,
});

const checkConcurrencyBlock = (
  doc: S.JsonObject,
  rule: Rl.WorkflowLike,
  target: string,
  violations: Array<Sc.ContractLockFinding>,
  onGroup: (groupVal: string) => void,
  onCancel: (actualCancel: S.Json | undefined) => void
): void => {
  if (
    rule.requiredConcurrencyGroupPatterns.length === 0 &&
    rule.requireCancelInProgress === undefined
  )
    return;
  const concurrency = doc["concurrency"];
  const { present, groupVal } = V.extractConcurrencyGroup(
    concurrency,
    rule.path,
    target,
    violations
  );
  if (!present) return;
  if (groupVal !== null) onGroup(groupVal);
  if (rule.requireCancelInProgress !== undefined) {
    const actualCancel = Gl.isJsonObj(concurrency)
      ? concurrency["cancel-in-progress"]
      : undefined;
    onCancel(actualCancel);
  }
};

const gateStepMatched = (
  jobs: S.JsonObject,
  gate: Sc.WorkflowGateStepRule,
  path: string,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): boolean | null => {
  const jobVal = V.checkGateStepMissingJob(
    jobs,
    gate.job,
    path,
    target,
    violations
  );
  if (jobVal === null) return null;
  const steps = jobVal["steps"];
  return (
    Arr.isArray(steps) &&
    Arr.some(steps, (step) => Sc.schemaOps.matchesStep(step, gate))
  );
};

const checkOtherWfDiffs = (
  bw: Rl.WorkflowLike,
  hw: Rl.WorkflowLike,
  checkPermMono: (input: CheckMonoInput) => void,
  violations: Array<Sc.ContractLockFinding>
): void => {
  Eh.checkNonAnchoredWorkflowDiff(bw, hw, checkPermMono, violations);
  V.checkDroppedGateSteps(
    bw.id,
    bw.requiredGateSteps,
    hw.requiredGateSteps,
    violations
  );
  V.pushLoosenedPinFindings(
    bw.id,
    loosenedPins({
      base: bw.pins,
      head: hw.pins,
      lockedJobs: Rl.lockedJobsOf(bw),
    }),
    violations
  );
};

const indexObserved = (
  raw: ReadonlyArray<Sc.ObservedInvariant> | undefined,
  violations: Array<Sc.ContractLockFinding>
) => {
  const observed = raw ?? [];
  if (!kit.uniqueBy(observed, (o) => o.id))
    Eh.checkObservedDuplicateInvariants(observed, violations);
  return {
    observed,
    obsById: new Map(Arr.map(observed, (o) => [o.id, o] as const)),
  };
};

const finishDecodeManifest = <M>(
  parsed: Result.Result<unknown, { readonly message: string }>,
  decode: (input: unknown) => Result.Result<M, { readonly message: string }>
): Result.Result<M, string> => {
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const decoded = decode(parsed.success);
  return Result.isFailure(decoded)
    ? Result.fail(decoded.failure.message)
    : Result.succeed(decoded.success);
};

export type DigestInput<W, G> = {
  readonly schemaVersion: typeof Gl.CONTRACT_LOCK_SCHEMA_VERSION;
  readonly workflows: ReadonlyArray<W>;
  readonly invariants: ReadonlyArray<Sc.LockedInvariantEntry>;
  readonly governanceFiles?: ReadonlyArray<G> | undefined;
};

const makeHub = <GL, GLI>(
  hasForbiddenKey: (v: unknown, skipJob?: boolean) => boolean,
  govLockSchema: S.Codec<GL, GLI>,
  dupGov: (raw: unknown) => ReadonlyArray<Sc.ContractLockFinding>
) => {
  const hasForbiddenManifest = (m: unknown): boolean =>
    Gl.graphOps.checkForbiddenManifestKey(m, hasForbiddenKey);
  const hasForbiddenGateInput = (i: unknown): boolean =>
    Gl.graphOps.checkForbiddenGateInputKey(
      i,
      hasForbiddenKey,
      hasForbiddenManifest
    );
  const govFindings = (
    raw: unknown,
    targetLabel: string
  ): ReadonlyArray<Sc.ContractLockFinding> => [
    ...dupGov(raw),
    ...Eh.governanceEntryValidationFindings(raw, govLockSchema, targetLabel),
  ];
  return { hasForbiddenManifest, hasForbiddenGateInput, govFindings };
};

const gateDetail = (gate: Sc.WorkflowGateStepRule): string =>
  gate.stepName ?? gate.runIncludes ?? gate.usesPrefix ?? gate.job;

const finishEvaluateJson = <GI, GII>(
  parsed: Result.Result<unknown, { readonly message: string }>,
  hub: {
    readonly hasForbiddenGateInput: (v: unknown) => boolean;
    readonly govFindings: (
      v: unknown,
      t: string
    ) => ReadonlyArray<Sc.ContractLockFinding>;
  },
  gateInputSchema: S.Codec<GI, GII>,
  evaluate: (input: GI) => Sc.ContractLockVerdict
): Sc.ContractLockVerdict => {
  if (Result.isFailure(parsed))
    return Eh.invalidVerdict("<input>", parsed.failure.message);
  const preErr = Eh.precheckGateInputJson(
    parsed.success,
    hub.hasForbiddenGateInput,
    hub.govFindings
  );
  if (preErr !== null) return preErr;
  const decoded = S.decodeUnknownResult(gateInputSchema)(
    Gl.canonicalizeKeys(parsed.success),
    strict
  );
  if (Result.isFailure(decoded))
    return Eh.invalidVerdict(
      "<input>",
      `Invalid contract-lock gate input: ${decoded.failure.message}`
    );
  return evaluate(decoded.success);
};

export const reporterOps = {
  checkConcurrencyBlock,
  checkOtherWfDiffs,
  checkPermMapEntries,
  diffReporter,
  finishDecodeManifest,
  finishEvaluateJson,
  forEachStepUses,
  gateDetail,
  gateReporter,
  gateStepMatched,
  headMaps,
  indexObserved,
  jobPermBase,
  makeHub,
  makeManifestDecoder,
  pushMissingPerm,
  pushPermEsc,
  pushPermMono,
  sha256Hex,
  wfPermInput,
  wfReporter,
};
