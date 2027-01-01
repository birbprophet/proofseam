import { Buffer } from "node:buffer";

import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { evalOps as Eh } from "./contract-lock/eval-helpers.ts";
import * as Gl from "./contract-lock/graph-limits.ts";
import {
  type CheckMonoInput,
  type CheckOrderInput,
  type CheckPermInput,
  type DigestInput,
  type EvalWfInput,
  reporterOps as Rp,
} from "./contract-lock/reporters.ts";
import * as Rl from "./contract-lock/rules.ts";
import * as Sc from "./contract-lock/schema.ts";
import { violationOps as V } from "./contract-lock/violations.ts";
import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { Sha256Digest as H, kit, WellFormedString as NE } from "./text.ts";
import { canonicalPins } from "./workflow-pins.ts";

export {
  CONTRACT_LOCK_SCHEMA_VERSION,
  MAX_CONTRACT_LOCK_MANIFEST_BYTES,
  MAX_GOVERNANCE_FILE_BYTES,
  MAX_GOVERNANCE_FILES,
} from "./contract-lock/graph-limits.ts";
export { lockedJobsOf, lockedStepsOf } from "./contract-lock/rules.ts";
export {
  computeInvariantOracleDigest,
  ContractLockFinding,
  ContractLockVerdict,
  ContractLockViolationCode,
  GITHUB_PERMISSION_LEVELS,
  GITHUB_PERMISSION_SCOPES,
  InvariantCategory,
  LockedInvariantEntry,
  ObservedInvariant,
  PermissionLevel,
  PermissionMap,
  stepMatches,
  WorkflowGateStepRule,
} from "./contract-lock/schema.ts";

const { Struct: St, Array: A, Literal: L, optionalKey: Opt } = S;
const { sortBy, uniqueBy } = kit;
const {
  confinedPath,
  FORBIDDEN_OBJECT_KEYS,
  hasControlChar,
  isJsonObj,
  MAX_CONTRACT_LOCK_MANIFEST_BYTES,
  MAX_GOVERNANCE_FILE_BYTES,
  MAX_GOVERNANCE_FILES,
} = Gl;
const { hasOwn, isPinnedUsesRef, matchGlob, walkForbiddenKey } = Gl.graphOps;
const {
  buildManifestVerdict,
  collectDupGovFindings,
  filterDelegatedIds,
  findMatchingIndices,
  runWorkflowPins,
  stepHitsForJob,
} = Rl.ruleOps;
const { canonicalSelector, permRank, selectorKey } = Sc;
const { vMsg: vm } = V;
type ContractLockFinding = Sc.ContractLockFinding;
type ContractLockVerdict = Sc.ContractLockVerdict;

const hasForbiddenKey = (v: unknown, skipJob = false): boolean =>
  walkForbiddenKey(v, skipJob, (key) => {
    if (FORBIDDEN_OBJECT_KEYS.has(key)) return true;
    return false;
  });

const isNormalizedGovernancePath = (p: string): boolean => {
  if (!confinedPath(p) || hasControlChar(p)) return false;
  return Arr.every(
    Str.split("/")(p),
    (s) => s !== "" && s !== "." && s !== ".." && !FORBIDDEN_OBJECT_KEYS.has(s)
  );
};

export const GovernanceFilePath = NE.check(
  S.makeFilter(
    (p: string) =>
      isNormalizedGovernancePath(p) ||
      "governance file path must be a normalized repo-confined path"
  )
);
export type GovernanceFilePath = typeof GovernanceFilePath.Type;

const GOVERNANCE_SHA256_RE = /^[0-9a-f]{64}$/u;
export const GovernanceSha256 = NE.check(S.isPattern(GOVERNANCE_SHA256_RE));
export type GovernanceSha256 = typeof GovernanceSha256.Type;

export const computeGovernanceSha256 = (
  content: string | Uint8Array
): GovernanceSha256 => S.decodeSync(GovernanceSha256)(Rp.sha256Hex(content));

export const GovernanceFileLock = St({
  path: GovernanceFilePath,
  sha256: GovernanceSha256,
});
export type GovernanceFileLock = typeof GovernanceFileLock.Type;

export const GovernanceFileStatus = Rl.makeGovStatusSchema(GovernanceSha256);
export type GovernanceFileStatus = typeof GovernanceFileStatus.Type;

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

export const WorkflowContractRule = Rl.makeWorkflowRuleSchema(
  WorkflowStepOrderRule
);
export type WorkflowContractRule = typeof WorkflowContractRule.Type;

const delegatedConditions = (
  rule: WorkflowContractRule,
  invariants: ReadonlyArray<Sc.LockedInvariantEntry>
): ReadonlySet<string> =>
  filterDelegatedIds(
    rule,
    Arr.filter(
      invariants,
      (i) => i.category === "workflow" && i.sourcePath === rule.path
    )
  );

const canonicalStepOrder = (
  r: WorkflowStepOrderRule
): ReadonlyArray<S.Json> => [r.job, Arr.map(r.sequence, canonicalSelector)];

const stepOrderKey = (r: WorkflowStepOrderRule): string =>
  canonicalJson(canonicalStepOrder(r));

const canonicalWorkflowRule = (
  w: WorkflowContractRule
): ReadonlyArray<S.Json> => [
  ...Rl.canonicalWorkflowHead(w),
  ...(w.requiredStepOrder === undefined
    ? []
    : [Arr.map(sortBy(w.requiredStepOrder, stepOrderKey), canonicalStepOrder)]),
  ...(w.pins === undefined ? [] : [canonicalPins(w.pins)]),
];

export const computeContractLockDigest = (
  input: DigestInput<WorkflowContractRule, GovernanceFileLock>
): H => V.computeDigestFromParts(input, canonicalWorkflowRule);

export const ContractLockManifest = St({
  schemaVersion: L(Gl.CONTRACT_LOCK_SCHEMA_VERSION),
  workflows: A(WorkflowContractRule),
  invariants: A(Sc.LockedInvariantEntry),
  governanceFiles: Opt(A(GovernanceFileLock)),
  manifestDigest: H,
}).check(
  S.makeFilter((m) => {
    const gov = m.governanceFiles;
    if (gov !== undefined) {
      if (gov.length > MAX_GOVERNANCE_FILES)
        return `governanceFiles exceeds maximum of ${String(MAX_GOVERNANCE_FILES)} entries`;
    }
    const baseErr = Rl.checkNonAnchoredManifestFilter(m);
    if (baseErr !== undefined) return baseErr;
    const expected = computeContractLockDigest(m);
    if (m.manifestDigest !== expected) return "manifest digest mismatch";
    return undefined;
  })
);
export type ContractLockManifest = typeof ContractLockManifest.Type;

export const makeContractLockManifest = (
  input: Rl.MakeManifestInput<WorkflowContractRule, GovernanceFileLock>
): Result.Result<ContractLockManifest, S.SchemaError> =>
  V.buildManifestResult(input, ContractLockManifest, computeContractLockDigest);

export const ContractLockGateInput = V.makeGateInputSchema(
  ContractLockManifest,
  S.Record(GovernanceFilePath, S.String),
  S.Record(GovernanceFilePath, GovernanceFileStatus)
);
export type ContractLockGateInput = typeof ContractLockGateInput.Type;

export const duplicateGovernanceFindings = (
  rawManifest: unknown
): ReadonlyArray<ContractLockFinding> =>
  collectDupGovFindings(rawManifest, (seen, duplicates, filePath) => {
    if (seen.has(filePath)) duplicates.add(filePath);
    else seen.add(filePath);
  });

const hub = Rp.makeHub(
  hasForbiddenKey,
  GovernanceFileLock,
  duplicateGovernanceFindings
);

const checkPermissionsObject = (input: CheckPermInput): void => {
  if (!input.hasKey || input.raw === undefined || input.raw === null) {
    if (input.requireExplicit) {
      Rp.pushMissingPerm(input);
    }
    return;
  }
  Rp.checkPermMapEntries(input, (scope, level, maxLevel) => {
    if (permRank(level) > permRank(maxLevel))
      Rp.pushPermEsc(input, scope, level, maxLevel);
  });
};

const checkStepOrder = (input: CheckOrderInput<WorkflowStepOrderRule>) => {
  const { order, jobs, target, violations } = input;
  const r = Rp.wfReporter(violations, input.path, target);
  const where = `Workflow ${input.path} job '${order.job}'`;
  const listed = stepHitsForJob(jobs, order.job);
  let previous: { readonly index: number; readonly label: string } | undefined;
  for (const selector of order.sequence) {
    const label = Sc.describeSelector(selector);
    const hits = findMatchingIndices(listed, selector);
    const index = hits[0];
    if (index === undefined) {
      violations.push({
        code: "missing-ordered-step",
        target,
        detail: `${order.job}: ${label}`,
        message: vm.missingOrder(where, label),
      });
      continue;
    }
    if (hits.length > 1) {
      r.dupOrder(where, order.job, hits.length, label);
      continue;
    }
    if (previous !== undefined && index <= previous.index)
      r.orderViolation(
        where,
        order.job,
        index,
        label,
        previous.index,
        previous.label
      );
    previous = { index, label };
  }
};

const evaluateWorkflowRule = (input: EvalWfInput<WorkflowContractRule>) => {
  const { rule, rawYaml, violations } = input;
  const target = `${rule.id}:${rule.path}`;
  const doc = Eh.parseWorkflowDoc(rule.path, target, rawYaml, violations);
  if (doc === null) return;
  const r = Rp.wfReporter(violations, rule.path, target);
  checkPermissionsObject(Rp.wfPermInput(doc, rule, target, violations));
  Rp.checkConcurrencyBlock(
    doc,
    rule,
    target,
    violations,
    (groupVal) => {
      for (const pat of rule.requiredConcurrencyGroupPatterns)
        if (!matchGlob(pat, groupVal)) r.groupMismatch(groupVal, pat);
    },
    (actualCancel) => {
      if (actualCancel !== rule.requireCancelInProgress)
        r.cancelMismatch(rule.requireCancelInProgress ?? "", actualCancel);
    }
  );
  const jobs = V.extractWorkflowJobs(doc, rule.path, target, violations);
  if (jobs === null) return;
  for (const reqJob of rule.requiredJobs)
    if (!hasOwn(jobs, reqJob)) r.missingJob(reqJob);
  const allowLocal = rule.allowedLocalActions ?? true;
  for (const [jobId, jobVal] of Rec.toEntries(jobs)) {
    if (!isJsonObj(jobVal)) {
      r.badJob(jobId);
      continue;
    }
    const effPerm = rule.requireExplicitJobPermissions
      ? jobVal["permissions"]
      : (jobVal["permissions"] ?? doc["permissions"]);
    checkPermissionsObject({
      ...Rp.jobPermBase(rule, jobId, target, violations, effPerm),
      requireExplicit: true,
    });
    if (rule.requirePinnedActionShas) {
      const jobUses = jobVal["uses"];
      if (jobUses !== undefined && jobUses !== null) {
        if (
          typeof jobUses !== "string" ||
          !isPinnedUsesRef(jobUses, allowLocal)
        )
          r.unpinnedJob(jobId, jobUses);
      }
      Rp.forEachStepUses(jobVal, (idx, uses) => {
        if (typeof uses !== "string" || !isPinnedUsesRef(uses, allowLocal))
          r.unpinnedStep(jobId, idx, uses);
      });
    }
  }
  for (const gate of rule.requiredGateSteps ?? []) {
    const matched = Rp.gateStepMatched(
      jobs,
      gate,
      rule.path,
      target,
      violations
    );
    if (matched === null) continue;
    if (!matched) {
      violations.push({
        code: "missing-required-gate",
        target,
        detail: Rp.gateDetail(gate),
        message: vm.missingGate(rule.path, gate.job),
      });
    }
  }
  for (const order of rule.requiredStepOrder ?? [])
    checkStepOrder({ order, jobs, target, path: rule.path, violations });
  runWorkflowPins(
    doc,
    jobs,
    rule,
    input.localFiles,
    input.delegated,
    allowLocal,
    target,
    violations
  );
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

const checkPermissionUpperBoundMonotonic = (input: CheckMonoInput): void => {
  for (const scope of new Set<string>([
    ...Rec.keys(input.base),
    ...Rec.keys(input.head),
  ])) {
    const baseLevel = input.base[scope] ?? "none";
    const headLevel = input.head[scope] ?? "none";
    if (permRank(headLevel) > permRank(baseLevel))
      Rp.pushPermMono(input, scope, baseLevel, headLevel);
  }
};

export const diffContractLockManifests = (input: {
  readonly base: ContractLockManifest;
  readonly head: ContractLockManifest;
}): ContractLockVerdict => {
  const violations: Array<ContractLockFinding> = [];
  const d = Rp.diffReporter(violations);
  const pair = Rl.precheckDiffPair({
    base: input.base,
    head: input.head,
    hasForbidden: hub.hasForbiddenManifest,
    govFindings: hub.govFindings,
    schema: ContractLockManifest,
  });
  if (!pair.ok) return pair.verdict;
  const { base, head } = pair;
  const { headWorkflows, headInvs, headGovByPath } = Rp.headMaps(head);
  for (const bw of base.workflows) {
    const hw = headWorkflows.get(bw.id);
    if (hw === undefined) {
      violations.push({
        code: "workflow-lock-deleted",
        target: bw.id,
        message: vm.wfDeleted(bw.id),
      });
      continue;
    }
    if (bw.requirePinnedActionShas && !hw.requirePinnedActionShas)
      d.pinWeak(bw.id);
    Rp.checkOtherWfDiffs(
      bw,
      hw,
      checkPermissionUpperBoundMonotonic,
      violations
    );
    const headPatterns = new Set(hw.requiredConcurrencyGroupPatterns);
    for (const pat of bw.requiredConcurrencyGroupPatterns)
      if (!headPatterns.has(pat)) d.patDrop(bw.id, pat);
    const headJobs = new Set(hw.requiredJobs);
    for (const job of bw.requiredJobs)
      if (!headJobs.has(job)) d.jobDrop(bw.id, job);
    for (const order of bw.requiredStepOrder ?? []) {
      const kept = Arr.some(hw.requiredStepOrder ?? [], (candidate) =>
        preservesStepOrder(order, candidate)
      );
      if (!kept) {
        d.orderDrop(bw.id, order);
      }
    }
    const delegatedBefore = delegatedConditions(bw, base.invariants);
    const lockedBefore = Rl.lockedJobsOf(bw);
    for (const id of delegatedConditions(hw, head.invariants)) {
      const job = Rl.extractDelegatedJob(id);
      if (delegatedBefore.has(id) || !Arr.contains(lockedBefore, job)) continue;
      d.delegated(id, bw.id);
    }
  }
  for (const bi of base.invariants) {
    const hi = headInvs.get(bi.id);
    if (hi === undefined) {
      violations.push({
        code: "invariant-lock-deleted",
        target: bi.id,
        message: vm.invDeleted(bi.id),
      });
      continue;
    }
    V.checkNonAnchoredInvDiff(bi, hi, violations);
    if (hi.oracleDigest !== bi.oracleDigest) d.invOracle(bi.id);
    if (hi.minAssertions < bi.minAssertions)
      d.invMin(bi.id, bi.minAssertions, hi.minAssertions);
  }
  for (const bg of base.governanceFiles ?? []) {
    const hg = headGovByPath.get(bg.path);
    if (hg === undefined) {
      violations.push({
        code: "governance-lock-deleted",
        target: bg.path,
        message: vm.govDeleted(bg.path),
      });
      continue;
    }
    if (hg.sha256 !== bg.sha256) {
      d.govDigest(bg.path, bg.sha256, hg.sha256);
    }
  }
  return buildManifestVerdict(
    head,
    base.manifestDigest,
    base.governanceFiles !== undefined,
    violations
  );
};

export const evaluateContractLock = (
  input: ContractLockGateInput
): ContractLockVerdict => {
  const pre = V.checkGateManifestPrecheck({
    input,
    hasForbiddenGateInput: hub.hasForbiddenGateInput,
    govFindings: hub.govFindings,
    schema: ContractLockManifest,
    invalidVerdict: Eh.invalidVerdict,
    invalidWithFindings: Eh.invalidVerdictWithFindings,
  });
  if (!pre.ok) return pre.verdict;
  const manifest = pre.manifest;
  const violations: Array<ContractLockFinding> = [];
  const g = Rp.gateReporter(violations);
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
  Rl.evalWorkflowsAndUnpinned({
    workflows: manifest.workflows,
    invariants: manifest.invariants,
    baseInvariants: input.baseManifest?.invariants ?? [],
    workflowMap: input.workflows ?? {},
    localFiles: input.localFiles ?? {},
    unpinnedBase,
    delegated: delegatedConditions,
    evalRule: evaluateWorkflowRule,
    violations,
  });
  const { observed, obsById } = Rp.indexObserved(
    input.observedInvariants,
    violations
  );
  if (input.sourcePaths !== undefined) {
    const present = new Set(input.sourcePaths);
    for (const { id, sourcePath } of [...manifest.invariants, ...observed])
      if (sourcePath !== undefined && !present.has(sourcePath))
        g.sourceMissing(id, sourcePath);
  }
  for (const locked of manifest.invariants) {
    const obs = obsById.get(locked.id);
    if (obs === undefined) {
      violations.push({
        code: "locked-invariant-missing",
        target: locked.id,
        message: vm.obsMissing(locked.id),
      });
      continue;
    }
    if (!obs.passed) g.obsFailed(locked.id);
    if (obs.oracleDigest !== locked.oracleDigest) g.obsOracle(locked, obs);
    V.checkNonAnchoredObsInv(locked, obs, violations);
    if (obs.assertions === undefined || obs.assertions < locked.minAssertions)
      g.obsAssertions(locked, obs);
  }
  const govStatuses = input.governanceFileStatuses;
  const govContents = input.governanceFileContents;
  for (const entry of manifest.governanceFiles ?? []) {
    if (govStatuses !== undefined && Rec.has(govStatuses, entry.path)) {
      const observedStatus = govStatuses[entry.path];
      if (observedStatus === undefined || observedStatus.status !== "present") {
        Eh.checkGovStatusNonDigest(entry.path, observedStatus, violations);
      } else if (observedStatus.sha256 !== entry.sha256) {
        g.govDrift(entry.path, entry.sha256, observedStatus.sha256);
      }
      continue;
    }
    if (govContents !== undefined && Rec.has(govContents, entry.path)) {
      const content = govContents[entry.path];
      if (content === undefined) {
        g.govMissing(entry.path);
        continue;
      }
      if (Buffer.byteLength(content, "utf8") > MAX_GOVERNANCE_FILE_BYTES) {
        g.govOversized(entry.path);
        continue;
      }
      const actual = computeGovernanceSha256(content);
      if (actual !== entry.sha256) {
        g.govDrift(entry.path, entry.sha256, actual);
      }
      continue;
    }
    g.govMissing(entry.path);
  }
  return buildManifestVerdict(
    manifest,
    baseManifestDigest,
    input.baseManifest?.governanceFiles !== undefined,
    violations
  );
};

export const decodeContractLockManifest = Rp.makeManifestDecoder(
  ContractLockManifest,
  GovernanceFileLock,
  hub.hasForbiddenManifest
);

const decodeManifestChecked = (
  raw: string
): Result.Result<ContractLockManifest, string> => {
  const parsed = parseStrictJson(raw);
  return Rp.finishDecodeManifest(parsed, decodeContractLockManifest);
};

export const decodeContractLockManifestJson = (
  raw: string
): Result.Result<ContractLockManifest, string> =>
  Buffer.byteLength(raw, "utf8") > MAX_CONTRACT_LOCK_MANIFEST_BYTES
    ? Result.fail(
        `ContractLockManifest exceeds maximum size of ${String(MAX_CONTRACT_LOCK_MANIFEST_BYTES)} bytes`
      )
    : decodeManifestChecked(raw);

export const evaluateContractLockJson = (raw: string): ContractLockVerdict => {
  const parsed = parseStrictJson(raw);
  return Rp.finishEvaluateJson(
    parsed,
    hub,
    ContractLockGateInput,
    evaluateContractLock
  );
};
