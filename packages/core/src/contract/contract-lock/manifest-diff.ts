import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

import {
  ContractLockManifest,
  hub,
  manifestSchemaOps,
  type WorkflowStepOrderRule,
} from "./manifest-schema.ts";
import { type CheckMonoInput, reporterOps as Rp } from "./reporters.ts";
import * as Rl from "./rules.ts";
import * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";

const { delegatedConditions } = manifestSchemaOps;

const { buildManifestVerdict } = Rl.ruleOps;
const { permRank, selectorKey } = Sc;
const { vMsg: vm } = V;
type ContractLockFinding = Sc.ContractLockFinding;
type ContractLockVerdict = Sc.ContractLockVerdict;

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
