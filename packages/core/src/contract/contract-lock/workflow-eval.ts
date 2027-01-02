import * as Rec from "effect/Record";

import { evalOps as Eh } from "./eval-helpers.ts";
import * as Gl from "./graph-limits.ts";
import type {
  WorkflowContractRule,
  WorkflowStepOrderRule,
} from "./manifest-schema.ts";
import {
  type CheckOrderInput,
  type CheckPermInput,
  type EvalWfInput,
  reporterOps as Rp,
} from "./reporters.ts";
import * as Rl from "./rules.ts";
import * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";

const { isJsonObj } = Gl;
const { hasOwn, isPinnedUsesRef, matchGlob } = Gl.graphOps;
const { findMatchingIndices, runWorkflowPins, stepHitsForJob } = Rl.ruleOps;
const { permRank } = Sc;
const { vMsg: vm } = V;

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

export const evaluateWorkflowRule = (
  input: EvalWfInput<WorkflowContractRule>
) => {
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
