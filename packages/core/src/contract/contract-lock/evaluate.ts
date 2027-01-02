import { Buffer } from "node:buffer";

import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import { parseStrictJson } from "../strict-json.ts";
import type { Sha256Digest as H } from "../text.ts";
import { evalOps as Eh } from "./eval-helpers.ts";
import * as Gl from "./graph-limits.ts";
import { diffContractLockManifests } from "./manifest-diff.ts";
import {
  computeGovernanceSha256,
  ContractLockGateInput,
  ContractLockManifest,
  GovernanceFileLock,
  hub,
  manifestSchemaOps,
  type WorkflowContractRule,
} from "./manifest-schema.ts";
import { reporterOps as Rp } from "./reporters.ts";
import * as Rl from "./rules.ts";
import type * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";
import { evaluateWorkflowRule } from "./workflow-eval.ts";

const { delegatedConditions } = manifestSchemaOps;

const { MAX_CONTRACT_LOCK_MANIFEST_BYTES, MAX_GOVERNANCE_FILE_BYTES } = Gl;
const { buildManifestVerdict } = Rl.ruleOps;
const { vMsg: vm } = V;
type ContractLockFinding = Sc.ContractLockFinding;
type ContractLockVerdict = Sc.ContractLockVerdict;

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
