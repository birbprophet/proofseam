import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { Sha256Digest as H, kit, WellFormedString as NE } from "../text.ts";
import { canonicalPins } from "../workflow-pins.ts";
import * as Gl from "./graph-limits.ts";
import { type DigestInput, reporterOps as Rp } from "./reporters.ts";
import * as Rl from "./rules.ts";
import * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";

const { Struct: St, Array: A, Literal: L, optionalKey: Opt } = S;
const { sortBy, uniqueBy } = kit;
const {
  confinedPath,
  FORBIDDEN_OBJECT_KEYS,
  hasControlChar,
  MAX_GOVERNANCE_FILES,
} = Gl;
const { walkForbiddenKey } = Gl.graphOps;
const { collectDupGovFindings, filterDelegatedIds } = Rl.ruleOps;
const { canonicalSelector, selectorKey } = Sc;
type ContractLockFinding = Sc.ContractLockFinding;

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

export const hub = Rp.makeHub(
  hasForbiddenKey,
  GovernanceFileLock,
  duplicateGovernanceFindings
);

export const manifestSchemaOps = { delegatedConditions };
