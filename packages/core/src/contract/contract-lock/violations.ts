import { Buffer } from "node:buffer";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { digestOf, type Sha256Digest as H, kit, strict } from "../text.ts";
import type { StepSelector } from "../workflow-pins.ts";
import * as Gl from "./graph-limits.ts";
import * as Sc from "./schema.ts";

const { sortBy } = kit;
const { Struct: St, Array: A, Literal: L, optionalKey: Opt } = S;
const { Record: R } = S;

const vMsg = {
  missingPerm: (scopeLabel: string) =>
    `${scopeLabel} missing explicit permissions declaration`,
  invalidPermMapping: (scopeLabel: string) =>
    `${scopeLabel} permissions must be a mapping`,
  invalidPermLevel: (scopeLabel: string, scope: string, level: S.Json) =>
    `${scopeLabel} permission ${scope} has invalid level ${Gl.jsonText(level)}`,
  permEscalation: (
    scopeLabel: string,
    scope: string,
    level: string,
    maxLevel: string
  ) =>
    `${scopeLabel} grants ${scope}: ${level}, exceeding upper bound ${maxLevel}`,
  permBoundRaised: (
    label: string,
    scope: string,
    baseLevel: string,
    headLevel: string
  ) =>
    `${label} permission bound raised for ${scope}: ${baseLevel} -> ${headLevel}`,
  missingOrder: (where: string, label: string) =>
    `${where} has no step matching ${label}`,
  dupOrder: (where: string, count: number, label: string) =>
    `${where} has ${String(count)} steps matching ${label}, expected exactly one`,
  orderViolation: (
    where: string,
    idx: number,
    label: string,
    prevIdx: number,
    prevLabel: string
  ) =>
    `${where} step ${String(idx)} matching ${label} must come after step ${String(prevIdx)} matching ${prevLabel}`,
  groupMismatch: (path: string, groupVal: string, pat: string) =>
    `Workflow ${path} concurrency.group '${groupVal}' does not satisfy required pattern '${pat}'`,
  cancelMismatch: (
    path: string,
    expected: boolean | string,
    actual: S.Json | undefined
  ) =>
    `Workflow ${path} concurrency.cancel-in-progress expected ${String(expected)}, got ${Gl.jsonText(actual)}`,
  missingJob: (path: string, reqJob: string) =>
    `Workflow ${path} missing required job '${reqJob}'`,
  unpinnedJob: (path: string, jobId: string, jobUses: S.Json) =>
    `Workflow ${path} job '${jobId}' uses unpinned ref: ${Gl.jsonText(jobUses)}`,
  unpinnedStep: (path: string, jobId: string, idx: number, uses: S.Json) =>
    `Workflow ${path} job '${jobId}' step ${String(idx)} uses unpinned action: ${Gl.jsonText(uses)}`,
  missingGate: (path: string, job: string) =>
    `Workflow ${path} job '${job}' missing required gate step`,
  wfDeleted: (id: string) => `Locked workflow rule deleted: ${id}`,
  pinWeakened: (id: string) => `requirePinnedActionShas weakened for ${id}`,
  patDropped: (id: string, pat: string) =>
    `Required concurrency.group pattern dropped from ${id}: ${pat}`,
  jobDropped: (id: string, job: string) =>
    `Required job dropped from ${id}: ${job}`,
  orderDropped: (id: string, job: string) =>
    `Required step order dropped or weakened in ${id} job ${job}`,
  delegatedAdded: (id: string, wfId: string) =>
    `New invariant ${id} would let ${wfId} accept a condition that the base lock refuses`,
  invDeleted: (id: string) => `Locked invariant deleted or renamed: ${id}`,
  invOracleAltered: (id: string) =>
    `Locked invariant ${id} oracleDigest altered`,
  invMinAssertions: (id: string, b: number, h: number) =>
    `Locked invariant ${id} minAssertions lowered: ${String(b)} -> ${String(h)}`,
  govDeleted: (path: string) =>
    `Locked governance file removed from manifest: ${path}`,
  govDigestChanged: (path: string, b: string, h: string) =>
    `Locked governance file digest changed for ${path}: ${b} -> ${h}`,
  sourceMissing: (id: string, sourcePath: string) =>
    `Invariant ${id} names a source file that does not exist: ${sourcePath}`,
  obsMissing: (id: string) =>
    `Locked invariant missing or renamed in head observations: ${id}`,
  obsFailed: (id: string) => `Locked invariant failed: ${id}`,
  obsOracleMismatch: (id: string, exp: string, got: string) =>
    `Locked invariant ${id} oracleDigest mismatch: expected ${exp}, got ${got}`,
  obsAssertions: (id: string, got: number | undefined, min: number) =>
    `Locked invariant ${id} assertions ${String(got ?? 0)} < required minimum ${String(min)}`,
  govDrift: (path: string, exp: string, got: string) =>
    `Locked governance file digest drift for ${path}: expected ${exp}, got ${got}`,
  govOversized: (path: string) =>
    `Locked governance file exceeds size cap of ${String(Gl.MAX_GOVERNANCE_FILE_BYTES)} bytes: ${path}`,
  govMissing: (path: string) => `Locked governance file missing: ${path}`,
};

const pushFinding = (
  violations: Array<Sc.ContractLockFinding>,
  code: Sc.ContractLockViolationCode,
  target: string,
  message: string,
  detail?: string
): void => {
  violations.push(
    detail === undefined
      ? { code, target, message }
      : { code, target, detail, message }
  );
};

type T = S.Top;
type GovEntry = { readonly path: string; readonly sha256: string };
type WfInputBase = {
  readonly id: string;
  readonly requiredJobs?: ReadonlyArray<string>;
  readonly requiredConcurrencyGroupPatterns?: ReadonlyArray<string>;
  readonly requiredGateSteps?: ReadonlyArray<Sc.WorkflowGateStepRule>;
};
type NormalizedWf<W extends WfInputBase> = Omit<
  W,
  "requiredJobs" | "requiredConcurrencyGroupPatterns"
> & {
  readonly requiredJobs: ReadonlyArray<string>;
  readonly requiredConcurrencyGroupPatterns: ReadonlyArray<string>;
  readonly requiredGateSteps?: ReadonlyArray<Sc.WorkflowGateStepRule>;
};

const makeGateInputSchema = <M extends T, GC extends T, GS extends T>(
  manifest: M,
  governanceFileContents: GC,
  governanceFileStatuses: GS
) =>
  St({
    schemaVersion: Opt(L(Gl.CONTRACT_LOCK_SCHEMA_VERSION)),
    manifest,
    baseManifest: Opt(manifest),
    workflows: Opt(R(Sc.ContractRepoPath, S.String)),
    localFiles: Opt(R(Sc.ContractRepoPath, S.String)),
    sourcePaths: Opt(A(Sc.ContractRepoPath)),
    observedInvariants: Opt(A(Sc.ObservedInvariant)),
    governanceFileContents: Opt(governanceFileContents),
    governanceFileStatuses: Opt(governanceFileStatuses),
  });

const computeDigestFromParts = <W, G extends GovEntry>(
  input: {
    readonly schemaVersion: typeof Gl.CONTRACT_LOCK_SCHEMA_VERSION;
    readonly workflows: ReadonlyArray<W>;
    readonly invariants: ReadonlyArray<Sc.LockedInvariantEntry>;
    readonly governanceFiles?: ReadonlyArray<G> | undefined;
  },
  canonicalWf: (w: W) => ReadonlyArray<S.Json>
): H =>
  digestOf("contract-lock/1", [
    input.schemaVersion,
    Arr.map(input.workflows, canonicalWf),
    Arr.map(input.invariants, (inv) => [
      inv.id,
      inv.category,
      inv.oracleDigest,
      inv.sourcePath,
      inv.minAssertions,
      inv.description,
    ]),
    ...(input.governanceFiles === undefined
      ? []
      : [Arr.map(input.governanceFiles, (g) => [g.path, g.sha256])]),
  ]);

const buildManifestResult = <W extends WfInputBase, G extends GovEntry, M, MI>(
  input: {
    readonly workflows?: ReadonlyArray<W>;
    readonly invariants?: ReadonlyArray<Sc.LockedInvariantEntry>;
    readonly governanceFiles?: ReadonlyArray<G>;
  },
  schema: S.Codec<M, MI>,
  computeDigest: (body: {
    readonly schemaVersion: typeof Gl.CONTRACT_LOCK_SCHEMA_VERSION;
    readonly workflows: ReadonlyArray<NormalizedWf<W>>;
    readonly invariants: ReadonlyArray<Sc.LockedInvariantEntry>;
    readonly governanceFiles?: ReadonlyArray<G> | undefined;
  }) => H
): Result.Result<M, S.SchemaError> => {
  const workflows: ReadonlyArray<NormalizedWf<W>> = sortBy(
    Arr.map(input.workflows ?? [], (w) => ({
      ...w,
      requiredJobs: Arr.dedupe(Arr.sort(w.requiredJobs ?? [], Order.String)),
      requiredConcurrencyGroupPatterns: Arr.dedupe(
        Arr.sort(w.requiredConcurrencyGroupPatterns ?? [], Order.String)
      ),
      ...(w.requiredGateSteps === undefined
        ? {}
        : { requiredGateSteps: sortBy(w.requiredGateSteps, Sc.gateStepKey) }),
    })),
    (w) => w.id
  );
  const invariants = sortBy(input.invariants ?? [], (i) => i.id);
  const governanceFiles =
    input.governanceFiles === undefined
      ? undefined
      : sortBy(input.governanceFiles, (g) => g.path);
  const body = {
    schemaVersion: Gl.CONTRACT_LOCK_SCHEMA_VERSION,
    workflows,
    invariants,
    ...(governanceFiles === undefined ? {} : { governanceFiles }),
  };
  return S.decodeUnknownResult(schema)(
    { ...body, manifestDigest: computeDigest(body) },
    strict
  );
};

const orderDetail = (job: string, sequence: ReadonlyArray<StepSelector>) =>
  `${job}: ${Arr.join(Arr.map(sequence, Sc.describeSelector), " -> ")}`;

const checkNonAnchoredInvDiff = (
  bi: Sc.LockedInvariantEntry,
  hi: Sc.LockedInvariantEntry,
  violations: Array<Sc.ContractLockFinding>
): void => {
  if (hi.category !== bi.category)
    pushFinding(
      violations,
      "invariant-lock-weakened",
      bi.id,
      `Locked invariant ${bi.id} category changed: ${bi.category} -> ${hi.category}`
    );
  if (hi.sourcePath !== bi.sourcePath)
    pushFinding(
      violations,
      "invariant-lock-weakened",
      bi.id,
      `Locked invariant ${bi.id} sourcePath changed: ${bi.sourcePath} -> ${hi.sourcePath}`
    );
};

const checkNonAnchoredObsInv = (
  locked: Sc.LockedInvariantEntry,
  obs: Sc.ObservedInvariant,
  violations: Array<Sc.ContractLockFinding>
): void => {
  if (obs.category !== undefined && obs.category !== locked.category)
    pushFinding(
      violations,
      "locked-invariant-weakened",
      locked.id,
      `Locked invariant ${locked.id} category mismatch: expected ${locked.category}, got ${obs.category}`
    );
  if (obs.sourcePath !== undefined && obs.sourcePath !== locked.sourcePath)
    pushFinding(
      violations,
      "locked-invariant-weakened",
      locked.id,
      `Locked invariant ${locked.id} sourcePath mismatch: expected ${locked.sourcePath}, got ${obs.sourcePath}`
    );
};

type GateManifestPrecheckResult<M> =
  | { readonly ok: true; readonly manifest: M }
  | { readonly ok: false; readonly verdict: Sc.ContractLockVerdict };

const checkGateManifestPrecheck = <M extends S.Json, I>(args: {
  readonly input: { readonly manifest: unknown };
  readonly hasForbiddenGateInput: (v: unknown) => boolean;
  readonly govFindings: (
    v: unknown,
    t: string
  ) => ReadonlyArray<Sc.ContractLockFinding>;
  readonly schema: S.Codec<M, I>;
  readonly invalidVerdict: (t: string, m: string) => Sc.ContractLockVerdict;
  readonly invalidWithFindings: (
    f: ReadonlyArray<Sc.ContractLockFinding>
  ) => Sc.ContractLockVerdict;
}): GateManifestPrecheckResult<M> => {
  const err = Gl.graphOps.graphLimitError(args.input, "ContractLockGateInput");
  if (err !== undefined)
    return { ok: false, verdict: args.invalidVerdict("<manifest>", err) };
  if (args.hasForbiddenGateInput(args.input))
    return {
      ok: false,
      verdict: args.invalidVerdict(
        "<manifest>",
        "ContractLockGateInput contains forbidden key"
      ),
    };
  if (Gl.graphOps.manifestSizeExceeded(args.input.manifest))
    return {
      ok: false,
      verdict: args.invalidVerdict("<manifest>", Gl.manifestTooLargeMessage()),
    };
  const gov = args.govFindings(args.input.manifest, "<manifest>");
  if (gov.length > 0)
    return { ok: false, verdict: args.invalidWithFindings(gov) };
  const dec = S.decodeUnknownResult(args.schema)(
    Gl.canonicalizeKeys(args.input.manifest),
    strict
  );
  if (Result.isFailure(dec))
    return {
      ok: false,
      verdict: args.invalidVerdict(
        "<manifest>",
        `Invalid ContractLockManifest: ${dec.failure.message}`
      ),
    };
  if (
    Buffer.byteLength(canonicalJson(dec.success), "utf8") >
    Gl.MAX_CONTRACT_LOCK_MANIFEST_BYTES
  )
    return {
      ok: false,
      verdict: args.invalidVerdict("<manifest>", Gl.manifestTooLargeMessage()),
    };
  return { ok: true, manifest: dec.success };
};

const checkNonAnchoredManifestPrecheck = (
  value: unknown,
  hasForbiddenManifest: (v: unknown) => boolean,
  govEntryFindings: (v: unknown) => ReadonlyArray<Sc.ContractLockFinding>
): string | undefined => {
  const graphError = Gl.graphOps.graphLimitError(value);
  if (graphError !== undefined) return graphError;
  if (hasForbiddenManifest(value))
    return "ContractLockManifest contains forbidden key";
  if (Gl.graphOps.manifestSizeExceeded(value))
    return Gl.manifestTooLargeMessage();
  const govFindings = govEntryFindings(value);
  if (govFindings.length > 0)
    return Arr.join(
      Arr.map(govFindings, (f) => `${f.target}: ${f.message}`),
      "; "
    );
  return undefined;
};

const extractConcurrencyGroup = (
  concurrency: S.Json | undefined,
  path: string,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): { readonly present: boolean; readonly groupVal: string | null } => {
  if (concurrency === undefined || concurrency === null) {
    pushFinding(
      violations,
      "missing-concurrency",
      target,
      `Workflow ${path} missing required concurrency block`
    );
    return { present: false, groupVal: null };
  }
  let groupVal: S.Json | undefined;
  if (typeof concurrency === "string") groupVal = concurrency;
  else if (Gl.isJsonObj(concurrency)) groupVal = concurrency["group"];
  if (typeof groupVal !== "string" || Str.trim(groupVal) === "") {
    pushFinding(
      violations,
      "missing-concurrency",
      target,
      `Workflow ${path} missing concurrency.group string`
    );
    return { present: true, groupVal: null };
  }
  return { present: true, groupVal };
};

const extractWorkflowJobs = (
  doc: S.JsonObject,
  path: string,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): S.JsonObject | null => {
  const jobs = doc["jobs"];
  if (!Gl.isJsonObj(jobs) || Gl.objKeys(jobs).length === 0) {
    pushFinding(
      violations,
      "missing-required-job",
      target,
      `Workflow ${path} defines no jobs`
    );
    return null;
  }
  return jobs;
};

const jobPermBound = (
  jobMaxPermissions: Rec.ReadonlyRecord<string, Sc.PermissionMap> | undefined,
  maxPermissions: Sc.PermissionMap,
  jobId: string
): Sc.PermissionMap =>
  jobMaxPermissions !== undefined && Rec.has(jobMaxPermissions, jobId)
    ? (jobMaxPermissions[jobId] ?? maxPermissions)
    : maxPermissions;

const checkGateStepMissingJob = (
  jobs: S.JsonObject,
  gateJob: string,
  path: string,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): S.JsonObject | null => {
  const jobVal = jobs[gateJob];
  if (!Gl.isJsonObj(jobVal)) {
    pushFinding(
      violations,
      "missing-required-gate",
      target,
      `Workflow ${path} missing job '${gateJob}' for required gate step`,
      gateJob
    );
    return null;
  }
  return jobVal;
};

const checkDroppedGateSteps = (
  bwId: string,
  bwGates: ReadonlyArray<Sc.WorkflowGateStepRule> | undefined,
  hwGates: ReadonlyArray<Sc.WorkflowGateStepRule> | undefined,
  violations: Array<Sc.ContractLockFinding>
): void => {
  const headGateKeys = new Set(Arr.map(hwGates ?? [], Sc.gateStepKey));
  for (const gate of bwGates ?? [])
    if (!headGateKeys.has(Sc.gateStepKey(gate)))
      pushFinding(
        violations,
        "workflow-lock-weakened",
        bwId,
        `Required gate step dropped from ${bwId} job ${gate.job}`,
        gate.job
      );
};

const pushPinFindings = (
  path: string,
  target: string,
  findings: ReadonlyArray<{
    readonly code: Sc.ContractLockViolationCode;
    readonly detail?: string | undefined;
    readonly message: string;
  }>,
  violations: Array<Sc.ContractLockFinding>
): void => {
  for (const { code, detail, message } of findings)
    pushFinding(
      violations,
      code,
      target,
      `Workflow ${path}: ${message}`,
      detail
    );
};

const pushLoosenedPinFindings = (
  bwId: string,
  loosened: ReadonlyArray<string>,
  violations: Array<Sc.ContractLockFinding>
): void => {
  for (const detail of loosened)
    pushFinding(
      violations,
      "workflow-lock-weakened",
      bwId,
      `Pinned ${detail} dropped or changed in ${bwId}`,
      detail
    );
};

export const violationOps = {
  buildManifestResult,
  checkDroppedGateSteps,
  checkGateManifestPrecheck,
  checkGateStepMissingJob,
  checkNonAnchoredInvDiff,
  checkNonAnchoredManifestPrecheck,
  checkNonAnchoredObsInv,
  computeDigestFromParts,
  extractConcurrencyGroup,
  extractWorkflowJobs,
  jobPermBound,
  makeGateInputSchema,
  orderDetail,
  pushFinding,
  pushLoosenedPinFindings,
  pushPinFindings,
  vMsg,
};
