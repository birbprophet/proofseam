import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type Sha256Digest as H,
  kit,
  WellFormedString as NE,
  strictlySortedStrings,
} from "../text.ts";
import {
  checkWorkflowPins,
  type LockedStep,
  type StepSelector,
  WorkflowPins,
} from "../workflow-pins.ts";
import { evalOps as Eh } from "./eval-helpers.ts";
import * as Gl from "./graph-limits.ts";
import * as Sc from "./schema.ts";
import { violationOps as V } from "./violations.ts";

const { Struct: St, Array: A, Literal: L, optionalKey: Opt } = S;
const { Boolean: B, Union: U, Record: R } = S;

export interface WorkflowLike {
  readonly id: string;
  readonly path: string;
  readonly maxPermissions: Sc.PermissionMap;
  readonly jobMaxPermissions?:
    | Rec.ReadonlyRecord<string, Sc.PermissionMap>
    | undefined;
  readonly requireExplicitWorkflowPermissions: boolean;
  readonly requireExplicitJobPermissions: boolean;
  readonly requiredConcurrencyGroupPatterns: ReadonlyArray<string>;
  readonly requireCancelInProgress?: boolean | string | undefined;
  readonly requirePinnedActionShas: boolean;
  readonly allowedLocalActions?: boolean | undefined;
  readonly requiredJobs: ReadonlyArray<string>;
  readonly requiredGateSteps?:
    | ReadonlyArray<Sc.WorkflowGateStepRule>
    | undefined;
  readonly requiredStepOrder?:
    | ReadonlyArray<{
        readonly job: string;
        readonly sequence: ReadonlyArray<StepSelector>;
      }>
    | undefined;
  readonly pins?: WorkflowPins | undefined;
}

export const makeGovStatusSchema = <GS extends S.Top>(govSha: GS) =>
  U([
    St({ status: L("present"), sha256: govSha }),
    St({ status: L("missing") }),
    St({ status: L("symlink-escape"), message: Opt(NE) }),
    St({ status: L("unreadable"), message: Opt(NE) }),
    St({ status: L("oversized"), message: Opt(NE) }),
  ]);

export const makeWorkflowRuleSchema = <SO extends S.Top>(stepOrder: SO) =>
  St({
    id: NE,
    path: Sc.ContractRepoPath,
    maxPermissions: Sc.PermissionMap,
    jobMaxPermissions: Opt(R(NE, Sc.PermissionMap)),
    requireExplicitWorkflowPermissions: B,
    requireExplicitJobPermissions: B,
    requiredConcurrencyGroupPatterns: A(NE),
    requireCancelInProgress: Opt(U([B, NE])),
    requirePinnedActionShas: B,
    allowedLocalActions: Opt(B),
    requiredJobs: A(NE),
    requiredGateSteps: Opt(A(Sc.WorkflowGateStepRule)),
    requiredStepOrder: Opt(S.NonEmptyArray(stepOrder)),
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

export const lockedStepsOf = (w: WorkflowLike): ReadonlyArray<LockedStep> => [
  ...(w.requiredGateSteps ?? []),
  ...Arr.flatMap(w.requiredStepOrder ?? [], ({ job, sequence }) =>
    Arr.map(sequence, (selector) => ({ job, ...selector }))
  ),
];

export const lockedJobsOf = (w: WorkflowLike): ReadonlyArray<string> =>
  Arr.dedupe([
    ...w.requiredJobs,
    ...Arr.map(lockedStepsOf(w), (step) => step.job),
    ...Arr.map(w.pins?.jobs ?? [], (pin) => pin.job),
    ...Arr.map(w.pins?.steps ?? [], (pin) => pin.job),
  ]);

const filterDelegatedIds = (
  rule: WorkflowLike,
  wfInvariants: ReadonlyArray<Sc.LockedInvariantEntry>
): ReadonlySet<string> => {
  const jobs = lockedJobsOf(rule);
  return new Set(
    Arr.filter(
      Arr.map(wfInvariants, (i) => i.id),
      (id) =>
        Arr.some(
          jobs,
          (job) => id === `job:${job}` || Str.startsWith(`step:${job}/`)(id)
        )
    )
  );
};

export const canonicalWorkflowHead = (
  w: WorkflowLike
): ReadonlyArray<S.Json> => [
  w.id,
  w.path,
  Sc.canonicalPermissionMap(w.maxPermissions),
  w.jobMaxPermissions === undefined
    ? null
    : Arr.map(
        Arr.sort(Rec.toEntries(w.jobMaxPermissions), Sc.byEntryKey),
        ([job, perms]) => [job, Sc.canonicalPermissionMap(perms)]
      ),
  w.requireExplicitWorkflowPermissions,
  w.requireExplicitJobPermissions,
  [...w.requiredConcurrencyGroupPatterns],
  w.requireCancelInProgress ?? null,
  w.requirePinnedActionShas,
  w.allowedLocalActions ?? true,
  [...w.requiredJobs],
  Arr.map(
    kit.sortBy(w.requiredGateSteps ?? [], Sc.gateStepKey),
    Sc.canonicalGateStep
  ),
];

const collectDupGovFindings = (
  rawManifest: unknown,
  onPath: (seen: Set<string>, duplicates: Set<string>, filePath: string) => void
): ReadonlyArray<Sc.ContractLockFinding> => {
  if (!Gl.isUnknownObj(rawManifest) || !Rec.has(rawManifest, "governanceFiles"))
    return [];
  const entries = rawManifest["governanceFiles"];
  if (!Arr.isArray(entries)) return [];
  const seen = new Set<string>();
  const duplicates = new Set<string>();
  for (const entry of entries) {
    if (!Gl.isUnknownObj(entry) || !Rec.has(entry, "path")) continue;
    const filePath = entry["path"];
    if (typeof filePath !== "string" || filePath === "") continue;
    onPath(seen, duplicates, filePath);
  }
  return Arr.map(Arr.sort([...duplicates], Order.String), (filePath) => ({
    code: "duplicate-governance-path" as const,
    target: filePath,
    message: `Duplicate governanceFiles path: ${filePath}`,
  }));
};

const stepHitsForJob = (
  jobs: S.JsonObject,
  job: string
): ReadonlyArray<unknown> => {
  const jobVal = Gl.graphOps.hasOwn(jobs, job) ? jobs[job] : undefined;
  const steps = Gl.isJsonObj(jobVal) ? jobVal["steps"] : undefined;
  return Arr.isArray(steps) ? steps : [];
};

const findMatchingIndices = (
  listed: ReadonlyArray<unknown>,
  selector: StepSelector
): ReadonlyArray<number> => {
  const hits: Array<number> = [];
  for (const [index, step] of listed.entries())
    if (Sc.schemaOps.matchesStep(step, selector)) hits.push(index);
  return hits;
};

const runWorkflowPins = (
  doc: S.JsonObject,
  jobs: S.JsonObject,
  rule: WorkflowLike,
  localFiles: Rec.ReadonlyRecord<string, string>,
  delegated: ReadonlySet<string>,
  allowLocal: boolean,
  target: string,
  violations: Array<Sc.ContractLockFinding>
): void => {
  V.pushPinFindings(
    rule.path,
    target,
    checkWorkflowPins({
      doc,
      jobs,
      pins: rule.pins,
      lockedJobs: lockedJobsOf(rule),
      lockedSteps: lockedStepsOf(rule),
      files: localFiles,
      checkLocal: allowLocal || !rule.requirePinnedActionShas,
      isPinnedRemote: rule.requirePinnedActionShas
        ? (uses) =>
            typeof uses === "string" &&
            Gl.graphOps.isPinnedUsesRef(uses, allowLocal)
        : undefined,
      delegated: (id) => delegated.has(id),
      matches: Sc.stepMatches,
    }),
    violations
  );
};

type HasManifestDigest = { readonly manifestDigest: H };

type DiffPairResult<M> =
  | { readonly ok: true; readonly base: M; readonly head: M }
  | { readonly ok: false; readonly verdict: Sc.ContractLockVerdict };

export const precheckDiffPair = <M extends HasManifestDigest, I>(args: {
  readonly base: unknown;
  readonly head: unknown;
  readonly hasForbidden: (v: unknown) => boolean;
  readonly govFindings: (
    v: unknown,
    t: string
  ) => ReadonlyArray<Sc.ContractLockFinding>;
  readonly schema: S.Codec<M, I>;
}): DiffPairResult<M> => {
  const baseRes = Eh.precheckManifestForDiff({
    raw: args.base,
    label: "Base ContractLockManifest",
    target: "<base-manifest>",
    hasForbidden: args.hasForbidden,
    govFindings: args.govFindings,
    schema: args.schema,
  });
  if (!baseRes.ok) return baseRes;
  const headRes = Eh.precheckManifestForDiff({
    raw: args.head,
    label: "Head ContractLockManifest",
    target: "<head-manifest>",
    baseDigest: baseRes.value.manifestDigest,
    hasForbidden: args.hasForbidden,
    govFindings: args.govFindings,
    schema: args.schema,
  });
  if (!headRes.ok) return headRes;
  return { ok: true, base: baseRes.value, head: headRes.value };
};

export const extractDelegatedJob = (id: string): string => {
  const [, job = ""] = /^(?:job|step):([^/]+)/u.exec(id) ?? [];
  return job;
};

export const evalWorkflowsAndUnpinned = <W extends WorkflowLike>(args: {
  readonly workflows: ReadonlyArray<W>;
  readonly invariants: ReadonlyArray<Sc.LockedInvariantEntry>;
  readonly baseInvariants: ReadonlyArray<Sc.LockedInvariantEntry>;
  readonly workflowMap: Rec.ReadonlyRecord<string, string>;
  readonly localFiles: Rec.ReadonlyRecord<string, string>;
  readonly unpinnedBase: ReadonlyMap<string, W>;
  readonly delegated: (
    r: W,
    inv: ReadonlyArray<Sc.LockedInvariantEntry>
  ) => ReadonlySet<string>;
  readonly evalRule: (input: {
    readonly rule: W;
    readonly rawYaml: string | undefined;
    readonly localFiles: Rec.ReadonlyRecord<string, string>;
    readonly delegated: ReadonlySet<string>;
    readonly violations: Array<Sc.ContractLockFinding>;
  }) => void;
  readonly violations: Array<Sc.ContractLockFinding>;
}): void => {
  for (const rule of args.workflows) {
    const rawYaml = Rec.has(args.workflowMap, rule.path)
      ? args.workflowMap[rule.path]
      : undefined;
    args.evalRule({
      rule,
      rawYaml,
      localFiles: args.localFiles,
      delegated: args.delegated(rule, args.invariants),
      violations: args.violations,
    });
    const before = args.unpinnedBase.get(rule.id);
    if (rule.pins === undefined || before === undefined) continue;
    const refused: Array<Sc.ContractLockFinding> = [];
    args.evalRule({
      rule: { ...before, path: rule.path },
      rawYaml,
      localFiles: args.localFiles,
      delegated: args.delegated(before, args.baseInvariants),
      violations: refused,
    });
    args.violations.push(
      ...Arr.filter(refused, (v) => v.code !== "unpinned-local-action")
    );
  }
};

type ManifestVerdictTarget = {
  readonly manifestDigest: H;
  readonly workflows: ReadonlyArray<{ readonly id: string }>;
  readonly invariants: ReadonlyArray<{ readonly id: string }>;
  readonly governanceFiles?:
    | ReadonlyArray<{ readonly path: string }>
    | undefined;
};

const buildManifestVerdict = <M extends ManifestVerdictTarget>(
  manifest: M,
  baseManifestDigest: H | undefined,
  baseHasGov: boolean,
  violations: ReadonlyArray<Sc.ContractLockFinding>
): Sc.ContractLockVerdict =>
  Sc.buildContractVerdict({
    manifestDigest: manifest.manifestDigest,
    baseManifestDigest,
    checkedWorkflows: Arr.map(manifest.workflows, (w) => w.id),
    checkedInvariants: Arr.map(manifest.invariants, (i) => i.id),
    checkedGovernanceFiles:
      manifest.governanceFiles === undefined && !baseHasGov
        ? undefined
        : Arr.map(manifest.governanceFiles ?? [], (g) => g.path),
    violations,
  });

export type MakeManifestInput<W extends WorkflowLike, G> = {
  readonly workflows?: ReadonlyArray<
    Omit<W, "requiredJobs" | "requiredConcurrencyGroupPatterns"> & {
      readonly requiredJobs?: ReadonlyArray<string>;
      readonly requiredConcurrencyGroupPatterns?: ReadonlyArray<string>;
    }
  >;
  readonly invariants?: ReadonlyArray<Sc.LockedInvariantEntry>;
  readonly governanceFiles?: ReadonlyArray<G>;
};

export const checkNonAnchoredManifestFilter = (m: {
  readonly workflows: ReadonlyArray<{ readonly id: string }>;
  readonly invariants: ReadonlyArray<{ readonly id: string }>;
  readonly governanceFiles?:
    | ReadonlyArray<{ readonly path: string }>
    | undefined;
}): string | undefined => {
  const gov = m.governanceFiles;
  if (
    m.workflows.length === 0 &&
    m.invariants.length === 0 &&
    (gov?.length ?? 0) === 0
  )
    return "contract lock manifest must lock at least one workflow, invariant, or governance file";
  if (!kit.keysSorted(m.workflows, (w) => w.id))
    return "workflow rules must be strictly sorted and unique by id";
  if (!kit.keysSorted(m.invariants, (i) => i.id))
    return "locked invariants must be strictly sorted and unique by id";
  if (gov !== undefined && !kit.keysSorted(gov, (g) => g.path))
    return "governanceFiles must be strictly sorted and unique by path";
  return undefined;
};

export const ruleOps = {
  buildManifestVerdict,
  collectDupGovFindings,
  filterDelegatedIds,
  findMatchingIndices,
  runWorkflowPins,
  stepHitsForJob,
};
