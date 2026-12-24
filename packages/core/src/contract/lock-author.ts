import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  computeInvariantOracleDigest,
  evaluateContractLock,
  GITHUB_PERMISSION_SCOPES,
  type LockedInvariantEntry,
  lockedJobsOf,
  lockedStepsOf,
  makeContractLockManifest,
  type ObservedInvariant,
  PermissionLevel,
  type PermissionMap,
  stepMatches,
  type WorkflowContractRule,
  type WorkflowGateStepRule,
} from "./contract-lock.ts";
import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { ignoredFailures, makeWorkflowPins } from "./workflow-pins.ts";
import { parseWorkflowYaml } from "./workflow-yaml.ts";

type JsonRecord = Readonly<Record<string, S.Json>>;
const isRecord = (v: unknown): v is JsonRecord =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const keysOf = (v: JsonRecord): ReadonlyArray<string> => Rec.keys(v);
const recordAt = (from: JsonRecord, key: string): JsonRecord | undefined => {
  const value = Rec.has(from, key) ? from[key] : undefined;
  return isRecord(value) ? value : undefined;
};

export interface WorkflowSource {
  readonly path: string;
  readonly yaml: string;
  readonly localFiles?: Rec.ReadonlyRecord<string, string>;
  readonly allowContinueOnError?: boolean;
}

const parseJobs = (source: WorkflowSource) => {
  const parsed = parseWorkflowYaml(source.yaml);
  if (Result.isFailure(parsed))
    return Result.fail(
      `${source.path} line ${String(parsed.failure.line)}: ${parsed.failure.message}`
    );
  const doc: unknown = parsed.success;
  const jobs = isRecord(doc) ? recordAt(doc, "jobs") : undefined;
  if (!isRecord(doc) || jobs === undefined)
    return Result.fail(`${source.path} defines no jobs`);
  const ignored = ignoredFailures(jobs);
  return ignored.length > 0 && source.allowContinueOnError !== true
    ? Result.fail(
        `${source.path} uses continue-on-error in ${Arr.join(ignored, ", ")}. Remove it, or allow it explicitly to pin it`
      )
    : Result.succeed({ doc, jobs });
};

const permissionsOf = (raw: S.Json | undefined): PermissionMap => {
  if (raw === "read-all" || raw === "write-all")
    return Rec.fromEntries(
      Arr.map(
        GITHUB_PERMISSION_SCOPES,
        (scope) => [scope, raw === "read-all" ? "read" : "write"] as const
      )
    );
  return isRecord(raw) ? Rec.filter(raw, S.is(PermissionLevel)) : {};
};

const gatesOf = (
  id: string,
  job: S.Json
): ReadonlyArray<WorkflowGateStepRule> => {
  const listed = isRecord(job) ? job["steps"] : undefined;
  const steps: ReadonlyArray<unknown> = Arr.isArray(listed) ? listed : [];
  const selectors = Arr.flatMap(steps, (step): Array<WorkflowGateStepRule> => {
    if (!isRecord(step)) return [];
    const { name, run } = step;
    if (typeof name === "string" && name !== "")
      return [{ job: id, stepName: name }];
    return typeof run === "string" && run !== ""
      ? [{ job: id, runIncludes: run }]
      : [];
  });
  return Arr.filter(
    selectors,
    (selector) =>
      Arr.filter(steps, (step) => stepMatches({ step, selector })).length === 1
  );
};

const accept = (
  source: WorkflowSource,
  rule: WorkflowContractRule
): Result.Result<WorkflowContractRule, string> => {
  const manifest = makeContractLockManifest({ workflows: [rule] });
  if (Result.isFailure(manifest)) return Result.fail(manifest.failure.message);
  const { violations } = evaluateContractLock({
    manifest: manifest.success,
    workflows: { [source.path]: source.yaml },
    localFiles: source.localFiles ?? {},
  });
  const [locked] = manifest.success.workflows;
  return violations.length > 0 || locked === undefined
    ? Result.fail(
        `cannot lock ${source.path}: ${Arr.join(
          Arr.map(violations, (v) => `[${v.code}] ${v.message}`),
          "; "
        )}`
      )
    : Result.succeed(locked);
};

export const pinWorkflow = ({
  source,
  rule,
}: {
  readonly source: WorkflowSource;
  readonly rule: WorkflowContractRule;
}): Result.Result<WorkflowContractRule, string> =>
  Result.map(parseJobs(source), ({ doc, jobs }) => ({
    ...rule,
    pins: makeWorkflowPins({
      doc,
      jobs,
      lockedJobs: lockedJobsOf(rule),
      lockedSteps: lockedStepsOf(rule),
      files: source.localFiles ?? {},
      matches: stepMatches,
    }),
  }));

export const lockWorkflow = (
  source: WorkflowSource & { readonly id: string }
): Result.Result<WorkflowContractRule, string> =>
  Result.flatMap(parseJobs(source), ({ doc, jobs }) => {
    const has = (from: unknown, key: string) =>
      isRecord(from) && Rec.has(from, key) && from[key] !== null;
    const { concurrency } = doc;
    const group = isRecord(concurrency) ? concurrency["group"] : concurrency;
    const cancel = isRecord(concurrency)
      ? concurrency["cancel-in-progress"]
      : undefined;
    const ids = Arr.sort(keysOf(jobs), Order.String);
    const rule: WorkflowContractRule = {
      id: source.id,
      path: source.path,
      maxPermissions: permissionsOf(doc["permissions"]),
      jobMaxPermissions: Rec.map(jobs, (job) =>
        permissionsOf(
          isRecord(job) && has(job, "permissions")
            ? job["permissions"]
            : doc["permissions"]
        )
      ),
      requireExplicitWorkflowPermissions: has(doc, "permissions"),
      requireExplicitJobPermissions: Arr.every(ids, (id) =>
        has(jobs[id] ?? null, "permissions")
      ),
      requiredConcurrencyGroupPatterns:
        typeof group === "string" && Str.trim(group) !== "" ? [group] : [],
      ...(typeof cancel === "boolean" ||
      (typeof cancel === "string" && cancel !== "")
        ? { requireCancelInProgress: cancel }
        : {}),
      requirePinnedActionShas: true,
      requiredJobs: ids,
      requiredGateSteps: Arr.flatMap(ids, (id) =>
        gatesOf(id, jobs[id] ?? null)
      ),
    };
    return Result.flatMap(pinWorkflow({ source, rule }), (pinned) => {
      const strict = accept(source, pinned);
      return Result.isSuccess(strict)
        ? strict
        : Result.mapError(
            accept(source, { ...pinned, requirePinnedActionShas: false }),
            () => strict.failure
          );
    });
  });

const SCRIPT_ID = "script:";
const scriptDescription = (name: string): string =>
  `Package script ${name} keeps its exact command.`;
export const lockedScriptName = (
  invariant: LockedInvariantEntry
): string | undefined => {
  const name = Str.slice(SCRIPT_ID.length)(invariant.id);
  return Str.startsWith(SCRIPT_ID)(invariant.id) &&
    invariant.category === "workflow" &&
    invariant.sourcePath === "package.json" &&
    invariant.minAssertions === 1 &&
    invariant.description === scriptDescription(name)
    ? name
    : undefined;
};

export const lockPackageScript = (input: {
  readonly name: string;
  readonly packageJson: string;
}): Result.Result<
  {
    readonly entry: LockedInvariantEntry;
    readonly observed: ObservedInvariant;
  },
  string
> => {
  const parsed = parseStrictJson(input.packageJson);
  if (Result.isFailure(parsed))
    return Result.fail(`package.json: ${parsed.failure.message}`);
  const scripts = isRecord(parsed.success)
    ? recordAt(parsed.success, "scripts")
    : undefined;
  const command =
    scripts !== undefined && Rec.has(scripts, input.name)
      ? scripts[input.name]
      : undefined;
  if (typeof command !== "string")
    return Result.fail(`package.json has no script '${input.name}'`);
  const id = `${SCRIPT_ID}${input.name}`;
  const category = "workflow";
  const oracleDigest = computeInvariantOracleDigest({
    id,
    category,
    oracleText: canonicalJson(command),
  });
  const shared = { id, category, oracleDigest, sourcePath: "package.json" };
  return Result.succeed({
    entry: {
      ...shared,
      category,
      minAssertions: 1,
      description: scriptDescription(input.name),
    },
    observed: { ...shared, category, assertions: 1, passed: true },
  });
};

const DISCLOSED = new Set<string>([
  "neutralized-gate-command",
  "unpinned-shell",
  "unpinned-triggers",
]);
export const lockNotes = ({
  source,
  rule,
}: {
  readonly source: WorkflowSource;
  readonly rule: WorkflowContractRule;
}): ReadonlyArray<string> => {
  const { pins: _, ...unpinned } = rule;
  const manifest = makeContractLockManifest({ workflows: [unpinned] });
  if (Result.isFailure(manifest)) return [manifest.failure.message];
  const { violations } = evaluateContractLock({
    manifest: manifest.success,
    workflows: { [source.path]: source.yaml },
    localFiles: source.localFiles ?? {},
  });
  return [
    ...(rule.requirePinnedActionShas
      ? []
      : [`${source.path} uses actions that are not pinned to a commit`]),
    ...Arr.flatMap(violations, (v) =>
      DISCLOSED.has(v.code) ? [`locked as it is now: ${v.message}`] : []
    ),
  ];
};
