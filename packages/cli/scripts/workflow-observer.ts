import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

export const WORKFLOW_PATH = ".github/workflows/ready.yml";
export const LOCK_PATH = ".github/contract-lock.json";
export const PROPAGATION_ID = "ready-failure-propagation";
const AGGREGATE_JOB = "ready";

type JsonRecord = Readonly<Record<string, Schema.Json>>;
const isRecord = (v: unknown): v is JsonRecord =>
  Predicate.isObject(v) && !Arr.isArray(v);
const recordAt = (from: JsonRecord, key: string): JsonRecord => {
  const value = from[key];
  return isRecord(value) ? value : {};
};
const recordsAt = (
  from: JsonRecord,
  key: string
): ReadonlyArray<JsonRecord> => {
  const value = from[key];
  return Arr.isArray(value) ? Arr.filter(value, isRecord) : [];
};

const without = (from: JsonRecord, keys: ReadonlyArray<string>): JsonRecord =>
  Rec.filter(from, (_, key) => !Arr.contains(keys, key));

const projectStep = (step: JsonRecord): Schema.Json => ({
  ...step,
  uses:
    typeof step["uses"] === "string" ? Str.split("@")(step["uses"])[0] : null,
});

const projectJob = (job: JsonRecord): Schema.Json => ({
  ...without(job, ["timeout-minutes"]),
  steps: Arr.map(recordsAt(job, "steps"), projectStep),
});

const suppressesFailure = (node: JsonRecord): boolean =>
  Rec.has(node, "continue-on-error");

const propagates = (jobs: JsonRecord): boolean => {
  const aggregate = recordAt(jobs, AGGREGATE_JOB);
  const needs = aggregate["needs"];
  const required = Arr.filter(Rec.keys(jobs), (id) => id !== AGGREGATE_JOB);
  return (
    required.length > 0 &&
    aggregate["if"] === "always()" &&
    Arr.isArray(needs) &&
    Arr.every(required, (id) => Arr.contains(needs, id)) &&
    Arr.every(Rec.keys(jobs), (id) => {
      const job = recordAt(jobs, id);
      return (
        !suppressesFailure(job) &&
        !Arr.some(recordsAt(job, "steps"), suppressesFailure)
      );
    })
  );
};

export const observeWorkflow = (
  yaml: string
): Result.Result<C.ObservedInvariant, string> => {
  const parsed = C.parseWorkflowYaml(yaml);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const doc = parsed.success;
  if (!isRecord(doc)) return Result.fail("workflow root is not a mapping");
  const jobs = recordAt(doc, "jobs");
  const projection: Schema.Json = {
    ...without(doc, ["env"]),
    env: Rec.keys(recordAt(doc, "env")),
    jobs: Rec.map(jobs, (_, id) => projectJob(recordAt(jobs, id))),
  };
  const steps = Arr.flatMap(Rec.keys(jobs), (id) =>
    recordsAt(recordAt(jobs, id), "steps")
  );
  return Result.succeed({
    id: PROPAGATION_ID,
    category: "workflow",
    oracleDigest: C.computeInvariantOracleDigest({
      id: PROPAGATION_ID,
      category: "workflow",
      oracleText: C.canonicalJson(projection),
    }),
    sourcePath: WORKFLOW_PATH,
    assertions: Rec.keys(jobs).length + steps.length,
    passed: propagates(jobs),
  });
};

export const relock = ({
  manifest,
  observed,
}: {
  readonly manifest: C.ContractLockManifest;
  readonly observed: C.ObservedInvariant;
}): Result.Result<C.ContractLockManifest, string> => {
  if (!observed.passed)
    return Result.fail(`${observed.id} does not hold, so it cannot be locked`);
  const locked = Arr.some(manifest.invariants, (i) => i.id === observed.id);
  if (!locked) return Result.fail(`${observed.id} is not a locked invariant`);
  return Result.mapError(
    C.makeContractLockManifest({
      workflows: manifest.workflows,
      invariants: Arr.map(manifest.invariants, (i) =>
        i.id === observed.id
          ? {
              ...i,
              oracleDigest: observed.oracleDigest,
              minAssertions: observed.assertions ?? i.minAssertions,
            }
          : i
      ),
    }),
    (e) => e.message
  );
};
