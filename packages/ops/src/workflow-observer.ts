import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { parseViteTasks } from "./vite-tasks.ts";

export const LOCK_PATH = ".github/contract-lock.json";
export const LOCK_SOURCES = {
  workflow: ".github/workflows/ready.yml",
  checks: "toolchain.manifest.json",
  scripts: "package.json",
  tasks: "vite.config.ts",
} as const;
const AGGREGATE_JOB = "ready";
const HEAD_REF = "${{ github.event.pull_request.head.sha || github.sha }}";

type JsonRecord = Readonly<Record<string, Schema.Json>>;
const isRecord = (v: unknown): v is JsonRecord =>
  Predicate.isObject(v) && !Arr.isArray(v);
const recordAt = (from: JsonRecord, key: string): JsonRecord => {
  const value = Rec.has(from, key) ? from[key] : undefined;
  return isRecord(value) ? value : {};
};
const recordsAt = (
  from: JsonRecord,
  key: string
): ReadonlyArray<JsonRecord> => {
  const value = Rec.has(from, key) ? from[key] : undefined;
  return Arr.isArray(value) ? Arr.filter(value, isRecord) : [];
};
const without = (from: JsonRecord, keys: ReadonlyArray<string>): JsonRecord =>
  Rec.filter(from, (_, key) => !Arr.contains(keys, key));
const named = (
  items: ReadonlyArray<JsonRecord>,
  name: string
): JsonRecord | undefined => {
  const found = Arr.filter(items, (item) => item["name"] === name);
  return found.length === 1 ? found[0] : undefined;
};

interface Sources {
  readonly workflow: JsonRecord;
  readonly checks: JsonRecord;
  readonly scripts: JsonRecord;
  readonly tasks: JsonRecord;
}

const jobsOf = ({ workflow }: Sources) => recordAt(workflow, "jobs");
const ignoresFailure = (node: JsonRecord): boolean =>
  Rec.has(node, "continue-on-error");

const readsResult = (aggregate: JsonRecord, id: string): boolean =>
  Arr.some(recordsAt(aggregate, "steps"), (step) => {
    const { run } = step;
    return Arr.some(
      Rec.toEntries(recordAt(step, "env")),
      ([name, value]) =>
        value === `\${{ needs.${id}.result }}` &&
        typeof run === "string" &&
        Str.includes(`"$${name}"`)(run)
    );
  });

const propagates = (sources: Sources): boolean => {
  const jobs = jobsOf(sources);
  const aggregate = recordAt(jobs, AGGREGATE_JOB);
  const needs = aggregate["needs"];
  const required = Arr.filter(Rec.keys(jobs), (id) => id !== AGGREGATE_JOB);
  return (
    required.length > 0 &&
    aggregate["if"] === "always()" &&
    Arr.isArray(needs) &&
    Arr.every(required, (id) => Arr.contains(needs, id)) &&
    Arr.every(required, (id) => readsResult(aggregate, id)) &&
    Arr.every(Rec.keys(jobs), (id) => {
      const job = recordAt(jobs, id);
      return (
        !ignoresFailure(job) &&
        !Arr.some(recordsAt(job, "steps"), ignoresFailure)
      );
    })
  );
};

const isCheckout = (step: JsonRecord): boolean =>
  typeof step["uses"] === "string" &&
  Str.startsWith("actions/checkout@")(step["uses"]);
const checksOutHead = (step: JsonRecord): boolean => {
  const options = recordAt(step, "with");
  return (
    options["ref"] === HEAD_REF &&
    !Rec.has(options, "repository") &&
    !Rec.has(options, "path") &&
    !Rec.has(step, "if")
  );
};

const testsHead = (sources: Sources): boolean => {
  const { workflow } = sources;
  const triggers = recordAt(workflow, "on");
  const branches = recordAt(triggers, "push")["branches"];
  const schedules = recordsAt(triggers, "schedule");
  const jobs = jobsOf(sources);
  return (
    Rec.has(triggers, "pull_request") &&
    Rec.size(recordAt(triggers, "pull_request")) === 0 &&
    Rec.size(recordAt(triggers, "push")) === 1 &&
    Arr.isArray(branches) &&
    Arr.contains(branches, "main") &&
    schedules.length > 0 &&
    Arr.every(
      schedules,
      (entry) => typeof entry["cron"] === "string" && entry["cron"] !== ""
    ) &&
    !Rec.has(workflow, "defaults") &&
    Arr.every(Rec.keys(recordAt(workflow, "env")), (key) =>
      /^[A-Z]+(?:_[A-Z]+)*_VERSION$/u.test(key)
    ) &&
    Arr.every(Rec.keys(jobs), (id) => {
      const steps = recordsAt(recordAt(jobs, id), "steps");
      const [first] = steps;
      return (
        Arr.every(Arr.filter(steps, isCheckout), checksOutHead) &&
        (id === AGGREGATE_JOB || (first !== undefined && isCheckout(first)))
      );
    })
  );
};

const ORDERED_STEPS = [
  [
    "rust",
    "Start installing pinned Rust toolchain",
    "Finish installing pinned Rust toolchain and tools",
  ],
  ["rust", "Finish installing pinned Rust toolchain and tools", "Check Rust"],
  [
    "shards",
    "Start installing pinned Lean and minimal Rust toolchains",
    "Finish installing pinned Lean and minimal Rust toolchains",
  ],
  [
    "shards",
    "Finish installing pinned Lean and minimal Rust toolchains",
    "Prebuild Assay when the Lean cache misses",
  ],
  ["shards", "Prebuild Assay when the Lean cache misses", "Dogfood"],
  [
    "shards",
    "Prebuild Assay when the Lean cache misses",
    "Check formal models",
  ],
  ["shards", "Prebuild Assay when the Lean cache misses", "Check core MBT"],
  ["shards", "Prebuild Lean workspace", "Check Lean"],
] as const;
const runsInOrder = (sources: Sources): boolean =>
  Arr.every(ORDERED_STEPS, ([job, before, after]) => {
    const names = Arr.map(
      recordsAt(recordAt(jobsOf(sources), job), "steps"),
      (step) => step["name"]
    );
    const started = names.lastIndexOf(before);
    return started >= 0 && started < names.indexOf(after);
  });

const namesStepsOnce = (sources: Sources): boolean => {
  const jobs = jobsOf(sources);
  return Arr.every(Rec.keys(jobs), (id) => {
    const names = Arr.flatMap(
      recordsAt(recordAt(jobs, id), "steps"),
      ({ name }) => (name === undefined ? [] : [name])
    );
    return new Set(names).size === names.length;
  });
};

const stepLabel = ({ name, uses, run }: JsonRecord): Schema.Json => [
  name ?? null,
  typeof uses === "string" ? Str.split("@")(uses)[0] : null,
  name === undefined ? (run ?? null) : null,
];

interface Rule {
  readonly description: string;
  readonly holds: (sources: Sources) => boolean;
}
const RULES = new Map<string, Rule>([
  [
    "ready-failure-propagation",
    {
      description:
        "The ready job always runs, needs every other job, and reads its result, and no job or step ignores a failure.",
      holds: propagates,
    },
  ],
  [
    "ready-tests-head",
    {
      description:
        "Every pull request and push to main runs the workflow on its own head commit, without a default shell or extra workflow variables.",
      holds: testsHead,
    },
  ],
  [
    "ready-step-order",
    {
      description: `Steps run in order: ${Arr.join(
        Arr.map(
          ORDERED_STEPS,
          ([job, before, after]) => `${job}: ${before} -> ${after}`
        ),
        "; "
      )}.`,
      holds: runsInOrder,
    },
  ],
  [
    "ready-unique-steps",
    {
      description: "No job has two steps with the same name.",
      holds: namesStepsOnce,
    },
  ],
]);

type SourceKind = keyof typeof LOCK_SOURCES;
interface Locked {
  readonly source: SourceKind;
  readonly description: string;
  readonly find: (sources: Sources) => Schema.Json | undefined;
}
const lockedJob = (id: string): Locked => ({
  source: "workflow",
  description: `Job ${id} keeps its conditions, matrix, outputs, runner, environment, and exact sequence of steps.`,
  find: (sources) => {
    const jobs = jobsOf(sources);
    if (!Rec.has(jobs, id)) return undefined;
    const job = recordAt(jobs, id);
    return {
      ...without(job, [
        "name",
        "permissions",
        "timeout-minutes",
        ...(id === AGGREGATE_JOB ? ["needs"] : []),
      ]),
      steps: Arr.map(recordsAt(job, "steps"), stepLabel),
    };
  },
});
const lockedStep = (job: string, name: string): Locked => ({
  source: "workflow",
  description: `Step "${name}" of job ${job} keeps its exact command, condition, and environment.`,
  find: (sources) =>
    named(recordsAt(recordAt(jobsOf(sources), job), "steps"), name),
});
const lockedCheck = (group: string, name: string): Locked => ({
  source: "checks",
  description: `\`toolchain ${group}\` runs its ${name} check with the exact command.`,
  find: ({ checks }) =>
    named(recordsAt(recordAt(checks, group), "steps"), name),
});
const lockedScript = (name: string): Locked => ({
  source: "scripts",
  description: `Package script ${name} keeps its exact command.`,
  find: ({ scripts }) => {
    const all = recordAt(scripts, "scripts");
    return Rec.has(all, name) ? all[name] : undefined;
  },
});

const lockedTask = (name: string): Locked => ({
  source: "tasks",
  description: `Task ${name} keeps its exact definition.`,
  find: ({ tasks }) => (Rec.has(tasks, name) ? tasks[name] : undefined),
});

const lockedBy = (id: string): Locked | undefined => {
  const [, kind, scope = "", name = ""] =
    /^(job|step|check|script|task):([^/]+)(?:\/(.+))?$/u.exec(id) ?? [];
  if (kind === "step") return lockedStep(scope, name);
  if (kind === "check") return lockedCheck(scope, name);
  if (name !== "") return undefined;
  if (kind === "job") return lockedJob(scope);
  if (kind === "task") return lockedTask(scope);
  return kind === "script" ? lockedScript(scope) : undefined;
};

const memoParse = <T>(parse: (input: string) => T): ((input: string) => T) => {
  const cache = new Map<string, T>();
  return (input: string) => {
    const hit = cache.get(input);
    if (hit !== undefined) return hit;
    const value = parse(input);
    if (cache.size >= 8) {
      const oldest = cache.keys().next().value;
      if (oldest !== undefined) cache.delete(oldest);
    }
    cache.set(input, value);
    return value;
  };
};

const cachedWorkflowYaml = memoParse(C.parseWorkflowYaml);
const cachedStrictJson = memoParse(C.parseStrictJson);
const cachedViteTasks = memoParse(parseViteTasks);

const parseSources = (
  raw: Readonly<Record<SourceKind, string>>
): Result.Result<Sources, string> => {
  const workflow = cachedWorkflowYaml(raw.workflow);
  const checks = cachedStrictJson(raw.checks);
  const scripts = cachedStrictJson(raw.scripts);
  const tasks = cachedViteTasks(raw.tasks);
  if (Result.isFailure(tasks)) return Result.fail(tasks.failure);
  if (Result.isFailure(workflow)) return Result.fail(workflow.failure.message);
  if (Result.isFailure(checks)) return Result.fail(checks.failure.message);
  if (Result.isFailure(scripts)) return Result.fail(scripts.failure.message);
  return isRecord(workflow.success) &&
    isRecord(checks.success) &&
    isRecord(scripts.success)
    ? Result.succeed({
        workflow: workflow.success,
        checks: checks.success,
        scripts: scripts.success,
        tasks: tasks.success,
      })
    : Result.fail("a locked file is not a mapping");
};

interface Observation {
  readonly entry: C.LockedInvariantEntry;
  readonly passed: boolean;
}
const observe = (sources: Sources, id: string): Observation => {
  const entry = (
    source: SourceKind,
    description: string,
    oracle: Schema.Json,
    passed: boolean
  ): Observation => ({
    entry: {
      id,
      category: "workflow",
      oracleDigest: C.computeInvariantOracleDigest({
        id,
        category: "workflow",
        oracleText: C.canonicalJson(oracle),
      }),
      sourcePath: LOCK_SOURCES[source],
      minAssertions: 1,
      description,
    },
    passed,
  });
  const rule = RULES.get(id);
  if (rule !== undefined)
    return entry(
      "workflow",
      rule.description,
      rule.description,
      rule.holds(sources)
    );
  const locked = lockedBy(id);
  if (locked === undefined)
    return entry("workflow", `Unknown lock ${id}.`, null, false);
  const found = locked.find(sources);
  return entry(
    locked.source,
    locked.description,
    found ?? null,
    found !== undefined
  );
};

type RawSources = Readonly<Record<SourceKind, string>>;

export const observeLock = (input: {
  readonly raw: RawSources;
  readonly manifest: C.ContractLockManifest;
}): Result.Result<ReadonlyArray<C.ObservedInvariant>, string> =>
  Result.map(parseSources(input.raw), (sources) =>
    Arr.map(input.manifest.invariants, ({ id }) => {
      const { entry, passed } = observe(sources, id);
      const { category, oracleDigest, sourcePath, minAssertions } = entry;
      return {
        id,
        category,
        oracleDigest,
        sourcePath,
        assertions: minAssertions,
        passed,
      };
    })
  );

export const relock = (input: {
  readonly raw: RawSources;
  readonly manifest: C.ContractLockManifest;
  readonly add: ReadonlyArray<string>;
  readonly replace: ReadonlyArray<string>;
}): Result.Result<C.ContractLockManifest, string> =>
  Result.flatMap(parseSources(input.raw), (sources) => {
    const ids = Arr.dedupe([
      ...Arr.map(input.manifest.invariants, (i) => i.id),
      ...input.add,
    ]);
    const seen = Arr.map(ids, (id) => observe(sources, id));
    const broken = Arr.filter(seen, (s) => !s.passed);
    if (broken.length > 0)
      return Result.fail(
        `cannot lock ${Arr.join(
          Arr.map(broken, (s) => s.entry.id),
          ", "
        )}`
      );
    const locked = new Map(
      Arr.map(
        input.manifest.invariants,
        (i) => [i.id, C.canonicalJson(i)] as const
      )
    );
    const changed = Arr.filter(seen, ({ entry }) => {
      const before = locked.get(entry.id);
      return (
        before !== undefined &&
        before !== C.canonicalJson(entry) &&
        !Arr.contains(input.replace, entry.id)
      );
    });
    if (changed.length > 0)
      return Result.fail(
        `${LOCK_PATH} already locks another version of ${Arr.join(
          Arr.map(changed, (s) => s.entry.id),
          ", "
        )}. Restore it. A change that the owner approved needs \`--replace ID...\``
      );
    return Result.mapError(
      C.makeContractLockManifest({
        workflows: input.manifest.workflows,
        invariants: Arr.map(seen, (s) => s.entry),
        ...(input.manifest.governanceFiles === undefined
          ? {}
          : { governanceFiles: input.manifest.governanceFiles }),
      }),
      (e) => e.message
    );
  });
