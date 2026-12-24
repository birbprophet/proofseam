import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { commandEnforced } from "./shell-scan.ts";
import {
  digestOf,
  kit,
  Sha256Digest,
  sha256Digest,
  WellFormedString as NE,
} from "./text.ts";
import { parseWorkflowYaml } from "./workflow-yaml.ts";

const { Struct: St, Array: A, optionalKey: Opt } = S;
const { keysSorted, sortBy } = kit;

export const PIN_VIOLATION_CODES = [
  "unpinned-condition",
  "unpinned-continue-on-error",
  "unpinned-shell",
  "unpinned-triggers",
  "unpinned-local-action",
  "local-action-missing",
  "neutralized-gate-command",
  "workflow-pin-mismatch",
  "locked-source-missing",
] as const;
export interface PinFinding {
  readonly code: (typeof PIN_VIOLATION_CODES)[number] | "unpinned-action-sha";
  readonly detail: string;
  readonly message: string;
}

const allowance = {
  digest: Sha256Digest,
  if: Opt(NE),
  continueOnError: Opt(S.Union([S.Boolean, NE])),
};
const JobPin = St({ job: NE, ...allowance });
type JobPin = typeof JobPin.Type;
const StepPin = St({
  job: NE,
  stepName: Opt(NE),
  runIncludes: Opt(NE),
  usesPrefix: Opt(NE),
  ...allowance,
}).check(
  S.makeFilter(
    (p) =>
      p.stepName !== undefined ||
      p.runIncludes !== undefined ||
      p.usesPrefix !== undefined ||
      "workflow step pin requires stepName, runIncludes, or usesPrefix"
  )
);
type StepPin = typeof StepPin.Type;
const LocalActionPin = St({ path: NE, digest: Sha256Digest });

const pinnedStep = (p: StepPin): ReadonlyArray<S.Json> => [
  p.job,
  p.stepName ?? null,
  p.runIncludes ?? null,
  p.usesPrefix ?? null,
];
const stepPinKey = (p: StepPin): string => canonicalJson(pinnedStep(p));

export const WorkflowPins = St({
  triggersDigest: Sha256Digest,
  contextDigest: Sha256Digest,
  jobs: A(JobPin),
  steps: A(StepPin),
  localActions: A(LocalActionPin),
}).check(
  S.makeFilter((p) => {
    if (!keysSorted(p.jobs, (j) => j.job))
      return "job pins must be strictly sorted and unique by job";
    if (!keysSorted(p.steps, stepPinKey))
      return "step pins must be strictly sorted and unique by selector";
    if (!keysSorted(p.localActions, (l) => l.path))
      return "local action pins must be strictly sorted and unique by path";
    return undefined;
  })
);
export type WorkflowPins = typeof WorkflowPins.Type;

const allowed = (p: JobPin | StepPin): ReadonlyArray<S.Json> => [
  p.if ?? null,
  p.continueOnError ?? null,
];
export const canonicalPins = (p: WorkflowPins): ReadonlyArray<S.Json> => [
  "pins",
  p.triggersDigest,
  p.contextDigest,
  Arr.map(p.jobs, (j) => [j.job, j.digest, ...allowed(j)]),
  Arr.map(p.steps, (s) => [...pinnedStep(s), s.digest, ...allowed(s)]),
  Arr.map(p.localActions, (l) => [l.path, l.digest]),
];

export const loosenedPins = (input: {
  readonly base: WorkflowPins | undefined;
  readonly head: WorkflowPins | undefined;
  readonly lockedJobs: ReadonlyArray<string>;
}): ReadonlyArray<string> => {
  const { base, head } = input;
  if (base === undefined) return [];
  if (head === undefined) return ["pins"];
  const same = <P extends S.Json>(
    from: ReadonlyArray<P>,
    to: ReadonlyArray<P>
  ) => {
    const kept = new Set(Arr.map(to, canonicalJson));
    return Arr.filter(from, (pin) => !kept.has(canonicalJson(pin)));
  };
  const added = <P extends JobPin | StepPin>(
    from: ReadonlyArray<P>,
    to: ReadonlyArray<P>,
    key: (pin: P) => string
  ) => {
    const known = new Set(Arr.map(from, key));
    return Arr.filter(
      to,
      (pin) =>
        !known.has(key(pin)) &&
        Arr.contains(input.lockedJobs, pin.job) &&
        (pin.if !== undefined || pin.continueOnError !== undefined)
    );
  };
  return [
    ...(base.triggersDigest === head.triggersDigest ? [] : ["triggers"]),
    ...(base.contextDigest === head.contextDigest ? [] : ["context"]),
    ...Arr.map(
      [
        ...same(base.jobs, head.jobs),
        ...added(base.jobs, head.jobs, (p) => p.job),
      ],
      (p) => `job ${p.job}`
    ),
    ...Arr.map(
      [
        ...same(base.steps, head.steps),
        ...added(base.steps, head.steps, stepPinKey),
      ],
      (p) => `step ${stepPinKey(p)}`
    ),
    ...Arr.map(
      same(base.localActions, head.localActions),
      (p) => `local action ${p.path}`
    ),
  ];
};

type JsonRecord = Readonly<Record<string, S.Json>>;
const isRecord = (v: unknown): v is JsonRecord =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const keysOf = (v: JsonRecord): ReadonlyArray<string> => Rec.keys(v);
const isList = (v: S.Json | undefined): v is ReadonlyArray<S.Json> =>
  Arr.isArray(v);
const at = (from: unknown, key: string): S.Json | undefined =>
  isRecord(from) && Rec.has(from, key) ? from[key] : undefined;
const listAt = (from: unknown, key: string): ReadonlyArray<S.Json> => {
  const value = at(from, key);
  return isList(value) ? value : [];
};
const textOf = (value: S.Json): string =>
  typeof value === "string" ? Str.trim(value) : canonicalJson(value);

const digestTriggers = (doc: JsonRecord) =>
  digestOf("contract-lock-triggers/1", [at(doc, "on") ?? null]);
const digestContext = (doc: JsonRecord) =>
  digestOf("contract-lock-context/1", [
    at(doc, "env") ?? null,
    at(doc, "defaults") ?? null,
  ]);
const digestJob = (job: S.Json) =>
  digestOf("contract-lock-job/1", [
    canonicalJson(
      isRecord(job)
        ? Rec.filter(
            job,
            (_, key) =>
              !Arr.contains(["name", "permissions", "timeout-minutes"], key)
          )
        : job
    ),
  ]);
const digestStep = (step: S.Json) =>
  digestOf("contract-lock-step/1", [canonicalJson(step)]);

const allowanceOf = (
  node: S.Json
): {
  readonly if?: string;
  readonly continueOnError?: string | boolean;
} => {
  const condition = at(node, "if");
  const ignored = at(node, "continue-on-error");
  return {
    ...(condition === undefined ? {} : { if: textOf(condition) }),
    ...(ignored === undefined || ignored === false
      ? {}
      : { continueOnError: ignored === true ? true : textOf(ignored) }),
  };
};

const NEVER = new Set(["", "null", "false", "0", "''", "!true", "!always()"]);
const neverRuns = (condition: string): boolean =>
  NEVER.has(
    Str.replaceAll(
      /\s+/gu,
      ""
    )(Str.replace(/^\$\{\{([\s\S]*)\}\}$/u, "$1")(condition))
  );

const AUTOMATIC = [
  "pull_request",
  "pull_request_target",
  "push",
  "merge_group",
];
const eventsOf = (on: S.Json | undefined): ReadonlyArray<string> => {
  if (typeof on === "string") return [on];
  if (Arr.isArray(on))
    return Arr.filter(on, (e): e is string => typeof e === "string");
  return isRecord(on) ? keysOf(on) : [];
};

const SHELLS = new Set(["bash", "sh", "pwsh", "powershell", "cmd", "python"]);
const shellOf = (
  doc: JsonRecord,
  job: S.Json | undefined,
  step: S.Json
): S.Json | undefined => {
  const byDefault = (from: unknown) =>
    at(at(at(from, "defaults"), "run"), "shell");
  return at(step, "shell") ?? byDefault(job) ?? byDefault(doc);
};

export interface LocalUse {
  readonly kind: "action" | "workflow";
  readonly path: string;
}
const localUse = (
  uses: S.Json | undefined,
  kind: LocalUse["kind"]
): LocalUse | string | undefined => {
  if (typeof uses !== "string") return undefined;
  const ref = Str.trim(uses);
  if (!Str.startsWith("./")(ref)) return undefined;
  const parts = Arr.filter(
    Str.split("/")(ref),
    (part) => part !== "" && part !== "."
  );
  if (Arr.contains(parts, "..") || /[\\\0]|\$\{\{/u.test(ref)) return ref;
  return { kind, path: parts.length === 0 ? "." : Arr.join(parts, "/") };
};

const usesOf = (
  doc: unknown,
  jobs?: ReadonlySet<string>
): ReadonlyArray<readonly [S.Json | undefined, LocalUse["kind"]]> => {
  const steps = (from: unknown) =>
    Arr.map(
      listAt(from, "steps"),
      (step) => [at(step, "uses"), "action"] as const
    );
  const declared = at(doc, "jobs");
  return [
    ...steps(at(doc, "runs")),
    ...Arr.flatMap(
      isRecord(declared) ? Rec.toEntries(declared) : [],
      ([id, job]) =>
        jobs === undefined || jobs.has(id)
          ? [[at(job, "uses"), "workflow"] as const, ...steps(job)]
          : []
    ),
  ];
};

type LocalFiles = Rec.ReadonlyRecord<string, string>;
const definitionOf = (use: LocalUse, files: LocalFiles): string | undefined => {
  if (use.kind === "workflow")
    return Rec.has(files, use.path) ? use.path : undefined;
  const prefix = use.path === "." ? "" : `${use.path}/`;
  return Arr.filter([`${prefix}action.yml`, `${prefix}action.yaml`], (file) =>
    Rec.has(files, file)
  )[0];
};
const digestLocal = (
  use: LocalUse,
  definition: string,
  files: LocalFiles
): Sha256Digest => {
  const names =
    use.kind === "workflow" || use.path === "."
      ? [definition]
      : Arr.filter(Rec.keys(files), Str.startsWith(`${use.path}/`));
  return digestOf(
    "contract-lock-local/1",
    Arr.map(Arr.sort(names, Order.String), (name) => [
      name,
      sha256Digest(files[name] ?? ""),
    ])
  );
};

export interface LocalWalk {
  readonly actions: ReadonlyArray<{
    readonly path: string;
    readonly digest: Sha256Digest;
  }>;
  readonly missing: ReadonlyArray<LocalUse>;
  readonly refused: ReadonlyArray<string>;
  readonly remote: ReadonlyArray<{
    readonly from: string;
    readonly uses: S.Json;
  }>;
}
export const walkLocalActions = (input: {
  readonly doc: unknown;
  readonly jobs?: ReadonlySet<string>;
  readonly files: LocalFiles;
}): LocalWalk => {
  const actions: Array<LocalWalk["actions"][number]> = [];
  const missing: Array<LocalUse> = [];
  const refused: Array<string> = [];
  const remote: Array<LocalWalk["remote"][number]> = [];
  const seen = new Set<string>();
  const queue: Array<{ doc: unknown; from: string }> = [
    { doc: input.doc, from: "" },
  ];
  for (let next = queue.shift(); next !== undefined; next = queue.shift()) {
    const { doc, from } = next;
    for (const [uses, kind] of usesOf(
      doc,
      from === "" ? input.jobs : undefined
    )) {
      const use = localUse(uses, kind);
      if (typeof use === "string") refused.push(use);
      else if (use === undefined) {
        if (from !== "" && uses !== undefined) remote.push({ from, uses });
      } else if (!seen.has(use.path)) {
        seen.add(use.path);
        const definition = definitionOf(use, input.files);
        if (definition === undefined) {
          missing.push(use);
          continue;
        }
        const parsed = parseWorkflowYaml(input.files[definition] ?? "");
        if (Result.isFailure(parsed) || !isRecord(parsed.success)) {
          refused.push(definition);
          continue;
        }
        actions.push({
          path: use.path,
          digest: digestLocal(use, definition, input.files),
        });
        queue.push({ doc: parsed.success, from: definition });
      }
    }
  }
  return {
    actions: sortBy(actions, (action) => action.path),
    missing,
    refused,
    remote,
  };
};

const withNeeds = (
  jobs: JsonRecord,
  locked: ReadonlyArray<string>
): ReadonlySet<string> => {
  const seen = new Set<string>();
  const queue = [...locked];
  for (let id = queue.shift(); id !== undefined; id = queue.shift()) {
    if (seen.has(id) || !Rec.has(jobs, id)) continue;
    seen.add(id);
    const needs = at(jobs[id], "needs");
    for (const need of Arr.isArray(needs) ? needs : [needs])
      if (typeof need === "string") queue.push(need);
  }
  return seen;
};

export interface StepSelector {
  readonly stepName?: string | undefined;
  readonly runIncludes?: string | undefined;
  readonly usesPrefix?: string | undefined;
}
export interface LockedStep extends StepSelector {
  readonly job: string;
}
type Matches = (input: {
  readonly step: unknown;
  readonly selector: StepSelector;
}) => boolean;

const checkAllowance = (input: {
  readonly node: S.Json;
  readonly pin: JobPin | StepPin | undefined;
  readonly delegated: boolean;
  readonly where: string;
}): ReadonlyArray<PinFinding> => {
  const { node, pin, where } = input;
  const actual = allowanceOf(node);
  const findings: Array<PinFinding> = [];
  if (
    actual.if !== undefined &&
    (neverRuns(actual.if) || (actual.if !== pin?.if && !input.delegated))
  )
    findings.push({
      code: "unpinned-condition",
      detail: where,
      message: neverRuns(actual.if)
        ? `${where} never runs: if '${actual.if}'`
        : `${where} has a condition that the lock does not pin: '${actual.if}'`,
    });
  if (
    actual.continueOnError !== undefined &&
    actual.continueOnError !== pin?.continueOnError
  )
    findings.push({
      code: "unpinned-continue-on-error",
      detail: where,
      message: `${where} ignores failures: continue-on-error '${String(actual.continueOnError)}' is not pinned`,
    });
  return findings;
};

export const checkWorkflowPins = (input: {
  readonly doc: JsonRecord;
  readonly jobs: JsonRecord;
  readonly pins: WorkflowPins | undefined;
  readonly lockedJobs: ReadonlyArray<string>;
  readonly lockedSteps: ReadonlyArray<LockedStep>;
  readonly files: LocalFiles;
  readonly checkLocal: boolean;
  readonly isPinnedRemote: ((uses: S.Json) => boolean) | undefined;
  readonly delegated: (id: string) => boolean;
  readonly matches: Matches;
}): ReadonlyArray<PinFinding> => {
  const { doc, jobs, pins } = input;
  const findings: Array<PinFinding> = [];
  const mismatch = (detail: string, message: string) =>
    findings.push({ code: "workflow-pin-mismatch", detail, message });
  if (pins === undefined) {
    if (
      input.lockedJobs.length > 0 &&
      Arr.intersection(eventsOf(at(doc, "on")), AUTOMATIC).length === 0
    )
      findings.push({
        code: "unpinned-triggers",
        detail: "on",
        message:
          "the workflow does not run on a pull request, push, or merge group, and the lock does not pin its triggers",
      });
  } else {
    if (digestTriggers(doc) !== pins.triggersDigest)
      mismatch("on", "the workflow triggers differ from the lock");
    if (digestContext(doc) !== pins.contextDigest)
      mismatch("env", "the workflow env or defaults differ from the lock");
  }

  const reached = withNeeds(jobs, input.lockedJobs);
  const jobPins = new Map(Arr.map(pins?.jobs ?? [], (p) => [p.job, p]));
  const exactJobs = new Set<string>();
  for (const id of new Set([...reached, ...jobPins.keys()])) {
    const pin = jobPins.get(id);
    const job = at(jobs, id);
    const where = `job '${id}'`;
    if (pin !== undefined) {
      if (job !== undefined && digestJob(job) === pin.digest) exactJobs.add(id);
      else mismatch(where, `${where} differs from the lock`);
    }
    if (job === undefined) continue;
    findings.push(
      ...checkAllowance({
        node: job,
        pin,
        delegated: input.delegated(`job:${id}`),
        where,
      })
    );
  }

  const pinOf = new Map<S.Json, StepPin>();
  for (const pin of pins?.steps ?? []) {
    const hits = Arr.filter(listAt(at(jobs, pin.job), "steps"), (step) =>
      input.matches({ step, selector: pin })
    );
    const [step] = hits;
    const where = `step ${stepPinKey(pin)}`;
    if (
      step === undefined ||
      hits.length > 1 ||
      digestStep(step) !== pin.digest
    )
      mismatch(where, `${where} differs from the lock`);
    else pinOf.set(step, pin);
  }
  for (const selector of [...input.lockedSteps, ...(pins?.steps ?? [])]) {
    const { job: id } = selector;
    const job = at(jobs, id);
    for (const step of listAt(job, "steps")) {
      if (!input.matches({ step, selector })) continue;
      const pin = pinOf.get(step);
      const name = at(step, "name");
      const label =
        selector.stepName ??
        selector.runIncludes ??
        selector.usesPrefix ??
        "step";
      const where = `job '${id}' step '${label}'`;
      findings.push(
        ...checkAllowance({
          node: step,
          pin,
          delegated:
            typeof name === "string" && input.delegated(`step:${id}/${name}`),
          where,
        })
      );
      const run = at(step, "run");
      if (typeof run !== "string" || pin !== undefined || exactJobs.has(id))
        continue;
      const shell = shellOf(doc, job, step);
      const known = typeof shell === "string" && SHELLS.has(shell);
      if (shell !== undefined && !known)
        findings.push({
          code: "unpinned-shell",
          detail: where,
          message: `${where} runs in a custom shell that the lock does not pin: ${canonicalJson(shell)}`,
        });
      if (
        !commandEnforced({
          run,
          required: selector.runIncludes,
          shell: known ? shell : undefined,
        })
      )
        findings.push({
          code: "neutralized-gate-command",
          detail: where,
          message: `${where} no longer runs its command so that a failure stops the step; pin the step if this is intended`,
        });
    }
  }

  if (!input.checkLocal) return findings;
  const local = walkLocalActions({ doc, jobs: reached, files: input.files });
  const pinned = new Map(
    Arr.map(pins?.localActions ?? [], (p) => [p.path, p.digest])
  );
  for (const { path, digest } of local.actions) {
    const expected = pinned.get(path);
    if (expected === undefined)
      findings.push({
        code: "unpinned-local-action",
        detail: path,
        message: `local action ${path} is not pinned by the lock`,
      });
    else if (expected !== digest)
      mismatch(path, `local action ${path} differs from the lock`);
  }
  for (const { path } of local.missing)
    findings.push({
      code: "local-action-missing",
      detail: path,
      message: `local action ${path} has no readable definition`,
    });
  for (const ref of local.refused)
    findings.push({
      code: "local-action-missing",
      detail: ref,
      message: `local action ${ref} cannot be resolved or parsed`,
    });
  for (const path of pinned.keys())
    if (!Arr.some(local.actions, (action) => action.path === path))
      mismatch(path, `pinned local action ${path} is no longer used`);
  for (const { from, uses } of local.remote)
    if (input.isPinnedRemote?.(uses) === false)
      findings.push({
        code: "unpinned-action-sha",
        detail: from,
        message: `${from} uses unpinned action: ${canonicalJson(uses)}`,
      });
  return findings;
};

export const makeWorkflowPins = (input: {
  readonly doc: JsonRecord;
  readonly jobs: JsonRecord;
  readonly lockedJobs: ReadonlyArray<string>;
  readonly lockedSteps: ReadonlyArray<LockedStep>;
  readonly files: LocalFiles;
  readonly matches: Matches;
}): WorkflowPins => {
  const { doc, jobs, files } = input;
  const reached = withNeeds(jobs, input.lockedJobs);
  return {
    triggersDigest: digestTriggers(doc),
    contextDigest: digestContext(doc),
    jobs: Arr.map(Arr.sort([...reached], Order.String), (id) => {
      const job = at(jobs, id) ?? null;
      return { job: id, digest: digestJob(job), ...allowanceOf(job) };
    }),
    steps: sortBy(
      Arr.dedupeWith(
        Arr.flatMap(input.lockedSteps, (selector) => {
          const [step] = Arr.filter(
            listAt(at(jobs, selector.job), "steps"),
            (candidate) => input.matches({ step: candidate, selector })
          );
          const granted = step === undefined ? {} : allowanceOf(step);
          const { job, stepName, runIncludes, usesPrefix } = selector;
          return step === undefined ||
            (granted.if === undefined && granted.continueOnError === undefined)
            ? []
            : [
                {
                  job,
                  ...(stepName === undefined ? {} : { stepName }),
                  ...(runIncludes === undefined ? {} : { runIncludes }),
                  ...(usesPrefix === undefined ? {} : { usesPrefix }),
                  digest: digestStep(step),
                  ...granted,
                },
              ];
        }),
        (a, b) => stepPinKey(a) === stepPinKey(b)
      ),
      stepPinKey
    ),
    localActions: walkLocalActions({ doc, jobs: reached, files }).actions,
  };
};

export const ignoredFailures = (jobs: JsonRecord): ReadonlyArray<string> =>
  Arr.flatMap(Rec.toEntries(jobs), ([id, job]) => [
    ...(allowanceOf(job).continueOnError === undefined ? [] : [`job '${id}'`]),
    ...Arr.flatMap(listAt(job, "steps"), (step, index) =>
      allowanceOf(step).continueOnError === undefined
        ? []
        : [`job '${id}' step ${canonicalJson(at(step, "name") ?? index)}`]
    ),
  ]);
