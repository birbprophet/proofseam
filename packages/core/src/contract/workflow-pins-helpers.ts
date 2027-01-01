import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { digestOf, type Sha256Digest } from "./text.ts";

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

export type JsonRecord = Readonly<Record<string, S.Json>>;
export type LocalFiles = Rec.ReadonlyRecord<string, string>;

export interface LocalUse {
  readonly kind: "action" | "workflow";
  readonly path: string;
}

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

export interface StepSelector {
  readonly stepName?: string | undefined;
  readonly runIncludes?: string | undefined;
  readonly usesPrefix?: string | undefined;
}

export interface LockedStep extends StepSelector {
  readonly job: string;
}

export type Matches = (input: {
  readonly step: unknown;
  readonly selector: StepSelector;
}) => boolean;

export const AUTOMATIC = [
  "pull_request",
  "pull_request_target",
  "push",
  "merge_group",
];

export const SHELLS = new Set([
  "bash",
  "sh",
  "pwsh",
  "powershell",
  "cmd",
  "python",
]);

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

const eventsOf = (on: S.Json | undefined): ReadonlyArray<string> => {
  if (typeof on === "string") return [on];
  if (Arr.isArray(on))
    return Arr.filter(on, (e): e is string => typeof e === "string");
  return isRecord(on) ? keysOf(on) : [];
};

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

const definitionOf = (use: LocalUse, files: LocalFiles): string | undefined => {
  if (use.kind === "workflow")
    return Rec.has(files, use.path) ? use.path : undefined;
  const prefix = use.path === "." ? "" : `${use.path}/`;
  return Arr.filter([`${prefix}action.yml`, `${prefix}action.yaml`], (file) =>
    Rec.has(files, file)
  )[0];
};

export const workflowPinsOps = {
  isRecord,
  at,
  listAt,
  textOf,
  digestTriggers,
  digestContext,
  digestJob,
  digestStep,
  eventsOf,
  localUse,
  usesOf,
  definitionOf,
};
