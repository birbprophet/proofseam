import { parseWorkflowYaml } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  auditCommonOps,
  type HygieneFinding,
  type JsonRecord,
} from "./audit-common.ts";
import { auditScriptOps } from "./audit-script.ts";

export type { HygieneFinding } from "./audit-common.ts";

const isRecord = auditCommonOps.isRecord;
const hasKey = auditCommonOps.hasKey;

const ALLOWED_UBUNTU_RUNNER = "ubuntu-latest";
const ALLOWED_MACOS_WORKFLOW = ".github/workflows/kcheck-release.yml";
const ALLOWED_MACOS_JOB = "build";
const ALLOWED_MACOS_TARGET = "aarch64-apple-darwin";
const ALLOWED_MACOS_RUNNER = "macos-15";
const KCHECK_ALLOWED_TRIGGERS = new Set(["push", "workflow_dispatch"]);

const isNonEmptyStringArray = (value: unknown): boolean =>
  Arr.isArray(value) &&
  value.length > 0 &&
  Arr.every(
    value,
    (item) => typeof item === "string" && Str.trim(item).length > 0
  );

const isTagOnlyPushTrigger = (push: unknown): boolean => {
  if (!isRecord(push)) return false;
  if (
    hasKey(push, "branches") ||
    hasKey(push, "branches-ignore") ||
    hasKey(push, "tags-ignore")
  ) {
    return false;
  }
  return hasKey(push, "tags") && isNonEmptyStringArray(push["tags"]);
};

const isKcheckReleaseTagOnlyWorkflow = (
  file: string,
  root: JsonRecord
): boolean => {
  if (file !== ALLOWED_MACOS_WORKFLOW) return false;
  if (!hasKey(root, "on")) return false;
  const triggers: unknown = root["on"];
  if (!isRecord(triggers)) return false;
  if (!hasKey(triggers, "push") || !isTagOnlyPushTrigger(triggers["push"])) {
    return false;
  }
  return Arr.every(Rec.keys(triggers), (key) =>
    KCHECK_ALLOWED_TRIGGERS.has(key)
  );
};

const isAxis = (value: S.Json | undefined): value is ReadonlyArray<S.Json> =>
  Arr.isArray(value);

const matrixOriginals = (
  matrix: JsonRecord,
  runner: string
): ReadonlyArray<JsonRecord> | undefined => {
  const axes = Arr.filter(
    Rec.keys(matrix),
    (key) => key !== "include" && key !== "exclude"
  );
  const names = new Map<string, string>();
  const register = (key: string): boolean => {
    const folded = Str.toLowerCase(key);
    const prior = names.get(folded);
    if (prior !== undefined && prior !== key) return false;
    names.set(folded, key);
    return /^[A-Za-z_][A-Za-z0-9_-]*$/u.test(key);
  };
  if (!Arr.every(["include", "exclude", "target", runner, ...axes], register))
    return undefined;
  const literal = (value: unknown): boolean =>
    typeof value === "boolean" ||
    typeof value === "number" ||
    (typeof value === "string" && !Str.includes("${{")(value));
  const includes = matrix["include"];
  if (Arr.isArray(includes)) {
    for (const entry of includes) {
      if (!isRecord(entry)) continue;
      for (const [key, value] of Rec.toEntries(entry)) {
        if (!register(key) || (key !== runner && !literal(value)))
          return undefined;
      }
    }
  }
  let rows: Array<JsonRecord> = axes.length === 0 ? [] : [{}];
  for (const key of axes) {
    const values = matrix[key];
    if (!isAxis(values) || values.length === 0) {
      if (key === runner) continue;
      return undefined;
    }
    if (
      rows.length * values.length > 256 ||
      (key !== runner && !Arr.every(values, literal))
    )
      return undefined;
    rows = Arr.flatMap(rows, (row) =>
      Arr.map(values, (value) => ({ ...row, [key]: value }))
    );
  }
  if (!hasKey(matrix, "exclude")) return rows;
  const excludes = matrix["exclude"];
  if (!Arr.isArray(excludes)) return undefined;
  for (const entry of excludes) {
    if (!isRecord(entry)) return undefined;
    const fields = Rec.toEntries(entry);
    if (
      fields.length === 0 ||
      !Arr.every(
        fields,
        ([key, value]) => Arr.contains(axes, key) && literal(value)
      )
    )
      return undefined;
    rows = Arr.filter(
      rows,
      (row) => !Arr.every(fields, ([key, value]) => row[key] === value)
    );
  }
  return rows;
};

const auditRunners = (input: {
  readonly file: string;
  readonly jobId: string;
  readonly job: JsonRecord;
  readonly allowKcheckMacosWorkflow: boolean;
}): ReadonlyArray<HygieneFinding> => {
  const findings: Array<HygieneFinding> = [];
  const check = (value: string, where: string): void => {
    if (auditCommonOps.isRetiredMacosLabel(value)) {
      findings.push({
        file: input.file,
        rule: "non-retired-macos-runner",
        job: input.jobId,
        step: undefined,
        line: undefined,
        message: `retired macOS runner label "${value}" in ${where} (use macos-15 or newer)`,
      });
    }
  };
  const pushDisallowed = (message: string): void => {
    findings.push({
      file: input.file,
      rule: "allowed-runner",
      job: input.jobId,
      step: undefined,
      line: undefined,
      message,
    });
  };

  const strategy: unknown = hasKey(input.job, "strategy")
    ? input.job["strategy"]
    : undefined;
  const rawMatrix: unknown =
    isRecord(strategy) && hasKey(strategy, "matrix")
      ? strategy["matrix"]
      : undefined;
  const matrix: JsonRecord | undefined = isRecord(rawMatrix)
    ? rawMatrix
    : undefined;

  const allowKcheckMacosJob =
    input.allowKcheckMacosWorkflow && input.jobId === ALLOWED_MACOS_JOB;

  const checkResolvedMatrixValue = (ctx: {
    readonly value: unknown;
    readonly where: string;
    readonly allowMacosEntry: boolean;
  }): void => {
    if (typeof ctx.value !== "string") {
      if (Arr.isArray(ctx.value)) {
        pushDisallowed(
          `disallowed runner list in ${ctx.where} (only ubuntu-latest is allowed)`
        );
      } else if (isRecord(ctx.value)) {
        pushDisallowed(
          `disallowed runner object in ${ctx.where} (only ubuntu-latest is allowed)`
        );
      } else {
        pushDisallowed(
          `invalid runner value in ${ctx.where} (only ubuntu-latest is allowed)`
        );
      }
      return;
    }
    if (Str.includes("${{")(ctx.value)) {
      pushDisallowed(
        `unresolvable runner expression "${ctx.value}" in ${ctx.where} (only ubuntu-latest is allowed)`
      );
      return;
    }
    if (ctx.value === ALLOWED_UBUNTU_RUNNER) return;
    if (ctx.allowMacosEntry && ctx.value === ALLOWED_MACOS_RUNNER) return;
    pushDisallowed(
      `disallowed matrix runner "${ctx.value}" in ${ctx.where} (only ubuntu-latest is allowed, except ${ALLOWED_MACOS_TARGET} on ${ALLOWED_MACOS_RUNNER} in tag-only ${ALLOWED_MACOS_WORKFLOW})`
    );
  };

  if (!hasKey(input.job, "runs-on")) {
    pushDisallowed("missing runs-on (only ubuntu-latest is allowed)");
  } else {
    const runsOn: unknown = input.job["runs-on"];
    if (typeof runsOn === "string") {
      check(runsOn, "runs-on");
      if (Str.includes("${{")(runsOn)) {
        const match = auditCommonOps.MATRIX_EXPR_RE.exec(runsOn);
        if (match === null || matrix === undefined) {
          pushDisallowed(
            `unresolved dynamic runs-on "${runsOn}" (only ubuntu-latest is allowed)`
          );
        } else {
          const key = match[1] ?? "";
          const originals = matrixOriginals(matrix, key);
          if (originals === undefined) {
            pushDisallowed("ambiguous runner matrix");
          }
          const hasDirect = hasKey(matrix, key);
          const hasInclude = hasKey(matrix, "include");
          const otherAxes = Arr.filter(
            Rec.keys(matrix),
            (k) => k !== "include" && k !== "exclude"
          );
          const entries = matrix["include"];
          if (
            !hasDirect &&
            otherAxes.length > 0 &&
            originals !== undefined &&
            Arr.isArray(entries) &&
            entries.length > 0
          ) {
            const rows = [...originals];
            for (const entry of entries) {
              if (!isRecord(entry)) {
                pushDisallowed("invalid matrix include");
                continue;
              }
              let matched = false;
              for (const [i, original] of originals.entries()) {
                if (
                  !Arr.every(
                    Rec.keys(original),
                    (axis) =>
                      !hasKey(entry, axis) || entry[axis] === original[axis]
                  )
                )
                  continue;
                matched = true;
                rows[i] = { ...rows[i], ...entry };
              }
              if (!matched || hasKey(entry, key)) {
                checkResolvedMatrixValue({
                  value: entry[key],
                  where: `strategy.matrix.include.${key}`,
                  allowMacosEntry: false,
                });
              }
            }
            for (const row of rows) {
              checkResolvedMatrixValue({
                value: row[key],
                where: `expanded strategy.matrix.${key}`,
                allowMacosEntry: false,
              });
            }
          } else if (!hasDirect) {
            if (otherAxes.length > 0 || !hasInclude) {
              pushDisallowed(
                `unresolvable matrix runs-on "${runsOn}" (only ubuntu-latest is allowed)`
              );
            } else {
              const inc: unknown = matrix["include"];
              if (!Arr.isArray(inc) || inc.length === 0) {
                pushDisallowed(
                  `unresolvable matrix include for "${runsOn}" (only ubuntu-latest is allowed)`
                );
              } else {
                for (let idx = 0; idx < inc.length; idx += 1) {
                  const entry: unknown = inc[idx];
                  if (!isRecord(entry) || !hasKey(entry, key)) {
                    pushDisallowed(
                      `unresolvable matrix include[${String(idx)}] for "${runsOn}" (only ubuntu-latest is allowed)`
                    );
                    continue;
                  }
                  checkResolvedMatrixValue({
                    value: entry[key],
                    where: `strategy.matrix.include[${String(idx)}].${key}`,
                    allowMacosEntry:
                      allowKcheckMacosJob &&
                      entry["target"] === ALLOWED_MACOS_TARGET,
                  });
                }
              }
            }
          } else {
            const direct: unknown = matrix[key];
            if (!Arr.isArray(direct) || direct.length === 0) {
              pushDisallowed(
                `unresolvable matrix axis "${key}" for "${runsOn}" (only ubuntu-latest is allowed)`
              );
            } else {
              for (let idx = 0; idx < direct.length; idx += 1) {
                checkResolvedMatrixValue({
                  value: direct[idx],
                  where: `strategy.matrix.${key}[${String(idx)}]`,
                  allowMacosEntry: false,
                });
              }
              if (hasInclude) {
                const inc: unknown = matrix["include"];
                if (!Arr.isArray(inc)) {
                  pushDisallowed(
                    `unresolvable matrix include for "${runsOn}" (only ubuntu-latest is allowed)`
                  );
                } else {
                  for (let idx = 0; idx < inc.length; idx += 1) {
                    const entry: unknown = inc[idx];
                    if (!isRecord(entry)) {
                      pushDisallowed(
                        `unresolvable matrix include[${String(idx)}] for "${runsOn}" (only ubuntu-latest is allowed)`
                      );
                      continue;
                    }
                    if (hasKey(entry, key)) {
                      checkResolvedMatrixValue({
                        value: entry[key],
                        where: `strategy.matrix.include[${String(idx)}].${key}`,
                        allowMacosEntry:
                          allowKcheckMacosJob &&
                          entry["target"] === ALLOWED_MACOS_TARGET,
                      });
                    } else if (
                      !Arr.some(originals ?? [], (row) =>
                        Arr.every(
                          Rec.keys(row),
                          (axis) =>
                            !hasKey(entry, axis) || entry[axis] === row[axis]
                        )
                      )
                    ) {
                      pushDisallowed(
                        "standalone matrix include lacks a runner"
                      );
                    }
                  }
                }
              }
            }
          }
        }
      } else if (runsOn !== ALLOWED_UBUNTU_RUNNER) {
        pushDisallowed(
          `disallowed runner "${runsOn}" in runs-on (only ubuntu-latest is allowed, except ${ALLOWED_MACOS_TARGET} on ${ALLOWED_MACOS_RUNNER} in tag-only ${ALLOWED_MACOS_WORKFLOW})`
        );
      }
    } else if (Arr.isArray(runsOn)) {
      for (const label of runsOn) {
        if (typeof label === "string") check(label, "runs-on");
      }
      pushDisallowed("array runs-on is not allowed (use ubuntu-latest)");
    } else if (isRecord(runsOn)) {
      pushDisallowed(
        "runner group or label object runs-on is not allowed (use ubuntu-latest)"
      );
    } else {
      pushDisallowed("non-string runs-on is not allowed (use ubuntu-latest)");
    }
  }

  if (matrix !== undefined) {
    for (const label of auditCommonOps.collectMatrixStrings(matrix)) {
      check(label, "strategy.matrix");
    }
  }

  return findings;
};

export const auditWorkflow = (input: {
  readonly file: string;
  readonly content: string;
}): ReadonlyArray<HygieneFinding> => {
  const parsed = parseWorkflowYaml(input.content);
  if (Result.isFailure(parsed)) {
    return [
      {
        file: input.file,
        rule: "invalid-workflow",
        job: undefined,
        step: undefined,
        line: parsed.failure.line,
        message: `cannot parse workflow YAML: ${parsed.failure.message}`,
      },
    ];
  }

  const root: unknown = parsed.success;
  if (!isRecord(root)) {
    return [
      {
        file: input.file,
        rule: "invalid-workflow",
        job: undefined,
        step: undefined,
        line: 1,
        message: "workflow root must be a YAML mapping",
      },
    ];
  }

  const jobs: unknown = hasKey(root, "jobs") ? root["jobs"] : undefined;
  if (!isRecord(jobs) || Rec.size(jobs) === 0) {
    return [
      {
        file: input.file,
        rule: "invalid-workflow",
        job: undefined,
        step: undefined,
        line: 1,
        message: "workflow must define a non-empty jobs mapping",
      },
    ];
  }

  const allowKcheckMacosWorkflow = isKcheckReleaseTagOnlyWorkflow(
    input.file,
    root
  );

  return Arr.flatMap(
    Rec.toEntries(jobs),
    ([jobId, rawJob]): ReadonlyArray<HygieneFinding> => {
      if (!isRecord(rawJob)) {
        return [
          {
            file: input.file,
            rule: "invalid-workflow",
            job: jobId,
            step: undefined,
            line: undefined,
            message: `job "${jobId}" must be a mapping`,
          },
        ];
      }

      const macosCapable = auditCommonOps.isMacosCapable(rawJob);
      const runnerFindings = auditRunners({
        file: input.file,
        jobId,
        job: rawJob,
        allowKcheckMacosWorkflow,
      });

      const rawSteps = hasKey(rawJob, "steps") ? rawJob["steps"] : undefined;
      if (rawSteps === undefined) {
        return runnerFindings;
      }
      if (!Arr.isArray(rawSteps)) {
        return [
          ...runnerFindings,
          {
            file: input.file,
            rule: "invalid-workflow",
            job: jobId,
            step: undefined,
            line: undefined,
            message: `job "${jobId}" steps must be an array`,
          },
        ];
      }

      const stepFindings = Arr.flatMap(
        rawSteps,
        (rawStep, idx): ReadonlyArray<HygieneFinding> => {
          if (!isRecord(rawStep)) {
            return [
              {
                file: input.file,
                rule: "invalid-workflow",
                job: jobId,
                step: `#${String(idx + 1)}`,
                line: undefined,
                message: `step must be a mapping`,
              },
            ];
          }
          if (!hasKey(rawStep, "run")) return [];
          const stepName =
            typeof rawStep["name"] === "string"
              ? rawStep["name"]
              : `#${String(idx + 1)}`;
          const script = rawStep["run"];
          if (typeof script !== "string") {
            return [
              {
                file: input.file,
                rule: "invalid-workflow",
                job: jobId,
                step: stepName,
                line: undefined,
                message: "step run must be a string",
              },
            ];
          }
          return auditScriptOps.auditScript({
            file: input.file,
            job: jobId,
            step: stepName,
            script,
            macosCapable,
          });
        }
      );

      return [...runnerFindings, ...stepFindings];
    }
  );
};

export const formatFinding = (finding: HygieneFinding): string => {
  const locationParts = [
    finding.file,
    ...(finding.job === undefined ? [] : [`job=${finding.job}`]),
    ...(finding.step === undefined ? [] : [`step="${finding.step}"`]),
    ...(finding.line === undefined ? [] : [`line=${String(finding.line)}`]),
  ];
  return `${Arr.join(locationParts, " ")} [${finding.rule}]: ${finding.message}`;
};
