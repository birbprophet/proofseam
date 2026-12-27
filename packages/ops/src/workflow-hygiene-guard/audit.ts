import { parseWorkflowYaml } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  parseShellCommands,
  stripShellCommentsAndHeredocs,
  type ShellCommand,
  type ShellWord,
} from "./shell.ts";

type HygieneRule =
  | "portable-grep"
  | "non-retired-macos-runner"
  | "explicit-sha256sum"
  | "fail-closed-gh-release-view"
  | "invalid-workflow";

export interface HygieneFinding {
  readonly file: string;
  readonly rule: HygieneRule;
  readonly job: string | undefined;
  readonly step: string | undefined;
  readonly line: number | undefined;
  readonly message: string;
}

type JsonRecord = Readonly<Record<string, S.Json>>;

const isRecord = (v: unknown): v is JsonRecord =>
  Predicate.isObject(v) && !Arr.isArray(v);

const hasKey = (rec: JsonRecord, key: string): boolean => Rec.has(rec, key);

const RETIRED_MACOS_RE = /^macos-(\d+)(?:\.\d+)?(?:-[a-z0-9-]+)?$/iu;
const MACOS_LABEL_RE = /^macos(?:-[a-z0-9.-]+)?$/iu;
const MATRIX_EXPR_RE = /^\$\{\{\s*matrix\.([A-Za-z_][A-Za-z0-9_-]*)\s*\}\}$/u;
const RC_CAPTURE_RE = /^([A-Za-z_][A-Za-z0-9_]*)=\$\?$/u;
const HTTP_404_RE =
  /HTTP\/\[0-9\.\]\+ 404|HTTP\/[0-9.]+\s+404|status[^\n]*404|404[^\n]*status/iu;
const NON_ZERO_EXIT_RE =
  /\b(?:exit|return)\s+(?:[1-9]\d*|"\$[A-Za-z_][A-Za-z0-9_]*"|\$[A-Za-z_][A-Za-z0-9_]*)/u;
const GNU_REGEX_ESCAPES = new Set(["s", "S", "d", "D", "w", "W"]);

const GREP_OPTS_WITH_ARG = new Set([
  "-e",
  "-f",
  "-m",
  "-A",
  "-B",
  "-C",
  "-d",
  "-D",
  "--regexp",
  "--file",
  "--max-count",
  "--after-context",
  "--before-context",
  "--context",
  "--include",
  "--exclude",
  "--exclude-dir",
  "--label",
  "--binary-files",
  "--directories",
  "--devices",
  "--color",
  "--colour",
]);

const GREP_SHORT_ARG_CHARS = new Set(["e", "f", "m", "A", "B", "C", "d", "D"]);

const isRetiredMacosLabel = (value: string): boolean => {
  const match = RETIRED_MACOS_RE.exec(Str.trim(value));
  if (match === null) return false;
  const major = Number(match[1]);
  return Number.isInteger(major) && major < 15;
};

const commandBaseName = (word: string): string => {
  const parts = Str.split("/")(word);
  return parts[parts.length - 1] ?? word;
};

const unwrapCommandPrefix = (
  words: ReadonlyArray<ShellWord>
): ReadonlyArray<ShellWord> => {
  let idx = 0;
  while (idx < words.length) {
    const base = commandBaseName(words[idx]?.value ?? "");
    if (base === "env") {
      idx += 1;
      while (idx < words.length) {
        const w = words[idx]?.value ?? "";
        if (Str.includes("=")(w) && !Str.startsWith("-")(w)) {
          idx += 1;
          continue;
        }
        if (w === "--") {
          idx += 1;
          break;
        }
        if (Str.startsWith("-")(w)) {
          idx += 1;
          continue;
        }
        break;
      }
      continue;
    }
    if (
      base === "command" ||
      base === "exec" ||
      base === "sudo" ||
      base === "time"
    ) {
      idx += 1;
      while (idx < words.length) {
        const w = words[idx]?.value ?? "";
        if (w === "--") {
          idx += 1;
          break;
        }
        if (Str.startsWith("-")(w)) {
          idx += 1;
          continue;
        }
        break;
      }
      continue;
    }
    break;
  }
  return Arr.drop(words, idx);
};

const hasGnuEscape = (pattern: string): string | undefined => {
  let i = 0;
  while (i < pattern.length) {
    const ch = pattern[i] ?? "";
    if (ch === "\\") {
      const next = pattern[i + 1] ?? "";
      if (next === "\\") {
        i += 2;
        continue;
      }
      if (GNU_REGEX_ESCAPES.has(next)) {
        return `\\${next}`;
      }
      i += 2;
      continue;
    }
    i += 1;
  }
  return undefined;
};

const hasGlobPattern = (word: ShellWord): boolean => {
  if (word.hasUnquotedGlob) return true;
  const v = word.value;
  if (Str.includes("${{")(v)) return false;
  return Str.includes("*")(v) || Str.includes("?")(v);
};

const collectMatrixStrings = (matrix: JsonRecord): ReadonlyArray<string> => {
  const out: Array<string> = [];
  const visit = (node: unknown): void => {
    if (typeof node === "string") {
      out.push(node);
    } else if (Arr.isArray(node)) {
      for (const item of node) visit(item);
    } else if (isRecord(node)) {
      for (const value of Rec.values(node)) visit(value);
    }
  };
  visit(matrix);
  return out;
};

const matrixKeyValues = (
  matrix: JsonRecord,
  key: string
): { readonly values: ReadonlyArray<string>; readonly complete: boolean } => {
  const values: Array<string> = [];
  let complete = true;
  let sawAny = false;

  if (hasKey(matrix, key)) {
    const direct = matrix[key];
    if (Arr.isArray(direct)) {
      sawAny = true;
      for (const item of direct) {
        if (typeof item === "string") {
          values.push(item);
        } else {
          complete = false;
        }
      }
    } else {
      complete = false;
    }
  }

  if (hasKey(matrix, "include")) {
    const inc = matrix["include"];
    if (Arr.isArray(inc)) {
      for (const entry of inc) {
        if (isRecord(entry) && hasKey(entry, key)) {
          sawAny = true;
          const v = entry[key];
          if (typeof v === "string") {
            values.push(v);
          } else {
            complete = false;
          }
        } else if (!isRecord(entry)) {
          complete = false;
        }
      }
    } else {
      complete = false;
    }
  }

  if (!sawAny) {
    complete = false;
  }

  return { values, complete };
};

const isMacosCapable = (job: JsonRecord): boolean => {
  if (!hasKey(job, "runs-on")) return true;
  const runsOn = job["runs-on"];
  const strategy: unknown = hasKey(job, "strategy")
    ? job["strategy"]
    : undefined;
  const matrix =
    isRecord(strategy) &&
    hasKey(strategy, "matrix") &&
    isRecord(strategy["matrix"])
      ? strategy["matrix"]
      : undefined;

  const checkLabel = (label: string): boolean => {
    const trimmed = Str.trim(label);
    if (MACOS_LABEL_RE.test(trimmed)) return true;
    if (!Str.includes("${{")(trimmed)) return false;
    const match = MATRIX_EXPR_RE.exec(trimmed);
    if (match === null || matrix === undefined) return true;
    const key = match[1] ?? "";
    const resolved = matrixKeyValues(matrix, key);
    if (!resolved.complete) return true;
    return Arr.some(
      resolved.values,
      (v) => MACOS_LABEL_RE.test(Str.trim(v)) || Str.includes("${{")(v)
    );
  };

  if (typeof runsOn === "string") {
    return checkLabel(runsOn);
  }
  if (Arr.isArray(runsOn)) {
    return Arr.some(
      runsOn,
      (entry) => typeof entry !== "string" || checkLabel(entry)
    );
  }
  return true;
};

const auditGrepCommand = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cmd: ShellCommand;
  readonly macosCapable: boolean;
}): ReadonlyArray<HygieneFinding> => {
  const words = unwrapCommandPrefix(input.cmd.words);
  const name = commandBaseName(words[0]?.value ?? "");
  if (name !== "grep" && name !== "egrep") return [];

  const findings: Array<HygieneFinding> = [];
  let fixedStrings = false;
  let hasExplicitPattern = false;
  let afterDoubleDash = false;
  const patterns: Array<string> = [];

  for (let i = 1; i < words.length; i += 1) {
    const w = words[i]?.value ?? "";
    if (!afterDoubleDash && w === "--") {
      afterDoubleDash = true;
      continue;
    }
    if (!afterDoubleDash && Str.startsWith("--")(w)) {
      if (w === "--perl-regexp") {
        findings.push({
          file: input.file,
          rule: "portable-grep",
          job: input.job,
          step: input.step,
          line: input.cmd.line,
          message: `non-portable grep flag --perl-regexp`,
        });
      } else if (w === "--fixed-strings") {
        fixedStrings = true;
      } else if (Str.startsWith("--regexp=")(w)) {
        hasExplicitPattern = true;
        patterns.push(Str.slice("--regexp=".length)(w));
      } else if (Str.startsWith("--file=")(w)) {
        hasExplicitPattern = true;
      } else if (GREP_OPTS_WITH_ARG.has(w)) {
        if (w === "--regexp") {
          hasExplicitPattern = true;
          const next = words[i + 1]?.value;
          if (next !== undefined) patterns.push(next);
        } else if (w === "--file") {
          hasExplicitPattern = true;
        }
        i += 1;
      }
      continue;
    }
    if (!afterDoubleDash && Str.startsWith("-")(w) && w.length > 1) {
      let idx = 1;
      while (idx < w.length) {
        const flag = w[idx] ?? "";
        if (flag === "P") {
          findings.push({
            file: input.file,
            rule: "portable-grep",
            job: input.job,
            step: input.step,
            line: input.cmd.line,
            message: `non-portable grep -P flag`,
          });
        } else if (flag === "F") {
          fixedStrings = true;
        } else if (GREP_SHORT_ARG_CHARS.has(flag)) {
          const rest = Str.slice(idx + 1)(w);
          if (flag === "e") {
            hasExplicitPattern = true;
            if (rest.length > 0) {
              patterns.push(rest);
            } else {
              const next = words[i + 1]?.value;
              if (next !== undefined) patterns.push(next);
              i += 1;
            }
          } else if (flag === "f") {
            hasExplicitPattern = true;
            if (rest.length === 0) i += 1;
          } else if (rest.length === 0) {
            i += 1;
          }
          break;
        }
        idx += 1;
      }
      continue;
    }
    if (!hasExplicitPattern) {
      patterns.push(w);
      hasExplicitPattern = true;
    }
    break;
  }

  if (input.macosCapable && !fixedStrings) {
    for (const pattern of patterns) {
      const escaped = hasGnuEscape(pattern);
      if (escaped !== undefined) {
        findings.push({
          file: input.file,
          rule: "portable-grep",
          job: input.job,
          step: input.step,
          line: input.cmd.line,
          message: `non-portable GNU grep escape ${escaped} on macOS-capable runner (use POSIX [[:space:]]/[[:digit:]]/[[:alnum:]]_ classes)`,
        });
      }
    }
  }

  return findings;
};

const auditSha256sumCommand = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cmd: ShellCommand;
}): ReadonlyArray<HygieneFinding> => {
  const words = unwrapCommandPrefix(input.cmd.words);
  const name = commandBaseName(words[0]?.value ?? "");
  if (name !== "sha256sum" && name !== "shasum") return [];

  const findings: Array<HygieneFinding> = [];
  let afterDoubleDash = false;

  for (let i = 1; i < words.length; i += 1) {
    const word = words[i];
    if (word === undefined) continue;
    const v = word.value;
    if (!afterDoubleDash && v === "--") {
      afterDoubleDash = true;
      continue;
    }
    if (!afterDoubleDash && Str.startsWith("-")(v) && v.length > 1) {
      if (name === "shasum" && (v === "-a" || v === "--algorithm")) {
        i += 1;
      }
      continue;
    }
    if (hasGlobPattern(word)) {
      findings.push({
        file: input.file,
        rule: "explicit-sha256sum",
        job: input.job,
        step: input.step,
        line: input.cmd.line,
        message: `wildcard ${name} input "${word.raw}" (list explicit artifact filenames instead)`,
      });
    }
  }

  return findings;
};

const isGhReleaseView = (words: ReadonlyArray<ShellWord>): boolean => {
  const base = unwrapCommandPrefix(words);
  return (
    base.length >= 3 &&
    commandBaseName(base[0]?.value ?? "") === "gh" &&
    base[1]?.value === "release" &&
    base[2]?.value === "view"
  );
};

const isVarCheckedInScript = (script: string, rcVar: string): boolean => {
  const escaped = Str.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")(rcVar);
  const re = new RegExp(`\\$(?:${escaped}\\b|\\{${escaped}\\})`, "u");
  return re.test(script);
};

const hasFailClosed404Verification = (
  cleanedScript: string,
  commands: ReadonlyArray<ShellCommand>,
  viewIndex: number,
  rcVar: string
): boolean => {
  const viewLine = commands[viewIndex]?.line ?? 0;
  const tailLines = Arr.drop(Str.split("\n")(cleanedScript), viewLine);
  const relevantText = Arr.join(tailLines, "\n");
  const checksVar = isVarCheckedInScript(relevantText, rcVar);
  if (!checksVar) return false;

  const hasApiProbe = Arr.some(commands, (c) => {
    if (c.isPureAssignment || c.line <= viewLine) return false;
    const base = unwrapCommandPrefix(c.words);
    if (base.length < 2) return false;
    if (commandBaseName(base[0]?.value ?? "") !== "gh") return false;
    if (base[1]?.value !== "api") return false;
    return Arr.some(
      base,
      (w) =>
        w.value === "-i" ||
        w.value === "--include" ||
        Str.includes("/releases/tags/")(w.value)
    );
  });

  if (!hasApiProbe) return false;
  if (!HTTP_404_RE.test(relevantText)) return false;
  if (!NON_ZERO_EXIT_RE.test(relevantText)) return false;
  return true;
};

const auditGhReleaseView = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cleanedScript: string;
  readonly commands: ReadonlyArray<ShellCommand>;
}): ReadonlyArray<HygieneFinding> => {
  const findings: Array<HygieneFinding> = [];

  for (let i = 0; i < input.commands.length; i += 1) {
    const cmd = input.commands[i];
    if (
      cmd === undefined ||
      cmd.isPureAssignment ||
      !isGhReleaseView(cmd.words)
    ) {
      continue;
    }

    const effectiveConnector = cmd.insideSubstitution
      ? cmd.outerConnectorAfter
      : cmd.connectorAfter;

    if (cmd.inConditional || cmd.negated) {
      findings.push({
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view inside conditional/negation (must capture exit code and verify HTTP 404 before treating release as missing)`,
      });
      continue;
    }

    if (cmd.connectorAfter === "||") {
      const next = input.commands[i + 1];
      const nextText =
        next !== undefined && next.words.length === 1
          ? (next.words[0]?.raw ?? "")
          : "";
      const rcMatch = RC_CAPTURE_RE.exec(nextText);
      if (rcMatch === null) {
        findings.push({
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback (must capture exit code into a variable and verify HTTP 404)`,
        });
        continue;
      }
      const rcVar = rcMatch[1] ?? "";
      if (
        !hasFailClosed404Verification(
          input.cleanedScript,
          input.commands,
          i,
          rcVar
        )
      ) {
        findings.push({
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `gh release view captures ${rcVar} without a fail-closed HTTP 404 check (verify HTTP 404 via gh api -i and exit non-zero otherwise)`,
        });
      }
      continue;
    }

    if (cmd.insideSubstitution && effectiveConnector === "||") {
      const captureRaw =
        cmd.outerNextWords.length === 1 ? cmd.outerNextWords[0] : undefined;
      const captureMatch =
        captureRaw !== undefined ? RC_CAPTURE_RE.exec(captureRaw) : null;
      if (captureMatch === null) {
        findings.push({
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback (must capture exit code into a variable and verify HTTP 404)`,
        });
        continue;
      }
      const rcVar = captureMatch[1] ?? "";
      if (
        !hasFailClosed404Verification(
          input.cleanedScript,
          input.commands,
          i,
          rcVar
        )
      ) {
        findings.push({
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `gh release view captures ${rcVar} without a fail-closed HTTP 404 check (verify HTTP 404 via gh api -i and exit non-zero otherwise)`,
        });
      }
      continue;
    }

    if (cmd.connectorAfter === "&&" || effectiveConnector === "&&") {
      findings.push({
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view chained with && (suppresses set -e; capture exit code and verify HTTP 404)`,
      });
      continue;
    }

    if (!cmd.errexit) {
      findings.push({
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `bare gh release view with errexit disabled (set +e) fails open`,
      });
    }
  }

  return findings;
};

const auditScript = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly script: string;
  readonly macosCapable: boolean;
}): ReadonlyArray<HygieneFinding> => {
  const cleaned = stripShellCommentsAndHeredocs(input.script);
  const commands = parseShellCommands({ script: input.script });
  const nonAssign = Arr.filter(commands, (cmd) => !cmd.isPureAssignment);
  return [
    ...Arr.flatMap(nonAssign, (cmd) =>
      auditGrepCommand({
        file: input.file,
        job: input.job,
        step: input.step,
        cmd,
        macosCapable: input.macosCapable,
      })
    ),
    ...Arr.flatMap(nonAssign, (cmd) =>
      auditSha256sumCommand({
        file: input.file,
        job: input.job,
        step: input.step,
        cmd,
      })
    ),
    ...auditGhReleaseView({
      file: input.file,
      job: input.job,
      step: input.step,
      cleanedScript: cleaned,
      commands,
    }),
  ];
};

const auditRunners = (input: {
  readonly file: string;
  readonly jobId: string;
  readonly job: JsonRecord;
}): ReadonlyArray<HygieneFinding> => {
  const findings: Array<HygieneFinding> = [];
  const check = (value: string, where: string): void => {
    if (isRetiredMacosLabel(value)) {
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

  if (hasKey(input.job, "runs-on")) {
    const runsOn = input.job["runs-on"];
    if (typeof runsOn === "string") {
      check(runsOn, "runs-on");
    } else if (Arr.isArray(runsOn)) {
      for (const label of runsOn) {
        if (typeof label === "string") check(label, "runs-on");
      }
    }
  }

  const strategy: unknown = hasKey(input.job, "strategy")
    ? input.job["strategy"]
    : undefined;
  if (
    isRecord(strategy) &&
    hasKey(strategy, "matrix") &&
    isRecord(strategy["matrix"])
  ) {
    for (const label of collectMatrixStrings(strategy["matrix"])) {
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

      const macosCapable = isMacosCapable(rawJob);
      const runnerFindings = auditRunners({
        file: input.file,
        jobId,
        job: rawJob,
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
          return auditScript({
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
