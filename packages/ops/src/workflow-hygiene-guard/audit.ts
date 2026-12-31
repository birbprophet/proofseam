import { parseWorkflowYaml } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  parseShellScript,
  type ShellCommand,
  type ShellPipeline,
  type ShellStatement,
  type ShellWord,
} from "./shell.ts";

type HygieneRule =
  | "portable-grep"
  | "non-retired-macos-runner"
  | "allowed-runner"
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
const VAR_ASSIGN_RE = /^([A-Za-z_][A-Za-z0-9_]*)=(.*)$/su;
const SIMPLE_VAR_REF_RE =
  /^\$(?:([A-Za-z_][A-Za-z0-9_]*)|\{([A-Za-z_][A-Za-z0-9_]*)\})$/u;
const POS_INT_RE = /^[1-9]\d*$/u;
const BRACKET_GLOB_RE = /\[[^\]]+\]/u;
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
]);

const GREP_SHORT_ARG_CHARS = new Set(["e", "f", "m", "A", "B", "C", "d", "D"]);

const escapeRegex = (value: string): string =>
  Str.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")(value);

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

const extractParamFallback = (body: string): string => {
  let i = 0;
  if (body[0] === "#") return "";
  while (i < body.length) {
    const ch = body[i] ?? "";
    if (
      (ch >= "a" && ch <= "z") ||
      (ch >= "A" && ch <= "Z") ||
      (ch >= "0" && ch <= "9") ||
      ch === "_" ||
      ch === "@" ||
      ch === "*"
    ) {
      i += 1;
      continue;
    }
    break;
  }
  if (body[i] === "[") {
    while (i < body.length && body[i] !== "]") i += 1;
    if (body[i] === "]") i += 1;
  }
  const rest = Str.slice(i)(body);
  if (rest.length === 0) return "";
  if (
    Str.startsWith(":-")(rest) ||
    Str.startsWith(":=")(rest) ||
    Str.startsWith(":+")(rest)
  ) {
    return stripExpansionsForGlob(Str.slice(2)(rest));
  }
  if (
    Str.startsWith("-")(rest) ||
    Str.startsWith("=")(rest) ||
    Str.startsWith("+")(rest)
  ) {
    return stripExpansionsForGlob(Str.slice(1)(rest));
  }
  return "";
};

const stripExpansionsForGlob = (value: string): string => {
  let out = "";
  let i = 0;
  while (i < value.length) {
    const ch = value[i] ?? "";
    if (ch === "$" && value[i + 1] === "{") {
      if (value[i + 2] === "{") {
        i += 3;
        let inSingle = false;
        while (i < value.length) {
          const gch = value[i] ?? "";
          if (inSingle) {
            if (gch === "'") inSingle = false;
            i += 1;
            continue;
          }
          if (gch === "'") {
            inSingle = true;
            i += 1;
            continue;
          }
          if (gch === "}" && value[i + 1] === "}") {
            i += 2;
            break;
          }
          i += 1;
        }
        continue;
      }
      const start = i + 2;
      i += 2;
      let depth = 1;
      let inSingle = false;
      let inDouble = false;
      while (i < value.length && depth > 0) {
        const pch = value[i] ?? "";
        if (inSingle) {
          if (pch === "'") inSingle = false;
          i += 1;
          continue;
        }
        if (inDouble) {
          if (pch === "\\") {
            i += 2;
            continue;
          }
          if (pch === '"') inDouble = false;
          i += 1;
          continue;
        }
        if (pch === "\\") {
          i += 2;
          continue;
        }
        if (pch === "'") {
          inSingle = true;
          i += 1;
          continue;
        }
        if (pch === '"') {
          inDouble = true;
          i += 1;
          continue;
        }
        if (pch === "$" && value[i + 1] === "{") {
          depth += 1;
          i += 2;
          continue;
        }
        if (pch === "}") {
          depth -= 1;
          if (depth === 0) {
            out += extractParamFallback(Str.slice(start, i)(value));
            i += 1;
            break;
          }
          i += 1;
          continue;
        }
        i += 1;
      }
      continue;
    }
    out += ch;
    i += 1;
  }
  return out;
};

const hasGlobPattern = (word: ShellWord): boolean => {
  if (word.hasUnquotedGlob) return true;
  const stripped = stripExpansionsForGlob(word.value);
  return (
    Str.includes("*")(stripped) ||
    Str.includes("?")(stripped) ||
    BRACKET_GLOB_RE.test(stripped)
  );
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
        } else if (!isRecord(entry) || !hasKey(matrix, key)) {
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

interface ParsedGrep {
  readonly isGrep: boolean;
  readonly perlFlags: ReadonlyArray<string>;
  readonly fixedStrings: boolean;
  readonly fixedStringsAny: boolean;
  readonly extendedRegexp: boolean;
  readonly ignoreCase: boolean;
  readonly lineRegexp: boolean;
  readonly filesWithoutMatch: boolean;
  readonly hasPatternFile: boolean;
  readonly invertMatch: boolean;
  readonly patterns: ReadonlyArray<string>;
  readonly fileArgs: ReadonlyArray<string>;
}

const parseGrepCommand = (words: ReadonlyArray<ShellWord>): ParsedGrep => {
  const unwrapped = unwrapCommandPrefix(words);
  const name = commandBaseName(unwrapped[0]?.value ?? "");
  if (name !== "grep" && name !== "egrep") {
    return {
      isGrep: false,
      perlFlags: [],
      fixedStrings: false,
      fixedStringsAny: false,
      extendedRegexp: false,
      ignoreCase: false,
      lineRegexp: false,
      filesWithoutMatch: false,
      hasPatternFile: false,
      invertMatch: false,
      patterns: [],
      fileArgs: [],
    };
  }

  const perlFlags: Array<string> = [];
  let fixedStrings = false;
  let fixedStringsAny = false;
  let extendedRegexp = name === "egrep";
  let ignoreCase = false;
  let lineRegexp = false;
  let filesWithoutMatch = false;
  let hasPatternFile = false;
  let invertMatch = false;
  let hasExplicitPattern = false;
  let sawPositional = false;
  let afterDoubleDash = false;
  const patterns: Array<string> = [];
  const fileArgs: Array<string> = [];

  for (let i = 1; i < unwrapped.length; i += 1) {
    const w = unwrapped[i]?.value ?? "";
    if (!afterDoubleDash && w === "--") {
      afterDoubleDash = true;
      continue;
    }
    if (!afterDoubleDash && Str.startsWith("--")(w)) {
      if (w === "--perl-regexp") {
        perlFlags.push("--perl-regexp");
      } else if (w === "--extended-regexp") {
        if (!sawPositional) extendedRegexp = true;
      } else if (w === "--fixed-strings") {
        fixedStringsAny = true;
        if (!sawPositional) fixedStrings = true;
      } else if (w === "--ignore-case") {
        if (!sawPositional) ignoreCase = true;
      } else if (w === "--line-regexp") {
        if (!sawPositional) lineRegexp = true;
      } else if (w === "--files-without-match") {
        filesWithoutMatch = true;
      } else if (w === "--invert-match") {
        invertMatch = true;
      } else if (Str.startsWith("--regexp=")(w)) {
        hasExplicitPattern = true;
        patterns.push(Str.slice("--regexp=".length)(w));
      } else if (Str.startsWith("--file=")(w)) {
        hasExplicitPattern = true;
        hasPatternFile = true;
      } else if (GREP_OPTS_WITH_ARG.has(w)) {
        if (w === "--regexp") {
          hasExplicitPattern = true;
          const next = unwrapped[i + 1]?.value;
          if (next !== undefined) patterns.push(next);
        } else if (w === "--file") {
          hasExplicitPattern = true;
          hasPatternFile = true;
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
          perlFlags.push("-P");
        } else if (flag === "E") {
          if (!sawPositional) extendedRegexp = true;
        } else if (flag === "F") {
          fixedStringsAny = true;
          if (!sawPositional) fixedStrings = true;
        } else if (flag === "i") {
          if (!sawPositional) ignoreCase = true;
        } else if (flag === "x") {
          if (!sawPositional) lineRegexp = true;
        } else if (flag === "L") {
          filesWithoutMatch = true;
        } else if (flag === "v") {
          invertMatch = true;
        } else if (GREP_SHORT_ARG_CHARS.has(flag)) {
          const rest = Str.slice(idx + 1)(w);
          if (flag === "e") {
            hasExplicitPattern = true;
            if (rest.length > 0) {
              patterns.push(rest);
            } else {
              const next = unwrapped[i + 1]?.value;
              if (next !== undefined) patterns.push(next);
              i += 1;
            }
          } else if (flag === "f") {
            hasExplicitPattern = true;
            hasPatternFile = true;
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
    sawPositional = true;
    if (!hasExplicitPattern) {
      patterns.push(w);
      hasExplicitPattern = true;
    } else {
      fileArgs.push(w);
    }
  }

  return {
    isGrep: true,
    perlFlags,
    fixedStrings,
    fixedStringsAny,
    extendedRegexp,
    ignoreCase,
    lineRegexp,
    filesWithoutMatch,
    hasPatternFile,
    invertMatch,
    patterns,
    fileArgs,
  };
};

const auditGrepCommand = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cmd: ShellCommand;
  readonly macosCapable: boolean;
}): ReadonlyArray<HygieneFinding> => {
  const parsed = parseGrepCommand(input.cmd.words);
  if (!parsed.isGrep) return [];

  const findings: Array<HygieneFinding> = [];
  for (const flag of parsed.perlFlags) {
    findings.push({
      file: input.file,
      rule: "portable-grep",
      job: input.job,
      step: input.step,
      line: input.cmd.line,
      message: `non-portable grep flag ${flag}`,
    });
  }

  if (input.macosCapable && !parsed.fixedStrings) {
    for (const pattern of parsed.patterns) {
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

const isGhApiProbe = (words: ReadonlyArray<ShellWord>): boolean => {
  const base = unwrapCommandPrefix(words);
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
};

const isVarRefTo = (value: string, varName: string): boolean => {
  const trimmed = Str.trim(value);
  return trimmed === `$${varName}` || trimmed === `\${${varName}}`;
};

const isNonZeroExitCommand = (cmd: ShellCommand, rcVar: string): boolean => {
  if (cmd.isPureAssignment) return false;
  const base = unwrapCommandPrefix(cmd.words);
  const head = base[0]?.value ?? "";
  if (head !== "exit" && head !== "return") return false;
  const arg = base[1]?.value ?? "";
  if (POS_INT_RE.test(arg)) return true;
  if (isVarRefTo(arg, rcVar)) return true;
  return false;
};

const isAnyExitCommand = (cmd: ShellCommand): boolean => {
  if (cmd.isPureAssignment) return false;
  const base = unwrapCommandPrefix(cmd.words);
  const head = base[0]?.value ?? "";
  return head === "exit" || head === "return";
};

const statementTerminates = (
  stmt: ShellStatement,
  nonZeroOnly: boolean,
  rcVar: string
): boolean => {
  if (stmt.kind === "pipeline") {
    if (stmt.pipeline.commands.length !== 1) return false;
    const only = stmt.pipeline.commands[0];
    if (only === undefined) return false;
    return nonZeroOnly
      ? isNonZeroExitCommand(only, rcVar)
      : isAnyExitCommand(only);
  }
  if (stmt.kind === "group") {
    return blockTerminates(stmt.body, nonZeroOnly, rcVar);
  }
  if (stmt.elseBody === undefined) return false;
  return (
    Arr.every(stmt.branches, (b) =>
      blockTerminates(b.body, nonZeroOnly, rcVar)
    ) && blockTerminates(stmt.elseBody, nonZeroOnly, rcVar)
  );
};

const blockTerminates = (
  stmts: ReadonlyArray<ShellStatement>,
  nonZeroOnly: boolean,
  rcVar: string
): boolean => {
  let prevConnector = "";
  for (const st of stmts) {
    const conn =
      st.kind === "pipeline" ? st.pipeline.connectorAfter : st.connectorAfter;
    const isConditionalChained =
      prevConnector === "&&" || prevConnector === "||";
    const isChainedForward = conn === "&&" || conn === "||";
    if (!isConditionalChained && !isChainedForward) {
      if (statementTerminates(st, nonZeroOnly, rcVar)) return true;
    }
    prevConnector = conn;
  }
  return false;
};

const classifyRcCheck = (
  condition: ReadonlyArray<ShellStatement>,
  rcVar: string
): "eq-zero" | "ne-zero" | undefined => {
  if (condition.length !== 1) return undefined;
  const only = condition[0];
  if (only === undefined || only.kind !== "pipeline") return undefined;
  if (only.pipeline.commands.length !== 1) return undefined;
  const cmd = only.pipeline.commands[0];
  if (cmd === undefined || cmd.isPureAssignment) return undefined;
  const words = unwrapCommandPrefix(cmd.words);
  const head = words[0]?.value ?? "";
  let negated = only.pipeline.negated;

  if (head === "((" && words[2]?.value === "))") {
    const expr = Str.trim(words[1]?.value ?? "");
    const varPat = `(?:\\$\\{${escapeRegex(rcVar)}\\}|\\$${escapeRegex(rcVar)}|${escapeRegex(rcVar)})`;
    const neRe = new RegExp(
      `^(?:${varPat}\\s*(?:!=|>)\\s*0|0\\s*(?:!=|<)\\s*${varPat}|${varPat})$`,
      "u"
    );
    const eqRe = new RegExp(
      `^(?:${varPat}\\s*==\\s*0|0\\s*==\\s*${varPat})$`,
      "u"
    );
    if (neRe.test(expr)) return negated ? "eq-zero" : "ne-zero";
    if (eqRe.test(expr)) return negated ? "ne-zero" : "eq-zero";
    return undefined;
  }

  if (head !== "[" && head !== "[[" && head !== "test") return undefined;
  let inner = Arr.drop(words, 1);
  if (head === "[" && inner[inner.length - 1]?.value === "]") {
    inner = Arr.take(inner, inner.length - 1);
  } else if (head === "[[" && inner[inner.length - 1]?.value === "]]") {
    inner = Arr.take(inner, inner.length - 1);
  }
  while (inner[0]?.value === "!") {
    negated = !negated;
    inner = Arr.drop(inner, 1);
  }
  if (inner.length !== 3) return undefined;
  const lhs = inner[0]?.value ?? "";
  const op = inner[1]?.value ?? "";
  const rhs = inner[2]?.value ?? "";

  const lhsIsRc = isVarRefTo(lhs, rcVar);
  const rhsIsRc = isVarRefTo(rhs, rcVar);
  const lhsIsZero = lhs === "0";
  const rhsIsZero = rhs === "0";

  if ((lhsIsRc && rhsIsZero) || (rhsIsRc && lhsIsZero)) {
    if (op === "-eq" || op === "=" || op === "==") {
      return negated ? "ne-zero" : "eq-zero";
    }
    if (op === "-ne" || op === "!=") {
      return negated ? "eq-zero" : "ne-zero";
    }
    if ((op === "-gt" && lhsIsRc) || (op === "-lt" && rhsIsRc)) {
      return negated ? "eq-zero" : "ne-zero";
    }
  }
  return undefined;
};

interface ResponseTokens {
  readonly vars: Set<string>;
  readonly literals: Set<string>;
}

const recordResponseTarget = (target: string, tokens: ResponseTokens): void => {
  const trimmed = Str.trim(target);
  if (trimmed.length === 0 || trimmed === "/dev/null") return;
  const match = SIMPLE_VAR_REF_RE.exec(trimmed);
  if (match !== null) {
    const name = match[1] ?? match[2] ?? "";
    if (name.length > 0) tokens.vars.add(name);
    return;
  }
  tokens.literals.add(trimmed);
};

const textReferencesResponse = (
  text: string,
  tokens: ResponseTokens
): boolean => {
  for (const v of tokens.vars) {
    const re = new RegExp(
      `\\$(?:${escapeRegex(v)}\\b|\\{${escapeRegex(v)}(?:\\}|[:#%/-]))`,
      "u"
    );
    if (re.test(text)) return true;
  }
  for (const lit of tokens.literals) {
    if (Str.includes(lit)(text)) return true;
  }
  return false;
};

const commandReferencesResponse = (
  cmd: ShellCommand,
  tokens: ResponseTokens
): boolean => {
  if (Arr.some(cmd.words, (w) => textReferencesResponse(w.value, tokens))) {
    return true;
  }
  if (
    Arr.some(cmd.redirects, (r) => textReferencesResponse(r.target, tokens))
  ) {
    return true;
  }
  return Arr.some(cmd.subCommands, (sub) =>
    commandReferencesResponse(sub, tokens)
  );
};

const POSIX_CHAR_CLASSES = new Map<string, string>([
  ["space", " \\t\\r\\n\\v\\f"],
  ["blank", " \\t"],
  ["digit", "0-9"],
  ["alnum", "A-Za-z0-9"],
  ["alpha", "A-Za-z"],
  ["lower", "a-z"],
  ["upper", "A-Z"],
  ["xdigit", "0-9A-Fa-f"],
]);

const ERE_ALLOWED_ESCAPES = new Set([
  "^",
  "$",
  "\\",
  ".",
  "*",
  "+",
  "?",
  "(",
  ")",
  "[",
  "]",
  "{",
  "}",
  "|",
  "/",
  "s",
  "S",
  "d",
  "D",
  "w",
  "W",
]);

const isAsciiDigit = (ch: string): boolean => ch >= "0" && ch <= "9";

const isQuantifierStart = (ch: string): boolean =>
  ch === "?" || ch === "*" || ch === "+" || ch === "{";

const compileRegex = (source: string, flags: string): RegExp | undefined => {
  const res = Result.try({
    try: () => new RegExp(source, flags),
    catch: () => undefined,
  });
  return Result.isSuccess(res) ? res.success : undefined;
};

const HTTP_404_PREFIX_POSITIVES: ReadonlyArray<string> = [
  "HTTP/2 ",
  "HTTP/1.1 ",
];

const HTTP_404_PREFIX_NEGATIVES: ReadonlyArray<string> = [
  "",
  "HTTP/2",
  "HTTP/2 500 ",
  "HTTP/2 1",
  "HTTP/2 foo ",
  "X HTTP/2 ",
];

const HTTP_404_POSITIVE_PROBES: ReadonlyArray<string> = [
  "HTTP/2 404",
  "HTTP/1.1 404 Not Found",
];

const buildHttp404NegativeProbes = (): ReadonlyArray<string> => {
  const probes: Array<string> = [
    "",
    "404",
    "HTTP/2 ",
    "HTTP/2 40",
    "HTTP/2404",
    "HTTP/2 4040",
    "HTTP/2 4041",
    "HTTP/2 4044",
    "HTTP/2 4049",
    "HTTP/2 404500",
    "HTTP/2 404404",
    "HTTP/2 1404",
    "HTTP/2 500404",
    "HTTP/2 40a",
    "HTTP/2 40x",
    "HTTP/2 404a",
    "HTTP/2 404t",
    "HTTP/2 404x",
    "HTTP/2 404-foo",
    "HTTP/2 404/bar",
    "HTTP/2 500 404",
    "HTTP/2 500 foo 404",
    "HTTP/2 500 HTTP/2 404",
    "HTTP/1.1 500 HTTP/1.1 404 Not Found",
    "X-Upstream: HTTP/2 404",
  ];
  for (let code = 0; code <= 999; code += 1) {
    if (code === 404) continue;
    const d1 = Math.floor(code / 100);
    const d2 = Math.floor((code % 100) / 10);
    const d3 = code % 10;
    const text = `${d1}${d2}${d3}`;
    probes.push(`HTTP/2 ${text}`);
    probes.push(`HTTP/1.1 ${text} Error`);
  }
  return probes;
};

const HTTP_404_NEGATIVE_PROBES = buildHttp404NegativeProbes();

const parseBraceQuantifier = (
  pattern: string,
  start: number
):
  | { readonly text: string; readonly end: number; readonly max: number }
  | undefined => {
  let closeIdx = start + 1;
  while (closeIdx < pattern.length && pattern[closeIdx] !== "}") {
    closeIdx += 1;
  }
  if (closeIdx >= pattern.length) return undefined;
  const body = Str.slice(start + 1, closeIdx)(pattern);
  const match = /^(\d+)(?:,(\d*))?$/u.exec(body);
  if (match === null) return undefined;
  const min = Number(match[1]);
  if (!Number.isInteger(min) || min > 16) return undefined;
  if (match[2] === undefined) {
    return { text: `{${min}}`, end: closeIdx + 1, max: min };
  }
  if (match[2] === "") {
    return {
      text: `{${min},}`,
      end: closeIdx + 1,
      max: Number.POSITIVE_INFINITY,
    };
  }
  const max = Number(match[2]);
  if (!Number.isInteger(max) || max > 16 || max < min) return undefined;
  return { text: `{${min},${max}}`, end: closeIdx + 1, max };
};

const parsePosixBracket = (
  pattern: string,
  start: number
): { readonly js: string; readonly end: number } | undefined => {
  let i = start + 1;
  let cls = "[";
  if (i < pattern.length && pattern[i] === "^") {
    cls += "^";
    i += 1;
  }
  if (i < pattern.length && pattern[i] === "]") {
    cls += "\\]";
    i += 1;
  }
  while (i < pattern.length) {
    const ch = pattern[i] ?? "";
    if (ch === "]") {
      return { js: `${cls}]`, end: i + 1 };
    }
    if (ch === "[") {
      const next = pattern[i + 1] ?? "";
      if (next === ":") {
        let endClass = i + 2;
        while (
          endClass + 1 < pattern.length &&
          !(pattern[endClass] === ":" && pattern[endClass + 1] === "]")
        ) {
          endClass += 1;
        }
        if (endClass + 1 >= pattern.length) return undefined;
        const name = Str.slice(i + 2, endClass)(pattern);
        const mapped = POSIX_CHAR_CLASSES.get(name);
        if (mapped === undefined) return undefined;
        cls += mapped;
        i = endClass + 2;
        continue;
      }
      if (next === "." || next === "=") return undefined;
      cls += "\\[";
      i += 1;
      continue;
    }
    if (ch === "\\") {
      cls += "\\\\";
      i += 1;
      continue;
    }
    cls += ch;
    i += 1;
  }
  return undefined;
};

const splitAndTranslateHttp404Ere = (
  pattern: string
):
  | {
      readonly prefixJs: string;
      readonly fullJs: string;
      readonly suffixRaw: string;
    }
  | undefined => {
  let i = 0;
  let out = "";
  let parenDepth = 0;
  const groupHasQuantifier: Array<boolean> = [];
  let lastAtomWasQuantifiable = false;
  let lastAtomWasQuantified = false;
  let lastGroupHadQuantifier = false;
  let prefixJs: string | undefined = undefined;
  let suffixStartRaw: number | undefined = undefined;

  while (i < pattern.length) {
    const ch = pattern[i] ?? "";
    if (
      parenDepth === 0 &&
      prefixJs === undefined &&
      ch === "4" &&
      Str.slice(i, i + 3)(pattern) === "404"
    ) {
      const prev = i > 0 ? (pattern[i - 1] ?? "") : "";
      const next = i + 3 < pattern.length ? (pattern[i + 3] ?? "") : "";
      if (
        !isAsciiDigit(prev) &&
        !isAsciiDigit(next) &&
        !isQuantifierStart(next)
      ) {
        prefixJs = out;
        suffixStartRaw = i + 3;
        out += "404";
        i += 3;
        lastAtomWasQuantifiable = false;
        lastAtomWasQuantified = false;
        lastGroupHadQuantifier = false;
        continue;
      }
    }

    if (ch === "[") {
      const parsed = parsePosixBracket(pattern, i);
      if (parsed === undefined) return undefined;
      out += parsed.js;
      i = parsed.end;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === "\\") {
      if (i + 1 >= pattern.length) return undefined;
      const next = pattern[i + 1] ?? "";
      if (!ERE_ALLOWED_ESCAPES.has(next)) return undefined;
      out += `\\${next}`;
      i += 2;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === "(") {
      if (pattern[i + 1] === "?" || parenDepth >= 3) return undefined;
      parenDepth += 1;
      groupHasQuantifier.push(false);
      out += "(";
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === ")") {
      if (parenDepth === 0) return undefined;
      parenDepth -= 1;
      const innerHadQ = groupHasQuantifier.pop() ?? false;
      if (innerHadQ && groupHasQuantifier.length > 0) {
        groupHasQuantifier[groupHasQuantifier.length - 1] = true;
      }
      out += ")";
      i += 1;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = innerHadQ;
      continue;
    }

    if (ch === "|") {
      if (parenDepth === 0) return undefined;
      out += "|";
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (isQuantifierStart(ch)) {
      if (!lastAtomWasQuantifiable || lastAtomWasQuantified) return undefined;
      if (ch === "{") {
        const parsed = parseBraceQuantifier(pattern, i);
        if (parsed === undefined) return undefined;
        if (lastGroupHadQuantifier && parsed.max > 1) return undefined;
        out += parsed.text;
        i = parsed.end;
      } else {
        if (lastGroupHadQuantifier && ch !== "?") return undefined;
        out += ch;
        i += 1;
      }
      lastAtomWasQuantified = true;
      if (groupHasQuantifier.length > 0) {
        groupHasQuantifier[groupHasQuantifier.length - 1] = true;
      }
      continue;
    }

    if (ch === "^" || ch === "$") {
      out += ch;
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    out += ch;
    i += 1;
    lastAtomWasQuantifiable = true;
    lastAtomWasQuantified = false;
    lastGroupHadQuantifier = false;
  }

  if (
    parenDepth !== 0 ||
    prefixJs === undefined ||
    suffixStartRaw === undefined
  ) {
    return undefined;
  }

  return {
    prefixJs,
    fullJs: out,
    suffixRaw: Str.slice(suffixStartRaw)(pattern),
  };
};

const isExclusivelyHttp404Regex = (
  pattern: string,
  ignoreCase: boolean,
  lineRegexp: boolean,
  allowExact404: boolean
): boolean => {
  if (
    pattern.length === 0 ||
    pattern.length > 128 ||
    Str.includes("\n")(pattern) ||
    Str.includes("\r")(pattern)
  ) {
    return false;
  }
  if (
    allowExact404 &&
    (pattern === "^404$" || (lineRegexp && pattern === "404"))
  ) {
    return true;
  }
  if (!Str.startsWith("^")(pattern)) {
    return false;
  }
  const split = splitAndTranslateHttp404Ere(pattern);
  if (split === undefined) return false;
  if (split.suffixRaw.length === 0 || /\d/u.test(split.suffixRaw)) {
    return false;
  }
  const flags = ignoreCase ? "iu" : "u";
  const prefixRe = compileRegex(`(?:${split.prefixJs})$`, flags);
  const fullRe = compileRegex(
    lineRegexp ? `^(?:${split.fullJs})$` : split.fullJs,
    flags
  );
  if (prefixRe === undefined || fullRe === undefined) return false;
  if (
    !Arr.every(HTTP_404_PREFIX_POSITIVES, (sample) => prefixRe.test(sample))
  ) {
    return false;
  }
  if (Arr.some(HTTP_404_PREFIX_NEGATIVES, (sample) => prefixRe.test(sample))) {
    return false;
  }
  if (!Arr.every(HTTP_404_POSITIVE_PROBES, (sample) => fullRe.test(sample))) {
    return false;
  }
  if (Arr.some(HTTP_404_NEGATIVE_PROBES, (sample) => fullRe.test(sample))) {
    return false;
  }
  return true;
};

const isGrepExclusively404 = (
  grep: ParsedGrep,
  referencesStatusVar: boolean
): boolean => {
  if (
    !grep.isGrep ||
    grep.perlFlags.length > 0 ||
    grep.hasPatternFile ||
    grep.filesWithoutMatch ||
    grep.patterns.length === 0
  ) {
    return false;
  }
  if (grep.fixedStringsAny) {
    if (grep.extendedRegexp || !grep.fixedStrings || !grep.lineRegexp) {
      return false;
    }
    return (
      referencesStatusVar && Arr.every(grep.patterns, (pat) => pat === "404")
    );
  }
  if (grep.extendedRegexp) {
    return Arr.every(grep.patterns, (pat) =>
      isExclusivelyHttp404Regex(
        pat,
        grep.ignoreCase,
        grep.lineRegexp,
        referencesStatusVar
      )
    );
  }
  return (
    referencesStatusVar &&
    Arr.every(
      grep.patterns,
      (pat) => pat === "^404$" || (grep.lineRegexp && pat === "404")
    )
  );
};

const hasStatusLikeVar = (tokens: ResponseTokens): boolean => {
  for (const v of tokens.vars) {
    const lower = Str.toLowerCase(v);
    if (Str.includes("status")(lower) || Str.includes("code")(lower)) {
      return true;
    }
  }
  return false;
};

const classify404Pipeline = (
  pipeline: ShellPipeline,
  tokens: ResponseTokens,
  allowInlineApi: boolean
): "positive" | "negative" | undefined => {
  const hasInlineApi =
    allowInlineApi &&
    Arr.some(
      pipeline.commands,
      (cmd) => !cmd.isPureAssignment && isGhApiProbe(cmd.words)
    );
  const refsResponse =
    hasInlineApi ||
    Arr.some(pipeline.commands, (cmd) =>
      commandReferencesResponse(cmd, tokens)
    );
  if (!refsResponse) return undefined;

  const statusLike = hasStatusLikeVar(tokens);

  for (const cmd of pipeline.commands) {
    if (cmd.isPureAssignment) continue;
    const grep = parseGrepCommand(cmd.words);
    if (!isGrepExclusively404(grep, statusLike)) continue;
    const inverted = pipeline.negated !== grep.invertMatch;
    return inverted ? "negative" : "positive";
  }

  if (pipeline.commands.length === 1) {
    const cmd = pipeline.commands[0];
    if (cmd.isPureAssignment) return undefined;
    const words = unwrapCommandPrefix(cmd.words);
    const head = words[0]?.value ?? "";
    let negated = pipeline.negated;

    if (head === "((" && words[2]?.value === "))") {
      const expr = Str.trim(words[1]?.value ?? "");
      for (const v of tokens.vars) {
        const varPat = `(?:\\$\\{${escapeRegex(v)}\\}|\\$${escapeRegex(v)}|${escapeRegex(v)})`;
        const eqRe = new RegExp(
          `^(?:${varPat}\\s*==\\s*404|404\\s*==\\s*${varPat})$`,
          "u"
        );
        const neRe = new RegExp(
          `^(?:${varPat}\\s*!=\\s*404|404\\s*!=\\s*${varPat})$`,
          "u"
        );
        if (eqRe.test(expr)) return negated ? "negative" : "positive";
        if (neRe.test(expr)) return negated ? "positive" : "negative";
      }
      return undefined;
    }

    if (head === "[" || head === "[[" || head === "test") {
      let inner = Arr.drop(words, 1);
      if (head === "[" && inner[inner.length - 1]?.value === "]") {
        inner = Arr.take(inner, inner.length - 1);
      } else if (head === "[[" && inner[inner.length - 1]?.value === "]]") {
        inner = Arr.take(inner, inner.length - 1);
      }
      while (inner[0]?.value === "!") {
        negated = !negated;
        inner = Arr.drop(inner, 1);
      }
      if (inner.length === 3) {
        const lhs = inner[0]?.value ?? "";
        const op = inner[1]?.value ?? "";
        const rhs = inner[2]?.value ?? "";
        const lhsRef = textReferencesResponse(lhs, tokens);
        const rhsRef = textReferencesResponse(rhs, tokens);
        if (head === "[[" && op === "=~") {
          if (
            lhsRef &&
            !rhsRef &&
            isExclusivelyHttp404Regex(rhs, false, false, statusLike)
          ) {
            return negated ? "negative" : "positive";
          }
          return undefined;
        }
        let other: string | undefined = undefined;
        if (lhsRef && !rhsRef) {
          other = rhs;
        } else if (rhsRef && !lhsRef) {
          other = lhs;
        }
        if (other === "404") {
          if (op === "=" || op === "==" || op === "-eq") {
            return negated ? "negative" : "positive";
          }
          if (op === "!=" || op === "-ne") {
            return negated ? "positive" : "negative";
          }
        }
      }
    }
  }

  return undefined;
};

const conditionGuaranteesOnNon404 = (
  condition: ReadonlyArray<ShellStatement>,
  tokens: ResponseTokens,
  allowInlineApi: boolean,
  targetPolarity: "negative" | "positive"
): boolean => {
  const pipelines: Array<ShellPipeline> = [];
  for (const st of condition) {
    if (st.kind !== "pipeline") return false;
    pipelines.push(st.pipeline);
  }
  const requiredConnector = targetPolarity === "negative" ? "||" : "&&";

  for (let i = 0; i < pipelines.length; i += 1) {
    const p = pipelines[i];
    if (p === undefined) continue;
    const pol = classify404Pipeline(p, tokens, allowInlineApi);
    if (pol !== targetPolarity) continue;
    const prevOk =
      i === 0 || pipelines[i - 1]?.connectorAfter === requiredConnector;
    if (!prevOk) continue;
    let afterOk = true;
    for (let j = i; j < pipelines.length - 1; j += 1) {
      if (pipelines[j]?.connectorAfter !== requiredConnector) {
        afterOk = false;
        break;
      }
    }
    if (afterOk) return true;
  }
  return false;
};

const statementAssignsVar = (
  stmt: ShellStatement,
  varName: string
): boolean => {
  if (stmt.kind !== "pipeline") return false;
  return Arr.some(
    stmt.pipeline.commands,
    (cmd) => cmd.isPureAssignment && cmd.assignmentTarget === varName
  );
};

const isGhReleaseMutation = (words: ReadonlyArray<ShellWord>): boolean => {
  const base = unwrapCommandPrefix(words);
  return (
    base.length >= 3 &&
    commandBaseName(base[0]?.value ?? "") === "gh" &&
    base[1]?.value === "release" &&
    (base[2]?.value === "create" ||
      base[2]?.value === "upload" ||
      base[2]?.value === "edit" ||
      base[2]?.value === "delete")
  );
};

const statementHasReleaseMutation = (stmt: ShellStatement): boolean => {
  if (stmt.kind === "pipeline") {
    return Arr.some(
      stmt.pipeline.commands,
      (cmd) =>
        (!cmd.isPureAssignment && isGhReleaseMutation(cmd.words)) ||
        Arr.some(
          cmd.subCommands,
          (sub) => !sub.isPureAssignment && isGhReleaseMutation(sub.words)
        )
    );
  }
  if (stmt.kind === "group") {
    return Arr.some(stmt.body, statementHasReleaseMutation);
  }
  return (
    Arr.some(
      stmt.branches,
      (b) =>
        Arr.some(b.condition, statementHasReleaseMutation) ||
        Arr.some(b.body, statementHasReleaseMutation)
    ) ||
    (stmt.elseBody !== undefined &&
      Arr.some(stmt.elseBody, statementHasReleaseMutation))
  );
};

const ASSIGN_BUILTINS = new Set([
  "local",
  "export",
  "readonly",
  "declare",
  "typeset",
]);

const propagateDerivedResponseVars = (
  cmd: ShellCommand,
  responseTokens: ResponseTokens
): void => {
  let words: ReadonlyArray<ShellWord> = [];
  if (cmd.isPureAssignment) {
    words = cmd.words;
  } else {
    const unwrapped = unwrapCommandPrefix(cmd.words);
    if (ASSIGN_BUILTINS.has(commandBaseName(unwrapped[0]?.value ?? ""))) {
      words = Arr.drop(unwrapped, 1);
    }
  }
  for (const w of words) {
    const m = VAR_ASSIGN_RE.exec(w.value);
    if (m !== null) {
      const target = m[1] ?? "";
      const rhs = m[2] ?? "";
      if (
        target.length > 0 &&
        (textReferencesResponse(rhs, responseTokens) ||
          Arr.some(cmd.subCommands, (sub) =>
            commandReferencesResponse(sub, responseTokens)
          ))
      ) {
        responseTokens.vars.add(target);
      }
    }
  }
};

const verifyFailureBlockHasFailClosed404 = (
  failureBlock: ReadonlyArray<ShellStatement>,
  rcVar: string
): boolean => {
  let sawApiProbe = false;
  const responseTokens: ResponseTokens = {
    vars: new Set(),
    literals: new Set(),
  };

  for (let i = 0; i < failureBlock.length; i += 1) {
    const st = failureBlock[i];
    if (st === undefined) continue;

    if (st.kind === "pipeline") {
      if (statementHasReleaseMutation(st)) return false;
      for (const cmd of st.pipeline.commands) {
        if (!cmd.isPureAssignment && isGhApiProbe(cmd.words)) {
          sawApiProbe = true;
          for (const redir of cmd.redirects) {
            if (
              (redir.operator === ">" ||
                redir.operator === ">>" ||
                redir.operator === ">|") &&
              (redir.fd === "" || redir.fd === "1")
            ) {
              recordResponseTarget(redir.target, responseTokens);
            }
          }
        }
        for (const sub of cmd.subCommands) {
          if (!sub.isPureAssignment && isGhApiProbe(sub.words)) {
            sawApiProbe = true;
            if (sub.assignmentTarget !== undefined) {
              responseTokens.vars.add(sub.assignmentTarget);
            }
            if (cmd.assignmentTarget !== undefined) {
              responseTokens.vars.add(cmd.assignmentTarget);
            }
          }
        }
        if (sawApiProbe) {
          propagateDerivedResponseVars(cmd, responseTokens);
        }
      }

      if (
        st.pipeline.connectorAfter === "||" &&
        classify404Pipeline(st.pipeline, responseTokens, true) === "positive"
      ) {
        const nextStmt = failureBlock[i + 1];
        if (
          nextStmt !== undefined &&
          statementTerminates(nextStmt, true, rcVar)
        ) {
          return true;
        }
      }
      continue;
    }

    if (st.kind === "if") {
      const firstBranch = st.branches[0];
      if (firstBranch !== undefined) {
        if (
          !Arr.some(firstBranch.condition, statementHasReleaseMutation) &&
          conditionGuaranteesOnNon404(
            firstBranch.condition,
            responseTokens,
            true,
            "negative"
          ) &&
          blockTerminates(firstBranch.body, true, rcVar)
        ) {
          return true;
        }
        if (
          st.branches.length === 1 &&
          st.elseBody !== undefined &&
          !Arr.some(firstBranch.condition, statementHasReleaseMutation) &&
          conditionGuaranteesOnNon404(
            firstBranch.condition,
            responseTokens,
            true,
            "positive"
          ) &&
          blockTerminates(st.elseBody, true, rcVar)
        ) {
          return true;
        }
      }
    }

    if (statementHasReleaseMutation(st)) return false;
  }

  return false;
};

const hasStructuralFailClosed404 = (
  stmts: ReadonlyArray<ShellStatement>,
  stmtIdx: number,
  rcVar: string
): boolean => {
  if (stmtIdx < 0) return false;
  const afterCapture = Arr.drop(stmts, stmtIdx + 2);

  for (let k = 0; k < afterCapture.length; k += 1) {
    const st = afterCapture[k];
    if (st === undefined) continue;

    if (st.kind === "if") {
      const firstBranch = st.branches[0];
      if (firstBranch !== undefined) {
        const kind = classifyRcCheck(firstBranch.condition, rcVar);
        if (kind === "ne-zero") {
          if (verifyFailureBlockHasFailClosed404(firstBranch.body, rcVar)) {
            return true;
          }
        } else if (kind === "eq-zero") {
          if (st.branches.length === 1 && st.elseBody !== undefined) {
            if (verifyFailureBlockHasFailClosed404(st.elseBody, rcVar)) {
              return true;
            }
          } else if (
            st.branches.length === 1 &&
            st.elseBody === undefined &&
            blockTerminates(firstBranch.body, false, rcVar)
          ) {
            if (
              verifyFailureBlockHasFailClosed404(
                Arr.drop(afterCapture, k + 1),
                rcVar
              )
            ) {
              return true;
            }
          }
        }
      }
    } else if (
      st.kind === "pipeline" &&
      st.pipeline.connectorAfter === "&&" &&
      classifyRcCheck([st], rcVar) === "eq-zero"
    ) {
      const nextSt = afterCapture[k + 1];
      if (nextSt !== undefined && statementTerminates(nextSt, false, rcVar)) {
        if (
          verifyFailureBlockHasFailClosed404(
            Arr.drop(afterCapture, k + 2),
            rcVar
          )
        ) {
          return true;
        }
      }
    }

    if (statementHasReleaseMutation(st) || statementAssignsVar(st, rcVar)) {
      return false;
    }
  }

  return false;
};

const auditSingleGhReleaseView = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cmd: ShellCommand;
  readonly stmts: ReadonlyArray<ShellStatement>;
  readonly stmtIdx: number;
}): ReadonlyArray<HygieneFinding> => {
  const { cmd } = input;

  if (cmd.inConditional || cmd.negated) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view inside conditional/negation (must capture exit code and verify HTTP 404 before treating release as missing)`,
      },
    ];
  }

  if (cmd.insideSubstitution) {
    if (!cmd.outerIsPureAssignment) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view inside non-assignment command substitution suppresses exit status`,
        },
      ];
    }
    if (!cmd.isFinalInSubstitution) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view inside multi-command substitution suppresses exit status`,
        },
      ];
    }
  }

  if (cmd.inPipeline && !cmd.isLastInPipeline && !cmd.pipefail) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open piped gh release view without set -o pipefail suppresses exit status`,
      },
    ];
  }

  if (cmd.insideSubstitution) {
    if (cmd.pipelineConnectorAfter === "||" || cmd.connectorAfter === "||") {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback inside command substitution`,
        },
      ];
    }
    if (cmd.pipelineConnectorAfter === "&&" || cmd.connectorAfter === "&&") {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view chained with && inside command substitution`,
        },
      ];
    }
  }

  const effectiveConnector = cmd.insideSubstitution
    ? cmd.outerConnectorAfter
    : cmd.pipelineConnectorAfter;
  const effectiveNextWords = cmd.insideSubstitution
    ? cmd.outerNextWords
    : cmd.pipelineNextWords;

  if (effectiveConnector === "||") {
    const captureRaw =
      effectiveNextWords.length === 1 ? effectiveNextWords[0] : undefined;
    const captureMatch =
      captureRaw !== undefined ? RC_CAPTURE_RE.exec(captureRaw) : null;
    if (captureMatch === null) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback (must capture exit code into a variable and verify HTTP 404)`,
        },
      ];
    }
    const rcVar = captureMatch[1] ?? "";
    if (!hasStructuralFailClosed404(input.stmts, input.stmtIdx, rcVar)) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `gh release view captures ${rcVar} without a fail-closed HTTP 404 check (verify HTTP 404 via gh api -i and exit non-zero otherwise)`,
        },
      ];
    }
    return [];
  }

  if (effectiveConnector === "&&") {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view chained with && (suppresses set -e; capture exit code and verify HTTP 404)`,
      },
    ];
  }

  if (!cmd.errexit) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `bare gh release view with errexit disabled (set +e) fails open`,
      },
    ];
  }

  return [];
};

const auditGhReleaseView = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly statements: ReadonlyArray<ShellStatement>;
  readonly commands: ReadonlyArray<ShellCommand>;
}): ReadonlyArray<HygieneFinding> => {
  const findings: Array<HygieneFinding> = [];
  const audited = new Set<ShellCommand>();

  const walk = (stmts: ReadonlyArray<ShellStatement>): void => {
    for (let idx = 0; idx < stmts.length; idx += 1) {
      const st = stmts[idx];
      if (st === undefined) continue;
      if (st.kind === "if") {
        for (const branch of st.branches) {
          walk(branch.condition);
          walk(branch.body);
        }
        if (st.elseBody !== undefined) walk(st.elseBody);
        continue;
      }
      if (st.kind === "group") {
        walk(st.body);
        continue;
      }
      for (const cmd of st.pipeline.commands) {
        if (!cmd.isPureAssignment && isGhReleaseView(cmd.words)) {
          audited.add(cmd);
          for (const f of auditSingleGhReleaseView({
            file: input.file,
            job: input.job,
            step: input.step,
            cmd,
            stmts,
            stmtIdx: idx,
          })) {
            findings.push(f);
          }
        }
        for (const sub of cmd.subCommands) {
          if (!sub.isPureAssignment && isGhReleaseView(sub.words)) {
            audited.add(sub);
            for (const f of auditSingleGhReleaseView({
              file: input.file,
              job: input.job,
              step: input.step,
              cmd: sub,
              stmts,
              stmtIdx: idx,
            })) {
              findings.push(f);
            }
          }
        }
      }
    }
  };

  walk(input.statements);

  for (const cmd of input.commands) {
    if (
      audited.has(cmd) ||
      cmd.isPureAssignment ||
      !isGhReleaseView(cmd.words)
    ) {
      continue;
    }
    for (const f of auditSingleGhReleaseView({
      file: input.file,
      job: input.job,
      step: input.step,
      cmd,
      stmts: [],
      stmtIdx: -1,
    })) {
      findings.push(f);
    }
  }

  return findings;
};

const deduplicateFindings = (
  findings: ReadonlyArray<HygieneFinding>
): ReadonlyArray<HygieneFinding> => {
  const seen = new Set<string>();
  const out: Array<HygieneFinding> = [];
  for (const f of findings) {
    const key = `${f.file}|${f.rule}|${f.job ?? ""}|${f.step ?? ""}|${String(f.line ?? "")}|${f.message}`;
    if (!seen.has(key)) {
      seen.add(key);
      out.push(f);
    }
  }
  return out;
};

const auditScript = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly script: string;
  readonly macosCapable: boolean;
  readonly startLine?: number;
}): ReadonlyArray<HygieneFinding> => {
  const parsed = parseShellScript({
    script: input.script,
    startLine: input.startLine ?? 1,
  });
  const nonAssign = Arr.filter(parsed.commands, (cmd) => !cmd.isPureAssignment);
  const directFindings: ReadonlyArray<HygieneFinding> = [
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
      statements: parsed.statements,
      commands: parsed.commands,
    }),
  ];

  const heredocFindings = Arr.flatMap(parsed.executableHeredocs, (hd) =>
    auditScript({
      file: input.file,
      job: input.job,
      step: input.step,
      script: hd.script,
      macosCapable: input.macosCapable,
      startLine: hd.startLine,
    })
  );

  return deduplicateFindings([...directFindings, ...heredocFindings]);
};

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
        const match = MATRIX_EXPR_RE.exec(runsOn);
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
    for (const label of collectMatrixStrings(matrix)) {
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

      const macosCapable = isMacosCapable(rawJob);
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
