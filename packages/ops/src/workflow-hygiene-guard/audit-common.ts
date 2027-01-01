import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import type { ShellWord } from "./shell.ts";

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

export type JsonRecord = Readonly<Record<string, S.Json>>;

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

export const auditCommonOps = {
  GREP_OPTS_WITH_ARG,
  GREP_SHORT_ARG_CHARS,
  MATRIX_EXPR_RE,
  POS_INT_RE,
  RC_CAPTURE_RE,
  SIMPLE_VAR_REF_RE,
  VAR_ASSIGN_RE,
  collectMatrixStrings,
  commandBaseName,
  escapeRegex,
  hasGlobPattern,
  hasGnuEscape,
  hasKey,
  isMacosCapable,
  isRecord,
  isRetiredMacosLabel,
  unwrapCommandPrefix,
};
