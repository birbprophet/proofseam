import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

export interface ShellWord {
  readonly raw: string;
  readonly value: string;
  readonly hasUnquotedGlob: boolean;
  readonly hadQuotes: boolean;
}

export interface ShellRedirect {
  readonly operator: string;
  readonly target: string;
  readonly fd: string;
}

export interface ShellCommand {
  readonly line: number;
  readonly endLine: number;
  readonly words: ReadonlyArray<ShellWord>;
  readonly redirects: ReadonlyArray<ShellRedirect>;
  readonly connectorAfter: string;
  readonly pipelineConnectorAfter: string;
  readonly pipelineNextWords: ReadonlyArray<string>;
  readonly inPipeline: boolean;
  readonly isLastInPipeline: boolean;
  readonly outerConnectorAfter: string;
  readonly outerNextWords: ReadonlyArray<string>;
  readonly outerIsPureAssignment: boolean;
  readonly isFinalInSubstitution: boolean;
  readonly inConditional: boolean;
  readonly negated: boolean;
  readonly errexit: boolean;
  readonly pipefail: boolean;
  readonly insideSubstitution: boolean;
  readonly assignmentTarget: string | undefined;
  readonly isPureAssignment: boolean;
  readonly subCommands: ReadonlyArray<ShellCommand>;
}

export interface ShellPipeline {
  readonly line: number;
  readonly endLine: number;
  readonly commands: ReadonlyArray<ShellCommand>;
  readonly negated: boolean;
  readonly connectorAfter: string;
  readonly inConditional: boolean;
}

export type ShellStatement =
  | {
      readonly kind: "pipeline";
      readonly pipeline: ShellPipeline;
    }
  | {
      readonly kind: "if";
      readonly startLine: number;
      readonly branches: ReadonlyArray<{
        readonly condition: ReadonlyArray<ShellStatement>;
        readonly body: ReadonlyArray<ShellStatement>;
      }>;
      readonly elseBody: ReadonlyArray<ShellStatement> | undefined;
      readonly connectorAfter: string;
    }
  | {
      readonly kind: "group";
      readonly startLine: number;
      readonly body: ReadonlyArray<ShellStatement>;
      readonly connectorAfter: string;
    };

export interface ExecutableHeredoc {
  readonly startLine: number;
  readonly script: string;
}

export interface ParsedShellScript {
  readonly commands: ReadonlyArray<ShellCommand>;
  readonly statements: ReadonlyArray<ShellStatement>;
  readonly executableHeredocs: ReadonlyArray<ExecutableHeredoc>;
}

export interface RawLine {
  readonly line: number;
  readonly endLine: number;
  readonly text: string;
}

export interface ExtractedHeredoc {
  readonly headerLine: number;
  readonly delimiter: string;
  readonly stripTabs: boolean;
  readonly quoted: boolean;
  readonly startLine: number;
  readonly bodyLines: ReadonlyArray<RawLine>;
}

export interface RawSubstitution {
  readonly text: string;
  readonly line: number;
  readonly assignmentTarget: string | undefined;
}

export interface Segment {
  readonly line: number;
  readonly endLine: number;
  readonly words: ReadonlyArray<ShellWord>;
  readonly redirects: ReadonlyArray<ShellRedirect>;
  readonly connectorAfter: string;
  readonly substitutions: ReadonlyArray<RawSubstitution>;
}

export interface ShellOptions {
  readonly errexit: boolean;
  readonly pipefail: boolean;
}

export type FlowToken =
  | {
      readonly kind: "keyword";
      readonly word: string;
      readonly line: number;
      readonly connectorAfter: string;
    }
  | {
      readonly kind: "segment";
      readonly segment: Segment;
      readonly negated: boolean;
      readonly inConditional: boolean;
    };

export type PipelineToken =
  | {
      readonly kind: "keyword";
      readonly word: string;
      readonly line: number;
      readonly connectorAfter: string;
    }
  | {
      readonly kind: "pipeline";
      readonly pipeline: ShellPipeline;
    };

const SHELL_INTERPRETERS = new Set(["sh", "bash", "dash", "zsh", "ksh", "ash"]);
const SHELL_SHEBANG_RE =
  /^#!\s*(?:\/\S*\/)?(?:env(?:\s+-\S+)*\s+)?(?:ba|da|z|k|a)?sh(?:\s|$)/u;
const NON_EXEC_REDIRECT_TARGETS = new Set([
  "/dev/null",
  "$GITHUB_STEP_SUMMARY",
  "$GITHUB_OUTPUT",
  "$GITHUB_ENV",
  "$GITHUB_PATH",
]);

const isBlankChar = (ch: string): boolean => ch === " " || ch === "\t";

const isIdentStart = (ch: string): boolean =>
  (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_";

const isIdentChar = (ch: string): boolean =>
  isIdentStart(ch) || (ch >= "0" && ch <= "9");

const isVarAssign = (raw: string): string | undefined => {
  const eq = Option.getOrElse(Str.indexOf("=")(raw), () => -1);
  if (eq <= 0) return undefined;
  const name = Str.slice(0, eq)(raw);
  if (name.length === 0 || !isIdentStart(name[0] ?? "")) return undefined;
  for (let i = 1; i < name.length; i += 1) {
    if (!isIdentChar(name[i] ?? "")) return undefined;
  }
  return name;
};

const baseNameOf = (word: string): string => {
  const parts = Str.split("/")(word);
  return parts[parts.length - 1] ?? word;
};

const unwrapWords = (
  words: ReadonlyArray<ShellWord>
): ReadonlyArray<ShellWord> => {
  let idx = 0;
  while (idx < words.length) {
    const base = baseNameOf(words[idx]?.value ?? "");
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

const normalizeTargetPath = (target: string): string => {
  const trimmed = Str.trim(target);
  const canonicalVars = Str.replace(
    /\$\{([A-Za-z_][A-Za-z0-9_]*)\}/gu,
    "$$$1"
  )(trimmed);
  return Str.startsWith("./")(canonicalVars)
    ? Str.slice(2)(canonicalVars)
    : canonicalVars;
};

export const shellLexUtils = {
  SHELL_INTERPRETERS,
  SHELL_SHEBANG_RE,
  NON_EXEC_REDIRECT_TARGETS,
  isBlankChar,
  isVarAssign,
  baseNameOf,
  unwrapWords,
  normalizeTargetPath,
};
