import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { auditCommonOps, type HygieneFinding } from "./audit-common.ts";
import type { ShellCommand, ShellStatement, ShellWord } from "./shell.ts";

export interface ParsedGrep {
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
  const unwrapped = auditCommonOps.unwrapCommandPrefix(words);
  const name = auditCommonOps.commandBaseName(unwrapped[0]?.value ?? "");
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
      } else if (auditCommonOps.GREP_OPTS_WITH_ARG.has(w)) {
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
        } else if (auditCommonOps.GREP_SHORT_ARG_CHARS.has(flag)) {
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
      const escaped = auditCommonOps.hasGnuEscape(pattern);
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
  const words = auditCommonOps.unwrapCommandPrefix(input.cmd.words);
  const name = auditCommonOps.commandBaseName(words[0]?.value ?? "");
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
    if (auditCommonOps.hasGlobPattern(word)) {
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
  const base = auditCommonOps.unwrapCommandPrefix(words);
  return (
    base.length >= 3 &&
    auditCommonOps.commandBaseName(base[0]?.value ?? "") === "gh" &&
    base[1]?.value === "release" &&
    base[2]?.value === "view"
  );
};

const isGhApiProbe = (words: ReadonlyArray<ShellWord>): boolean => {
  const base = auditCommonOps.unwrapCommandPrefix(words);
  if (base.length < 2) return false;
  if (auditCommonOps.commandBaseName(base[0]?.value ?? "") !== "gh")
    return false;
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
  const base = auditCommonOps.unwrapCommandPrefix(cmd.words);
  const head = base[0]?.value ?? "";
  if (head !== "exit" && head !== "return") return false;
  const arg = base[1]?.value ?? "";
  if (auditCommonOps.POS_INT_RE.test(arg)) return true;
  if (isVarRefTo(arg, rcVar)) return true;
  return false;
};

const isAnyExitCommand = (cmd: ShellCommand): boolean => {
  if (cmd.isPureAssignment) return false;
  const base = auditCommonOps.unwrapCommandPrefix(cmd.words);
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
  const words = auditCommonOps.unwrapCommandPrefix(cmd.words);
  const head = words[0]?.value ?? "";
  let negated = only.pipeline.negated;

  if (head === "((" && words[2]?.value === "))") {
    const expr = Str.trim(words[1]?.value ?? "");
    const varPat = `(?:\\$\\{${auditCommonOps.escapeRegex(rcVar)}\\}|\\$${auditCommonOps.escapeRegex(rcVar)}|${auditCommonOps.escapeRegex(rcVar)})`;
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

export interface ResponseTokens {
  readonly vars: Set<string>;
  readonly literals: Set<string>;
}

const recordResponseTarget = (target: string, tokens: ResponseTokens): void => {
  const trimmed = Str.trim(target);
  if (trimmed.length === 0 || trimmed === "/dev/null") return;
  const match = auditCommonOps.SIMPLE_VAR_REF_RE.exec(trimmed);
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
      `\\$(?:${auditCommonOps.escapeRegex(v)}\\b|\\{${auditCommonOps.escapeRegex(v)}(?:\\}|[:#%/-]))`,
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

export const auditCommandOps = {
  auditGrepCommand,
  auditSha256sumCommand,
  blockTerminates,
  classifyRcCheck,
  commandReferencesResponse,
  isGhApiProbe,
  isGhReleaseView,
  parseGrepCommand,
  recordResponseTarget,
  statementTerminates,
  textReferencesResponse,
};
