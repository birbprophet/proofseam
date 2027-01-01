import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { shellScanOps } from "./shell-scan.ts";
import {
  type ExtractedHeredoc,
  type RawLine,
  type ShellCommand,
  shellLexUtils,
  type ShellPipeline,
} from "./shell-types.ts";

const findHeredocMarkers = (
  line: string,
  headerLine: number
): ReadonlyArray<{
  readonly headerLine: number;
  readonly delimiter: string;
  readonly stripTabs: boolean;
  readonly quoted: boolean;
}> => {
  const markers: Array<{
    readonly headerLine: number;
    readonly delimiter: string;
    readonly stripTabs: boolean;
    readonly quoted: boolean;
  }> = [];
  let i = 0;
  let inSingle = false;
  let inDouble = false;

  while (i < line.length) {
    const ch = line[i] ?? "";
    if (inSingle) {
      if (ch === "'") inSingle = false;
      i += 1;
      continue;
    }
    if (inDouble) {
      if (ch === "\\") {
        i += 2;
        continue;
      }
      if (ch === '"') inDouble = false;
      i += 1;
      continue;
    }
    if (ch === "#") {
      if (
        i === 0 ||
        shellLexUtils.isBlankChar(line[i - 1] ?? "") ||
        line[i - 1] === ";"
      ) {
        break;
      }
      i += 1;
      continue;
    }
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "'") {
      inSingle = true;
      i += 1;
      continue;
    }
    if (ch === '"') {
      inDouble = true;
      i += 1;
      continue;
    }
    if (ch === "<" && line[i + 1] === "<") {
      if (line[i + 2] === "<") {
        i += 3;
        continue;
      }
      i += 2;
      let stripTabs = false;
      if (line[i] === "-") {
        stripTabs = true;
        i += 1;
      }
      while (i < line.length && shellLexUtils.isBlankChar(line[i] ?? ""))
        i += 1;
      let delim = "";
      let quoted = false;
      while (i < line.length) {
        const dch = line[i] ?? "";
        if (dch === "'" || dch === '"') {
          quoted = true;
          const quote = dch;
          i += 1;
          while (i < line.length && line[i] !== quote) {
            delim += line[i] ?? "";
            i += 1;
          }
          if (i < line.length) i += 1;
        } else if (dch === "\\") {
          quoted = true;
          i += 1;
          if (i < line.length) {
            delim += line[i] ?? "";
            i += 1;
          }
        } else if (
          shellLexUtils.isBlankChar(dch) ||
          dch === ";" ||
          dch === "&" ||
          dch === "|" ||
          dch === ")" ||
          dch === ">" ||
          dch === "<"
        ) {
          break;
        } else {
          delim += dch;
          i += 1;
        }
      }
      if (delim.length > 0) {
        markers.push({ headerLine, delimiter: delim, stripTabs, quoted });
      }
      continue;
    }
    i += 1;
  }

  return markers;
};

const extractHeredocs = (
  script: string,
  startLine: number
): {
  readonly outerLines: ReadonlyArray<RawLine>;
  readonly heredocs: ReadonlyArray<ExtractedHeredoc>;
} => {
  const rawLines = Str.split("\n")(Str.replace(/\r\n/g, "\n")(script));
  const outerLines: Array<RawLine> = [];
  const heredocs: Array<ExtractedHeredoc> = [];
  const pending: Array<{
    readonly headerLine: number;
    readonly delimiter: string;
    readonly stripTabs: boolean;
    readonly quoted: boolean;
    startLine: number;
    readonly bodyLines: Array<RawLine>;
  }> = [];
  let lineIdx = 0;

  while (lineIdx < rawLines.length) {
    const text = rawLines[lineIdx] ?? "";
    const lineNo = startLine + lineIdx;
    lineIdx += 1;

    if (pending.length > 0) {
      const current = pending[0];
      if (current !== undefined) {
        const stripped = current.stripTabs
          ? Str.replace(/^\t+/u, "")(text)
          : text;
        if (stripped === current.delimiter) {
          heredocs.push({
            headerLine: current.headerLine,
            delimiter: current.delimiter,
            stripTabs: current.stripTabs,
            quoted: current.quoted,
            startLine: current.startLine,
            bodyLines: current.bodyLines,
          });
          pending.shift();
        } else {
          if (current.bodyLines.length === 0) {
            current.startLine = lineNo;
          }
          current.bodyLines.push({
            line: lineNo,
            endLine: lineNo,
            text: stripped,
          });
        }
      }
      outerLines.push({ line: lineNo, endLine: lineNo, text: "" });
      continue;
    }

    const found = findHeredocMarkers(text, lineNo);
    for (const marker of found) {
      pending.push({
        ...marker,
        startLine: lineNo + 1,
        bodyLines: [],
      });
    }
    outerLines.push({ line: lineNo, endLine: lineNo, text });
  }

  for (const unclosed of pending) {
    if (unclosed.bodyLines.length > 0) {
      heredocs.push({
        headerLine: unclosed.headerLine,
        delimiter: unclosed.delimiter,
        stripTabs: unclosed.stripTabs,
        quoted: unclosed.quoted,
        startLine: unclosed.startLine,
        bodyLines: unclosed.bodyLines,
      });
    }
  }

  return { outerLines, heredocs };
};

const hasTrailingUnescapedBackslash = (text: string): boolean => {
  let count = 0;
  for (let i = text.length - 1; i >= 0 && text[i] === "\\"; i -= 1) {
    count += 1;
  }
  return count % 2 === 1;
};

const joinContinuations = (
  lines: ReadonlyArray<RawLine>
): ReadonlyArray<RawLine> => {
  const out: Array<RawLine> = [];
  let i = 0;

  while (i < lines.length) {
    const first = lines[i];
    if (first === undefined) break;
    let combined = first.text;
    const startLine = first.line;
    let endLine = first.endLine;
    i += 1;

    while (i < lines.length && hasTrailingUnescapedBackslash(combined)) {
      const next = lines[i];
      if (next === undefined) break;
      combined = Str.slice(0, combined.length - 1)(combined) + next.text;
      endLine = next.endLine;
      i += 1;
    }

    out.push({ line: startLine, endLine, text: combined });
  }

  return out;
};

const scanUnquotedHeredocSubstitutions = (
  bodyLines: ReadonlyArray<RawLine>
): ReadonlyArray<{ readonly text: string; readonly line: number }> => {
  if (bodyLines.length === 0) return [];
  const startLine = bodyLines[0]?.line ?? 1;
  const body = Arr.join(
    Arr.map(bodyLines, (ln) => ln.text),
    "\n"
  );
  const subs: Array<{ readonly text: string; readonly line: number }> = [];
  let i = 0;
  let curLine = startLine;

  while (i < body.length) {
    const ch = body[i] ?? "";
    if (ch === "\n") {
      curLine += 1;
      i += 1;
      continue;
    }
    if (ch === "\\") {
      const next = body[i + 1] ?? "";
      if (next === "$" || next === "`" || next === "\\") {
        i += 2;
        continue;
      }
      if (next === "\n") {
        curLine += 1;
        i += 2;
        continue;
      }
      i += 1;
      continue;
    }
    if (ch === "$" && body[i + 1] === "(") {
      if (body[i + 2] === "(") {
        i += 2;
        continue;
      }
      const scanned = shellScanOps.scanSubstitution(body, i + 2);
      subs.push({ text: scanned.content, line: curLine });
      for (let k = i; k < scanned.endIdx; k += 1) {
        if (body[k] === "\n") curLine += 1;
      }
      i = scanned.endIdx;
      continue;
    }
    if (ch === "`") {
      const scanned = shellScanOps.scanBacktick(body, i + 1);
      subs.push({ text: scanned.content, line: curLine });
      for (let k = i; k < scanned.endIdx; k += 1) {
        if (body[k] === "\n") curLine += 1;
      }
      i = scanned.endIdx;
      continue;
    }
    i += 1;
  }

  return subs;
};

const collectWrittenTargetsFromPipeline = (
  pipeline: ShellPipeline
): ReadonlyArray<string> => {
  const targets: Array<string> = [];
  for (const cmd of pipeline.commands) {
    for (const redir of cmd.redirects) {
      if (
        (redir.operator === ">" ||
          redir.operator === ">>" ||
          redir.operator === ">|") &&
        redir.fd !== "2"
      ) {
        const norm = shellLexUtils.normalizeTargetPath(redir.target);
        if (
          norm.length > 0 &&
          !shellLexUtils.NON_EXEC_REDIRECT_TARGETS.has(norm)
        ) {
          targets.push(norm);
        }
      }
    }
    const baseWords = shellLexUtils.unwrapWords(cmd.words);
    if (shellLexUtils.baseNameOf(baseWords[0]?.value ?? "") === "tee") {
      let afterDash = false;
      for (let i = 1; i < baseWords.length; i += 1) {
        const w = baseWords[i]?.value ?? "";
        if (!afterDash && w === "--") {
          afterDash = true;
          continue;
        }
        if (!afterDash && Str.startsWith("-")(w)) continue;
        if (w === "-") continue;
        const norm = shellLexUtils.normalizeTargetPath(w);
        if (
          norm.length > 0 &&
          !shellLexUtils.NON_EXEC_REDIRECT_TARGETS.has(norm)
        ) {
          targets.push(norm);
        }
      }
    }
  }
  return targets;
};

const pipelineFeedsShellInterpreter = (pipeline: ShellPipeline): boolean =>
  Arr.some(pipeline.commands, (cmd) => {
    if (cmd.isPureAssignment) return false;
    const baseWords = shellLexUtils.unwrapWords(cmd.words);
    return shellLexUtils.SHELL_INTERPRETERS.has(
      shellLexUtils.baseNameOf(baseWords[0]?.value ?? "")
    );
  });

const commandExecutesAnyTarget = (
  cmd: ShellCommand,
  targets: ReadonlySet<string>
): boolean => {
  if (cmd.isPureAssignment || targets.size === 0) return false;
  const baseWords = shellLexUtils.unwrapWords(cmd.words);
  const first = baseWords[0]?.value ?? "";
  if (targets.has(shellLexUtils.normalizeTargetPath(first))) return true;
  const base = shellLexUtils.baseNameOf(first);
  if (
    shellLexUtils.SHELL_INTERPRETERS.has(base) ||
    base === "source" ||
    base === "."
  ) {
    for (let i = 1; i < baseWords.length; i += 1) {
      const arg = baseWords[i]?.value ?? "";
      if (arg === "-c") break;
      if (arg === "-o" || arg === "+o") {
        i += 1;
        continue;
      }
      if (Str.startsWith("-")(arg) || Str.startsWith("+")(arg)) continue;
      if (targets.has(shellLexUtils.normalizeTargetPath(arg))) return true;
    }
  }
  return false;
};

const hasShellShebang = (bodyLines: ReadonlyArray<RawLine>): boolean => {
  const first = bodyLines[0]?.text ?? "";
  return shellLexUtils.SHELL_SHEBANG_RE.test(Str.trimStart(first));
};

export const shellHeredocOps = {
  extractHeredocs,
  joinContinuations,
  scanUnquotedHeredocSubstitutions,
  collectWrittenTargetsFromPipeline,
  pipelineFeedsShellInterpreter,
  commandExecutesAnyTarget,
  hasShellShebang,
};
