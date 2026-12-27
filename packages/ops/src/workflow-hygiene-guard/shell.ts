import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Str from "effect/String";

export interface ShellWord {
  readonly raw: string;
  readonly value: string;
  readonly hasUnquotedGlob: boolean;
  readonly hadQuotes: boolean;
}

interface ShellRedirect {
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

interface ExecutableHeredoc {
  readonly startLine: number;
  readonly script: string;
}

export interface ParsedShellScript {
  readonly commands: ReadonlyArray<ShellCommand>;
  readonly statements: ReadonlyArray<ShellStatement>;
  readonly executableHeredocs: ReadonlyArray<ExecutableHeredoc>;
}

interface RawLine {
  readonly line: number;
  readonly endLine: number;
  readonly text: string;
}

interface ExtractedHeredoc {
  readonly headerLine: number;
  readonly delimiter: string;
  readonly stripTabs: boolean;
  readonly quoted: boolean;
  readonly startLine: number;
  readonly bodyLines: ReadonlyArray<RawLine>;
}

interface RawSubstitution {
  readonly text: string;
  readonly line: number;
  readonly assignmentTarget: string | undefined;
}

interface Segment {
  readonly line: number;
  readonly endLine: number;
  readonly words: ReadonlyArray<ShellWord>;
  readonly redirects: ReadonlyArray<ShellRedirect>;
  readonly connectorAfter: string;
  readonly substitutions: ReadonlyArray<RawSubstitution>;
}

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
      if (i === 0 || isBlankChar(line[i - 1] ?? "") || line[i - 1] === ";") {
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
      while (i < line.length && isBlankChar(line[i] ?? "")) i += 1;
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
          isBlankChar(dch) ||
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

const isGlobChar = (ch: string): boolean =>
  ch === "*" || ch === "?" || ch === "[";

const scanSubstitution = (
  text: string,
  startIdx: number
): { readonly content: string; readonly endIdx: number } => {
  let i = startIdx;
  let depth = 1;
  let inSingle = false;
  let inDouble = false;

  while (i < text.length && depth > 0) {
    const ch = text[i] ?? "";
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
      if (ch === '"') {
        inDouble = false;
        i += 1;
        continue;
      }
      if (ch === "$" && text[i + 1] === "(") {
        depth += 1;
        i += 2;
        continue;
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
    if (ch === "$" && text[i + 1] === "(") {
      depth += 1;
      i += 2;
      continue;
    }
    if (ch === "(") {
      depth += 1;
      i += 1;
      continue;
    }
    if (ch === ")") {
      depth -= 1;
      if (depth === 0) {
        return {
          content: Str.slice(startIdx, i)(text),
          endIdx: i + 1,
        };
      }
      i += 1;
      continue;
    }
    i += 1;
  }

  return {
    content: Str.slice(startIdx)(text),
    endIdx: text.length,
  };
};

const scanBacktick = (
  text: string,
  startIdx: number
): { readonly content: string; readonly endIdx: number } => {
  let i = startIdx;
  let content = "";

  while (i < text.length) {
    const ch = text[i] ?? "";
    if (ch === "\\") {
      const next = text[i + 1] ?? "";
      if (next === "`" || next === "\\" || next === "$") {
        content += next;
        i += 2;
        continue;
      }
      content += ch;
      i += 1;
      continue;
    }
    if (ch === "`") {
      return { content, endIdx: i + 1 };
    }
    content += ch;
    i += 1;
  }

  return { content, endIdx: text.length };
};

const scanParamExpansion = (
  text: string,
  startIdx: number,
  lineNo: number,
  assignmentTarget: string | undefined,
  subs: Array<RawSubstitution>
): { readonly raw: string; readonly endIdx: number } => {
  if (text[startIdx + 2] === "{") {
    let i = startIdx + 3;
    let inSingle = false;
    while (i < text.length) {
      const ch = text[i] ?? "";
      if (inSingle) {
        if (ch === "'") inSingle = false;
        i += 1;
        continue;
      }
      if (ch === "'") {
        inSingle = true;
        i += 1;
        continue;
      }
      if (ch === "}" && text[i + 1] === "}") {
        return {
          raw: Str.slice(startIdx, i + 2)(text),
          endIdx: i + 2,
        };
      }
      i += 1;
    }
    return {
      raw: Str.slice(startIdx)(text),
      endIdx: text.length,
    };
  }

  let i = startIdx + 2;
  let depth = 1;
  let inSingle = false;
  let inDouble = false;

  while (i < text.length && depth > 0) {
    const ch = text[i] ?? "";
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
      if (ch === '"') {
        inDouble = false;
        i += 1;
        continue;
      }
      if (ch === "$" && text[i + 1] === "(" && text[i + 2] !== "(") {
        const scanned = scanSubstitution(text, i + 2);
        subs.push({ text: scanned.content, line: lineNo, assignmentTarget });
        i = scanned.endIdx;
        continue;
      }
      if (ch === "`") {
        const scanned = scanBacktick(text, i + 1);
        subs.push({ text: scanned.content, line: lineNo, assignmentTarget });
        i = scanned.endIdx;
        continue;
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
    if (ch === "$" && text[i + 1] === "{") {
      depth += 1;
      i += 2;
      continue;
    }
    if (ch === "$" && text[i + 1] === "(" && text[i + 2] !== "(") {
      const scanned = scanSubstitution(text, i + 2);
      subs.push({ text: scanned.content, line: lineNo, assignmentTarget });
      i = scanned.endIdx;
      continue;
    }
    if (ch === "`") {
      const scanned = scanBacktick(text, i + 1);
      subs.push({ text: scanned.content, line: lineNo, assignmentTarget });
      i = scanned.endIdx;
      continue;
    }
    if (ch === "}") {
      depth -= 1;
      if (depth === 0) {
        return {
          raw: Str.slice(startIdx, i + 1)(text),
          endIdx: i + 1,
        };
      }
      i += 1;
      continue;
    }
    i += 1;
  }

  return {
    raw: Str.slice(startIdx)(text),
    endIdx: text.length,
  };
};

const scanArithmetic = (
  text: string,
  startIdx: number
): { readonly expr: string; readonly endIdx: number } => {
  let i = startIdx + 2;
  let parenDepth = 0;
  let inSingle = false;
  let inDouble = false;

  while (i < text.length) {
    const ch = text[i] ?? "";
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
    if (ch === "(") {
      parenDepth += 1;
      i += 1;
      continue;
    }
    if (ch === ")") {
      if (parenDepth === 0 && text[i + 1] === ")") {
        return {
          expr: Str.trim(Str.slice(startIdx + 2, i)(text)),
          endIdx: i + 2,
        };
      }
      if (parenDepth > 0) parenDepth -= 1;
      i += 1;
      continue;
    }
    i += 1;
  }

  return {
    expr: Str.trim(Str.slice(startIdx + 2)(text)),
    endIdx: text.length,
  };
};

const isRedirectionOp = (ch: string): boolean => ch === ">" || ch === "<";

const isNumericFdPrefix = (raw: string): boolean => {
  if (raw.length === 0) return false;
  for (let i = 0; i < raw.length; i += 1) {
    const ch = raw[i] ?? "";
    if (ch < "0" || ch > "9") return false;
  }
  return true;
};

const parseRedirection = (
  text: string,
  startIdx: number,
  fd: string,
  lineNo: number,
  subs: Array<RawSubstitution>
): { readonly redirect: ShellRedirect; readonly endIdx: number } => {
  let i = startIdx;
  let operator = "";
  if (text[i] === "&" && text[i + 1] === ">") {
    operator = "&>";
    i += 2;
    if (text[i] === ">") {
      operator += ">";
      i += 1;
    }
  } else {
    while (i < text.length && isRedirectionOp(text[i] ?? "")) {
      operator += text[i] ?? "";
      i += 1;
    }
    if (operator === "<<" && text[i] === "-") {
      operator = "<<-";
      i += 1;
    } else if (operator === ">" && text[i] === "|") {
      operator = ">|";
      i += 1;
    } else if (text[i] === "&") {
      operator += "&";
      i += 1;
    }
  }
  while (i < text.length && isBlankChar(text[i] ?? "")) i += 1;
  let target = "";
  while (i < text.length) {
    const ch = text[i] ?? "";
    if (ch === "'") {
      i += 1;
      while (i < text.length && text[i] !== "'") {
        target += text[i] ?? "";
        i += 1;
      }
      if (i < text.length) i += 1;
    } else if (ch === '"') {
      i += 1;
      while (i < text.length) {
        const dch = text[i] ?? "";
        if (dch === "\\") {
          const next = text[i + 1] ?? "";
          if (next === "\\" || next === '"' || next === "$" || next === "`") {
            target += next;
            i += 2;
            continue;
          }
          target += dch;
          i += 1;
          continue;
        }
        if (dch === "$" && text[i + 1] === "(" && text[i + 2] !== "(") {
          const scanned = scanSubstitution(text, i + 2);
          subs.push({
            text: scanned.content,
            line: lineNo,
            assignmentTarget: undefined,
          });
          target += `$(${scanned.content})`;
          i = scanned.endIdx;
          continue;
        }
        if (dch === "`") {
          const scanned = scanBacktick(text, i + 1);
          subs.push({
            text: scanned.content,
            line: lineNo,
            assignmentTarget: undefined,
          });
          target += `\`${scanned.content}\``;
          i = scanned.endIdx;
          continue;
        }
        if (dch === '"') {
          i += 1;
          break;
        }
        target += dch;
        i += 1;
      }
    } else if (ch === "\\") {
      i += 1;
      if (i < text.length) {
        target += text[i] ?? "";
        i += 1;
      }
    } else if (ch === "$" && text[i + 1] === "(" && text[i + 2] !== "(") {
      const scanned = scanSubstitution(text, i + 2);
      subs.push({
        text: scanned.content,
        line: lineNo,
        assignmentTarget: undefined,
      });
      target += `$(${scanned.content})`;
      i = scanned.endIdx;
    } else if (ch === "`") {
      const scanned = scanBacktick(text, i + 1);
      subs.push({
        text: scanned.content,
        line: lineNo,
        assignmentTarget: undefined,
      });
      target += `\`${scanned.content}\``;
      i = scanned.endIdx;
    } else if (
      isBlankChar(ch) ||
      ch === ";" ||
      ch === "&" ||
      ch === "|" ||
      ch === "(" ||
      ch === ")" ||
      ch === ">" ||
      ch === "<"
    ) {
      break;
    } else {
      target += ch;
      i += 1;
    }
  }
  return {
    redirect: { operator, target, fd },
    endIdx: i,
  };
};

const tokenizeLine = (line: RawLine): ReadonlyArray<Segment> => {
  const { text } = line;
  const segments: Array<Segment> = [];
  let words: Array<ShellWord> = [];
  let redirects: Array<ShellRedirect> = [];
  let subs: Array<RawSubstitution> = [];
  let i = 0;

  const flush = (connector: string): void => {
    if (
      words.length > 0 ||
      redirects.length > 0 ||
      subs.length > 0 ||
      connector !== ""
    ) {
      segments.push({
        line: line.line,
        endLine: line.endLine,
        words,
        redirects,
        connectorAfter: connector,
        substitutions: subs,
      });
      words = [];
      redirects = [];
      subs = [];
    }
  };

  while (i < text.length) {
    while (i < text.length && isBlankChar(text[i] ?? "")) i += 1;
    if (i >= text.length) break;

    const ch = text[i] ?? "";
    if (ch === "#") break;

    if (ch === ";") {
      flush(";");
      i += 1;
      continue;
    }
    if (ch === "&" && text[i + 1] === "&") {
      flush("&&");
      i += 2;
      continue;
    }
    if (ch === "&" && text[i + 1] === ">") {
      const parsed = parseRedirection(text, i, "", line.line, subs);
      redirects.push(parsed.redirect);
      i = parsed.endIdx;
      continue;
    }
    if (ch === "|" && text[i + 1] === "|") {
      flush("||");
      i += 2;
      continue;
    }
    if (ch === "|" && text[i + 1] === "&") {
      flush("|&");
      i += 2;
      continue;
    }
    if (ch === "|") {
      flush("|");
      i += 1;
      continue;
    }
    if (ch === "&") {
      flush("&");
      i += 1;
      continue;
    }
    if (ch === "(" && text[i + 1] === "(") {
      const scanned = scanArithmetic(text, i);
      words.push({
        raw: "((",
        value: "((",
        hasUnquotedGlob: false,
        hadQuotes: false,
      });
      words.push({
        raw: scanned.expr,
        value: scanned.expr,
        hasUnquotedGlob: false,
        hadQuotes: false,
      });
      words.push({
        raw: "))",
        value: "))",
        hasUnquotedGlob: false,
        hadQuotes: false,
      });
      i = scanned.endIdx;
      continue;
    }
    if (ch === "(") {
      flush("(");
      i += 1;
      continue;
    }
    if (ch === ")") {
      flush(")");
      i += 1;
      continue;
    }
    if (isRedirectionOp(ch)) {
      const parsed = parseRedirection(text, i, "", line.line, subs);
      redirects.push(parsed.redirect);
      i = parsed.endIdx;
      continue;
    }

    const wordStart = i;
    let value = "";
    let hasUnquotedGlob = false;
    let hadQuotes = false;
    let consumedAsRedirect = false;

    while (i < text.length) {
      const wch = text[i] ?? "";
      if (
        isBlankChar(wch) ||
        wch === ";" ||
        wch === "&" ||
        wch === "|" ||
        wch === "(" ||
        wch === ")"
      ) {
        break;
      }
      if (isRedirectionOp(wch)) {
        const prefix = Str.slice(wordStart, i)(text);
        if (isNumericFdPrefix(prefix)) {
          const parsed = parseRedirection(text, i, prefix, line.line, subs);
          redirects.push(parsed.redirect);
          i = parsed.endIdx;
          value = "";
          consumedAsRedirect = true;
          break;
        }
        break;
      }
      if (wch === "'") {
        hadQuotes = true;
        i += 1;
        while (i < text.length && text[i] !== "'") {
          value += text[i] ?? "";
          i += 1;
        }
        if (i < text.length) i += 1;
        continue;
      }
      if (wch === '"') {
        hadQuotes = true;
        i += 1;
        while (i < text.length) {
          const dch = text[i] ?? "";
          if (dch === "\\") {
            const next = text[i + 1] ?? "";
            if (next === "\\" || next === '"' || next === "$" || next === "`") {
              value += next;
              i += 2;
              continue;
            }
            value += dch;
            i += 1;
            continue;
          }
          if (dch === "$" && text[i + 1] === "{") {
            const rawSoFar = Str.slice(wordStart, i)(text);
            const scanned = scanParamExpansion(
              text,
              i,
              line.line,
              isVarAssign(rawSoFar),
              subs
            );
            value += scanned.raw;
            i = scanned.endIdx;
            continue;
          }
          if (dch === "$" && text[i + 1] === "(") {
            if (text[i + 2] === "(") {
              value += "$((";
              i += 3;
              continue;
            }
            const scanned = scanSubstitution(text, i + 2);
            const rawSoFar = Str.slice(wordStart, i)(text);
            subs.push({
              text: scanned.content,
              line: line.line,
              assignmentTarget: isVarAssign(rawSoFar),
            });
            value += `$(${scanned.content})`;
            i = scanned.endIdx;
            continue;
          }
          if (dch === "`") {
            const scanned = scanBacktick(text, i + 1);
            const rawSoFar = Str.slice(wordStart, i)(text);
            subs.push({
              text: scanned.content,
              line: line.line,
              assignmentTarget: isVarAssign(rawSoFar),
            });
            value += `\`${scanned.content}\``;
            i = scanned.endIdx;
            continue;
          }
          if (dch === '"') {
            i += 1;
            break;
          }
          value += dch;
          i += 1;
        }
        continue;
      }
      if (wch === "\\") {
        i += 1;
        if (i < text.length) {
          value += text[i] ?? "";
          i += 1;
        }
        continue;
      }
      if (wch === "$" && text[i + 1] === "{") {
        const rawSoFar = Str.slice(wordStart, i)(text);
        const scanned = scanParamExpansion(
          text,
          i,
          line.line,
          isVarAssign(rawSoFar),
          subs
        );
        value += scanned.raw;
        i = scanned.endIdx;
        continue;
      }
      if (wch === "$" && text[i + 1] === "(") {
        if (text[i + 2] === "(") {
          value += "$((";
          i += 3;
          continue;
        }
        const scanned = scanSubstitution(text, i + 2);
        const rawSoFar = Str.slice(wordStart, i)(text);
        subs.push({
          text: scanned.content,
          line: line.line,
          assignmentTarget: isVarAssign(rawSoFar),
        });
        value += `$(${scanned.content})`;
        i = scanned.endIdx;
        continue;
      }
      if (wch === "`") {
        const scanned = scanBacktick(text, i + 1);
        const rawSoFar = Str.slice(wordStart, i)(text);
        subs.push({
          text: scanned.content,
          line: line.line,
          assignmentTarget: isVarAssign(rawSoFar),
        });
        value += `\`${scanned.content}\``;
        i = scanned.endIdx;
        continue;
      }
      if (isGlobChar(wch)) {
        hasUnquotedGlob = true;
      }
      value += wch;
      i += 1;
    }

    if (!consumedAsRedirect) {
      const raw = Str.slice(wordStart, i)(text);
      if (value.length > 0 || hadQuotes) {
        if (!(isNumericFdPrefix(raw) && isRedirectionOp(text[i] ?? ""))) {
          words.push({ raw, value, hasUnquotedGlob, hadQuotes });
        }
      }
    }
  }

  flush("");
  return segments;
};

const CONTROL_KEYWORDS = new Set([
  "if",
  "elif",
  "while",
  "until",
  "then",
  "do",
  "else",
  "fi",
  "done",
  "{",
  "}",
]);

interface ShellOptions {
  readonly errexit: boolean;
  readonly pipefail: boolean;
}

const updateShellOptions = (
  current: ShellOptions,
  words: ReadonlyArray<ShellWord>
): ShellOptions => {
  if (words.length < 2 || words[0]?.value !== "set") return current;
  let errexit = current.errexit;
  let pipefail = current.pipefail;
  for (let i = 1; i < words.length; i += 1) {
    const w = words[i]?.value ?? "";
    if (w === "--") break;
    if (Str.startsWith("-")(w) && !Str.startsWith("--")(w) && w.length > 1) {
      if (Str.includes("e")(w)) errexit = true;
      if (Str.includes("o")(w)) {
        const optName = words[i + 1]?.value;
        if (optName === "errexit") {
          errexit = true;
          i += 1;
        } else if (optName === "pipefail") {
          pipefail = true;
          i += 1;
        }
      }
    } else if (Str.startsWith("+")(w) && w.length > 1) {
      if (Str.includes("e")(w)) errexit = false;
      if (Str.includes("o")(w)) {
        const optName = words[i + 1]?.value;
        if (optName === "errexit") {
          errexit = false;
          i += 1;
        } else if (optName === "pipefail") {
          pipefail = false;
          i += 1;
        }
      }
    }
  }
  return { errexit, pipefail };
};

type FlowToken =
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

const expandFlowTokens = (
  segments: ReadonlyArray<Segment>,
  inheritedConditional: boolean,
  inheritedNegated: boolean
): ReadonlyArray<FlowToken> => {
  const tokens: Array<FlowToken> = [];
  let inConditional = inheritedConditional;
  let pendingNegated = inheritedNegated;

  for (const seg of segments) {
    let idx = 0;
    let negated = pendingNegated;
    pendingNegated = false;

    while (idx < seg.words.length) {
      const head = seg.words[idx]?.value ?? "";
      const hadQuotes = seg.words[idx]?.hadQuotes ?? false;
      if (!hadQuotes && CONTROL_KEYWORDS.has(head)) {
        if (
          head === "if" ||
          head === "elif" ||
          head === "while" ||
          head === "until"
        ) {
          inConditional = true;
        } else if (
          head === "then" ||
          head === "do" ||
          head === "else" ||
          head === "fi" ||
          head === "done"
        ) {
          inConditional = false;
        }
        const isLastWord =
          idx === seg.words.length - 1 &&
          seg.redirects.length === 0 &&
          seg.substitutions.length === 0;
        tokens.push({
          kind: "keyword",
          word: head,
          line: seg.line,
          connectorAfter: isLastWord ? seg.connectorAfter : "",
        });
        idx += 1;
        continue;
      }
      if (!hadQuotes && head === "!") {
        negated = !negated;
        idx += 1;
        continue;
      }
      break;
    }

    const remainingWords = Arr.drop(seg.words, idx);
    if (
      remainingWords.length > 0 ||
      seg.redirects.length > 0 ||
      seg.substitutions.length > 0
    ) {
      tokens.push({
        kind: "segment",
        segment: {
          ...seg,
          words: remainingWords,
        },
        negated,
        inConditional,
      });
    } else if (negated && seg.connectorAfter === "(") {
      pendingNegated = true;
    }
  }

  return tokens;
};

type PipelineToken =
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

const isPipeConnector = (connector: string): boolean =>
  connector === "|" || connector === "|&";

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
      const scanned = scanSubstitution(body, i + 2);
      subs.push({ text: scanned.content, line: curLine });
      for (let k = i; k < scanned.endIdx; k += 1) {
        if (body[k] === "\n") curLine += 1;
      }
      i = scanned.endIdx;
      continue;
    }
    if (ch === "`") {
      const scanned = scanBacktick(body, i + 1);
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

const parsePipelineTokens = (
  tokens: ReadonlyArray<PipelineToken>
): ReadonlyArray<ShellStatement> => {
  let pos = 0;

  const parseBlock = (
    stopWords: ReadonlySet<string>
  ): ReadonlyArray<ShellStatement> => {
    const statements: Array<ShellStatement> = [];
    while (pos < tokens.length) {
      const tok = tokens[pos];
      if (tok === undefined) break;
      if (tok.kind === "keyword" && stopWords.has(tok.word)) {
        break;
      }
      if (tok.kind === "keyword" && tok.word === "if") {
        const startLine = tok.line;
        pos += 1;
        const branches: Array<{
          readonly condition: ReadonlyArray<ShellStatement>;
          readonly body: ReadonlyArray<ShellStatement>;
        }> = [];
        while (pos < tokens.length) {
          const condition = parseBlock(new Set(["then", "elif", "else", "fi"]));
          const maybeThen = tokens[pos];
          if (maybeThen?.kind === "keyword" && maybeThen.word === "then") {
            pos += 1;
          }
          const body = parseBlock(new Set(["elif", "else", "fi"]));
          branches.push({ condition, body });
          const nextKw = tokens[pos];
          if (nextKw?.kind === "keyword" && nextKw.word === "elif") {
            pos += 1;
            continue;
          }
          break;
        }
        let elseBody: ReadonlyArray<ShellStatement> | undefined = undefined;
        const maybeElse = tokens[pos];
        if (maybeElse?.kind === "keyword" && maybeElse.word === "else") {
          pos += 1;
          elseBody = parseBlock(new Set(["fi"]));
        }
        let connectorAfter = "";
        const maybeFi = tokens[pos];
        if (maybeFi?.kind === "keyword" && maybeFi.word === "fi") {
          connectorAfter = maybeFi.connectorAfter;
          pos += 1;
        }
        statements.push({
          kind: "if",
          startLine,
          branches,
          elseBody,
          connectorAfter,
        });
        continue;
      }
      if (tok.kind === "keyword" && tok.word === "{") {
        const startLine = tok.line;
        pos += 1;
        const body = parseBlock(new Set(["}"]));
        let connectorAfter = "";
        const maybeClose = tokens[pos];
        if (maybeClose?.kind === "keyword" && maybeClose.word === "}") {
          connectorAfter = maybeClose.connectorAfter;
          pos += 1;
        }
        statements.push({
          kind: "group",
          startLine,
          body,
          connectorAfter,
        });
        continue;
      }
      if (tok.kind === "keyword") {
        pos += 1;
        continue;
      }
      statements.push({ kind: "pipeline", pipeline: tok.pipeline });
      pos += 1;
    }
    return statements;
  };

  return parseBlock(new Set());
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
        const norm = normalizeTargetPath(redir.target);
        if (norm.length > 0 && !NON_EXEC_REDIRECT_TARGETS.has(norm)) {
          targets.push(norm);
        }
      }
    }
    const baseWords = unwrapWords(cmd.words);
    if (baseNameOf(baseWords[0]?.value ?? "") === "tee") {
      let afterDash = false;
      for (let i = 1; i < baseWords.length; i += 1) {
        const w = baseWords[i]?.value ?? "";
        if (!afterDash && w === "--") {
          afterDash = true;
          continue;
        }
        if (!afterDash && Str.startsWith("-")(w)) continue;
        if (w === "-") continue;
        const norm = normalizeTargetPath(w);
        if (norm.length > 0 && !NON_EXEC_REDIRECT_TARGETS.has(norm)) {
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
    const baseWords = unwrapWords(cmd.words);
    return SHELL_INTERPRETERS.has(baseNameOf(baseWords[0]?.value ?? ""));
  });

const commandExecutesAnyTarget = (
  cmd: ShellCommand,
  targets: ReadonlySet<string>
): boolean => {
  if (cmd.isPureAssignment || targets.size === 0) return false;
  const baseWords = unwrapWords(cmd.words);
  const first = baseWords[0]?.value ?? "";
  if (targets.has(normalizeTargetPath(first))) return true;
  const base = baseNameOf(first);
  if (SHELL_INTERPRETERS.has(base) || base === "source" || base === ".") {
    for (let i = 1; i < baseWords.length; i += 1) {
      const arg = baseWords[i]?.value ?? "";
      if (arg === "-c") break;
      if (arg === "-o" || arg === "+o") {
        i += 1;
        continue;
      }
      if (Str.startsWith("-")(arg) || Str.startsWith("+")(arg)) continue;
      if (targets.has(normalizeTargetPath(arg))) return true;
    }
  }
  return false;
};

const hasShellShebang = (bodyLines: ReadonlyArray<RawLine>): boolean => {
  const first = bodyLines[0]?.text ?? "";
  return SHELL_SHEBANG_RE.test(Str.trimStart(first));
};

const parseScriptInternal = (input: {
  readonly script: string;
  readonly startLine: number;
  readonly initialOptions: ShellOptions;
  readonly insideSubstitution: boolean;
  readonly outerConnectorAfter: string;
  readonly outerNextWords: ReadonlyArray<string>;
  readonly outerIsPureAssignment: boolean;
  readonly inheritedConditional: boolean;
  readonly inheritedNegated: boolean;
}): ParsedShellScript => {
  const { outerLines, heredocs } = extractHeredocs(
    input.script,
    input.startLine
  );
  const joined = joinContinuations(outerLines);
  const segments = Arr.flatMap(joined, tokenizeLine);
  const flowTokens = expandFlowTokens(
    segments,
    input.inheritedConditional,
    input.inheritedNegated
  );

  const grouped: Array<
    | {
        readonly kind: "keyword";
        readonly word: string;
        readonly line: number;
        readonly connectorAfter: string;
      }
    | {
        readonly kind: "rawPipeline";
        readonly items: ReadonlyArray<{
          readonly segment: Segment;
          readonly negated: boolean;
          readonly inConditional: boolean;
        }>;
      }
  > = [];

  let tokIdx = 0;
  while (tokIdx < flowTokens.length) {
    const tok = flowTokens[tokIdx];
    if (tok === undefined) break;
    if (tok.kind === "keyword") {
      grouped.push(tok);
      tokIdx += 1;
      continue;
    }
    const items: Array<{
      readonly segment: Segment;
      readonly negated: boolean;
      readonly inConditional: boolean;
    }> = [tok];
    tokIdx += 1;
    while (
      isPipeConnector(items[items.length - 1]?.segment.connectorAfter ?? "") &&
      tokIdx < flowTokens.length
    ) {
      const nextTok = flowTokens[tokIdx];
      if (nextTok === undefined || nextTok.kind !== "segment") break;
      items.push(nextTok);
      tokIdx += 1;
    }
    grouped.push({ kind: "rawPipeline", items });
  }

  let options = input.initialOptions;
  const allCommands: Array<ShellCommand> = [];
  const allPipelines: Array<ShellPipeline> = [];
  const executableHeredocs: Array<ExecutableHeredoc> = [];
  const pipelineTokens: Array<PipelineToken> = [];

  const lastPipelineGroupIdx = (() => {
    let last = -1;
    for (let i = 0; i < grouped.length; i += 1) {
      if (grouped[i]?.kind === "rawPipeline") last = i;
    }
    return last;
  })();

  for (let gIdx = 0; gIdx < grouped.length; gIdx += 1) {
    const entry = grouped[gIdx];
    if (entry === undefined) continue;
    if (entry.kind === "keyword") {
      pipelineTokens.push(entry);
      continue;
    }

    const nextGroup = grouped[gIdx + 1];
    const pipelineNextWords: ReadonlyArray<string> =
      nextGroup !== undefined && nextGroup.kind === "rawPipeline"
        ? Arr.map(nextGroup.items[0]?.segment.words ?? [], (w) => w.raw)
        : [];
    const pipelineNegated = entry.items[0]?.negated ?? false;
    const pipelineConditional = entry.items[0]?.inConditional ?? false;
    const pipelineConnectorAfter =
      entry.items[entry.items.length - 1]?.segment.connectorAfter ?? "";
    const inPipeline = entry.items.length > 1;
    const isFinalInSubstitution =
      input.insideSubstitution && gIdx === lastPipelineGroupIdx;
    const builtCommands: Array<ShellCommand> = [];

    for (let pIdx = 0; pIdx < entry.items.length; pIdx += 1) {
      const item = entry.items[pIdx];
      if (item === undefined) continue;
      const seg = item.segment;
      const isLastInPipeline = pIdx === entry.items.length - 1;
      const nextInPipe = entry.items[pIdx + 1];
      const nextWordsForSub: ReadonlyArray<string> = isLastInPipeline
        ? pipelineNextWords
        : Arr.map(nextInPipe?.segment.words ?? [], (w) => w.raw);

      let assignmentTarget: string | undefined = undefined;
      let cmdStart = 0;
      while (cmdStart < seg.words.length) {
        const raw = seg.words[cmdStart]?.raw ?? "";
        const target = isVarAssign(raw);
        if (target === undefined) break;
        assignmentTarget = target;
        cmdStart += 1;
      }

      const cmdWords = Arr.drop(seg.words, cmdStart);
      const isPureAssignment = cmdWords.length === 0 && seg.words.length > 0;
      const effectiveWords = isPureAssignment ? seg.words : cmdWords;

      if (!isPureAssignment && effectiveWords.length > 0) {
        options = updateShellOptions(options, effectiveWords);
      }

      const subCommands: Array<ShellCommand> = [];
      for (const sub of seg.substitutions) {
        const parsedSub = parseScriptInternal({
          script: sub.text,
          startLine: sub.line,
          initialOptions: options,
          insideSubstitution: true,
          outerConnectorAfter: isLastInPipeline
            ? pipelineConnectorAfter
            : seg.connectorAfter,
          outerNextWords: nextWordsForSub,
          outerIsPureAssignment: isPureAssignment && !inPipeline,
          inheritedConditional: pipelineConditional,
          inheritedNegated: pipelineNegated,
        });
        for (const subCmd of parsedSub.commands) {
          const enriched: ShellCommand = {
            ...subCmd,
            assignmentTarget: subCmd.assignmentTarget ?? sub.assignmentTarget,
          };
          subCommands.push(enriched);
          allCommands.push(enriched);
        }
        for (const subHd of parsedSub.executableHeredocs) {
          executableHeredocs.push(subHd);
        }
      }

      if (effectiveWords.length > 0 || seg.redirects.length > 0) {
        const cmd: ShellCommand = {
          line: seg.line,
          endLine: seg.endLine,
          words: effectiveWords,
          redirects: seg.redirects,
          connectorAfter: seg.connectorAfter,
          pipelineConnectorAfter,
          pipelineNextWords,
          inPipeline,
          isLastInPipeline,
          outerConnectorAfter: input.outerConnectorAfter,
          outerNextWords: input.outerNextWords,
          outerIsPureAssignment: input.outerIsPureAssignment,
          isFinalInSubstitution: isFinalInSubstitution && isLastInPipeline,
          inConditional: pipelineConditional,
          negated: pipelineNegated,
          errexit: options.errexit,
          pipefail: options.pipefail,
          insideSubstitution: input.insideSubstitution,
          assignmentTarget,
          isPureAssignment,
          subCommands,
        };
        builtCommands.push(cmd);
        allCommands.push(cmd);
      }
    }

    if (builtCommands.length > 0) {
      const pipeline: ShellPipeline = {
        line: builtCommands[0]?.line ?? input.startLine,
        endLine:
          builtCommands[builtCommands.length - 1]?.endLine ?? input.startLine,
        commands: builtCommands,
        negated: pipelineNegated,
        connectorAfter: pipelineConnectorAfter,
        inConditional: pipelineConditional,
      };
      allPipelines.push(pipeline);
      pipelineTokens.push({ kind: "pipeline", pipeline });
    }
  }

  for (const hd of heredocs) {
    const ownerPipeline = Arr.findFirst(
      allPipelines,
      (p) =>
        Num.between(hd.headerLine, { minimum: p.line, maximum: p.endLine }) &&
        Arr.some(p.commands, (cmd) =>
          Arr.some(
            cmd.redirects,
            (r) =>
              (r.operator === "<<" || r.operator === "<<-") &&
              r.target === hd.delimiter
          )
        )
    );

    const writtenTargets = new Set(
      Option.isSome(ownerPipeline)
        ? collectWrittenTargetsFromPipeline(ownerPipeline.value)
        : []
    );

    const executedLater =
      writtenTargets.size > 0 &&
      Arr.some(
        allCommands,
        (cmd) =>
          cmd.line >= hd.headerLine &&
          commandExecutesAnyTarget(cmd, writtenTargets)
      );

    const isExecutable =
      (Option.isSome(ownerPipeline) &&
        pipelineFeedsShellInterpreter(ownerPipeline.value)) ||
      hasShellShebang(hd.bodyLines) ||
      executedLater;

    if (isExecutable && hd.bodyLines.length > 0) {
      executableHeredocs.push({
        startLine: hd.startLine,
        script: Arr.join(
          Arr.map(hd.bodyLines, (ln) => ln.text),
          "\n"
        ),
      });
    }

    if (!hd.quoted && hd.bodyLines.length > 0) {
      const heredocSubs = scanUnquotedHeredocSubstitutions(hd.bodyLines);
      for (const sub of heredocSubs) {
        const parsedSub = parseScriptInternal({
          script: sub.text,
          startLine: sub.line,
          initialOptions: options,
          insideSubstitution: true,
          outerConnectorAfter: "",
          outerNextWords: [],
          outerIsPureAssignment: false,
          inheritedConditional: false,
          inheritedNegated: false,
        });
        for (const subCmd of parsedSub.commands) {
          allCommands.push(subCmd);
        }
        for (const subHd of parsedSub.executableHeredocs) {
          executableHeredocs.push(subHd);
        }
      }
    }
  }

  const statements = parsePipelineTokens(pipelineTokens);
  return {
    commands: allCommands,
    statements,
    executableHeredocs,
  };
};

export const parseShellScript = (input: {
  readonly script: string;
  readonly startLine?: number;
}): ParsedShellScript =>
  parseScriptInternal({
    script: input.script,
    startLine: input.startLine ?? 1,
    initialOptions: { errexit: true, pipefail: false },
    insideSubstitution: false,
    outerConnectorAfter: "",
    outerNextWords: [],
    outerIsPureAssignment: false,
    inheritedConditional: false,
    inheritedNegated: false,
  });
