import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

export interface ShellWord {
  readonly raw: string;
  readonly value: string;
  readonly hasUnquotedGlob: boolean;
  readonly hadQuotes: boolean;
}

export interface ShellCommand {
  readonly line: number;
  readonly words: ReadonlyArray<ShellWord>;
  readonly connectorAfter: string;
  readonly outerConnectorAfter: string;
  readonly outerNextWords: ReadonlyArray<string>;
  readonly inConditional: boolean;
  readonly negated: boolean;
  readonly errexit: boolean;
  readonly insideSubstitution: boolean;
  readonly assignmentTarget: string | undefined;
  readonly isPureAssignment: boolean;
}

interface RawLine {
  readonly line: number;
  readonly text: string;
}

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

const stripHeredocs = (script: string): ReadonlyArray<RawLine> => {
  const rawLines = Str.split("\n")(Str.replace(/\r\n/g, "\n")(script));
  const out: Array<RawLine> = [];
  const pending: Array<{
    readonly delimiter: string;
    readonly stripTabs: boolean;
  }> = [];
  let lineIdx = 0;

  while (lineIdx < rawLines.length) {
    const text = rawLines[lineIdx] ?? "";
    const lineNo = lineIdx + 1;
    lineIdx += 1;

    if (pending.length > 0) {
      const current = pending[0];
      if (current !== undefined) {
        const candidate = current.stripTabs
          ? Str.replace(/^\t+/u, "")(text)
          : text;
        if (candidate === current.delimiter) {
          pending.shift();
        }
      }
      out.push({ line: lineNo, text: "" });
      continue;
    }

    const found = findHeredocMarkers(text);
    for (const marker of found) {
      pending.push(marker);
    }
    out.push({ line: lineNo, text });
  }

  return out;
};

const findHeredocMarkers = (
  line: string
): ReadonlyArray<{
  readonly delimiter: string;
  readonly stripTabs: boolean;
}> => {
  const markers: Array<{
    readonly delimiter: string;
    readonly stripTabs: boolean;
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
      while (i < line.length) {
        const dch = line[i] ?? "";
        if (dch === "'" || dch === '"') {
          const quote = dch;
          i += 1;
          while (i < line.length && line[i] !== quote) {
            delim += line[i] ?? "";
            i += 1;
          }
          if (i < line.length) i += 1;
        } else if (dch === "\\") {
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
        markers.push({ delimiter: delim, stripTabs });
      }
      continue;
    }
    i += 1;
  }

  return markers;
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
    i += 1;

    while (i < lines.length && hasTrailingUnescapedBackslash(combined)) {
      const next = lines[i];
      if (next === undefined) break;
      combined = Str.slice(0, combined.length - 1)(combined) + next.text;
      i += 1;
    }

    out.push({ line: startLine, text: combined });
  }

  return out;
};

const hasTrailingUnescapedBackslash = (text: string): boolean => {
  let count = 0;
  for (let i = text.length - 1; i >= 0 && text[i] === "\\"; i -= 1) {
    count += 1;
  }
  return count % 2 === 1;
};

interface Segment {
  readonly line: number;
  readonly words: ReadonlyArray<ShellWord>;
  readonly connectorAfter: string;
  readonly substitutions: ReadonlyArray<{
    readonly text: string;
    readonly line: number;
    readonly assignmentTarget: string | undefined;
  }>;
}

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

const isRedirectionOp = (ch: string): boolean => ch === ">" || ch === "<";

const isNumericFdPrefix = (raw: string): boolean => {
  if (raw.length === 0) return false;
  for (let i = 0; i < raw.length; i += 1) {
    const ch = raw[i] ?? "";
    if (ch < "0" || ch > "9") return false;
  }
  return true;
};

const skipRedirection = (text: string, startIdx: number): number => {
  let i = startIdx;
  while (i < text.length && isRedirectionOp(text[i] ?? "")) i += 1;
  if (text[i] === "&") i += 1;
  while (i < text.length && isBlankChar(text[i] ?? "")) i += 1;
  while (i < text.length) {
    const ch = text[i] ?? "";
    if (ch === "'") {
      i += 1;
      while (i < text.length && text[i] !== "'") i += 1;
      if (i < text.length) i += 1;
    } else if (ch === '"') {
      i += 1;
      while (i < text.length) {
        const dch = text[i] ?? "";
        if (dch === "\\") {
          i += 2;
          continue;
        }
        if (dch === '"') {
          i += 1;
          break;
        }
        i += 1;
      }
    } else if (ch === "\\") {
      i += 2;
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
      i += 1;
    }
  }
  return i;
};

const tokenizeLine = (line: RawLine): ReadonlyArray<Segment> => {
  const { text } = line;
  const segments: Array<Segment> = [];
  let words: Array<ShellWord> = [];
  let subs: Array<{
    readonly text: string;
    readonly line: number;
    readonly assignmentTarget: string | undefined;
  }> = [];
  let i = 0;

  const flush = (connector: string): void => {
    if (words.length > 0 || subs.length > 0 || connector !== "") {
      segments.push({
        line: line.line,
        words,
        connectorAfter: connector,
        substitutions: subs,
      });
      words = [];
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
      i = skipRedirection(text, i);
      continue;
    }

    const wordStart = i;
    let value = "";
    let hasUnquotedGlob = false;
    let hadQuotes = false;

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
          i = skipRedirection(text, i);
          value = "";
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
          if (dch === "$" && text[i + 1] === "(") {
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
      if (wch === "$" && text[i + 1] === "(") {
        if (text[i + 2] === "(") {
          i += 2;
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

    const raw = Str.slice(wordStart, i)(text);
    if (value.length > 0 || hadQuotes) {
      if (!(isNumericFdPrefix(raw) && isRedirectionOp(text[i] ?? ""))) {
        words.push({ raw, value, hasUnquotedGlob, hadQuotes });
      }
    }
  }

  flush("");
  return segments;
};

const CONTROL_OPENERS = new Set(["if", "elif", "while", "until"]);
const CONTROL_BLOCK_WORDS = new Set([
  "then",
  "do",
  "else",
  "fi",
  "done",
  "{",
  "}",
]);

const updateErrexit = (
  current: boolean,
  words: ReadonlyArray<ShellWord>
): boolean => {
  if (words.length < 2 || words[0]?.value !== "set") return current;
  let next = current;
  for (let i = 1; i < words.length; i += 1) {
    const w = words[i]?.value ?? "";
    if (w === "-o" && words[i + 1]?.value === "errexit") {
      next = true;
      i += 1;
    } else if (w === "+o" && words[i + 1]?.value === "errexit") {
      next = false;
      i += 1;
    } else if (Str.startsWith("-")(w) && !Str.startsWith("--")(w)) {
      if (Str.includes("e")(w)) next = true;
    } else if (Str.startsWith("+")(w)) {
      if (Str.includes("e")(w)) next = false;
    }
  }
  return next;
};

const parseSegments = (
  segments: ReadonlyArray<Segment>,
  initialErrexit: boolean,
  insideSubstitution: boolean,
  outerConnectorAfter: string,
  outerNextWords: ReadonlyArray<string>,
  inheritedConditional: boolean,
  inheritedNegated: boolean
): ReadonlyArray<ShellCommand> => {
  const commands: Array<ShellCommand> = [];
  let errexit = initialErrexit;
  let inConditional = inheritedConditional;
  let pendingNegated = inheritedNegated;

  for (let segIdx = 0; segIdx < segments.length; segIdx += 1) {
    const seg = segments[segIdx];
    if (seg === undefined) continue;
    const nextSeg = segments[segIdx + 1];
    const nextSegWords =
      nextSeg !== undefined ? Arr.map(nextSeg.words, (word) => word.raw) : [];
    let idx = 0;
    let negated = pendingNegated;
    pendingNegated = false;

    while (idx < seg.words.length) {
      const head = seg.words[idx]?.value ?? "";
      if (CONTROL_OPENERS.has(head)) {
        inConditional = true;
        idx += 1;
        continue;
      }
      if (CONTROL_BLOCK_WORDS.has(head)) {
        if (
          head === "then" ||
          head === "do" ||
          head === "else" ||
          head === "fi" ||
          head === "done"
        ) {
          inConditional = false;
        }
        idx += 1;
        continue;
      }
      if (head === "!") {
        negated = true;
        idx += 1;
        continue;
      }
      break;
    }

    const effectiveWords = Arr.drop(seg.words, idx);
    let assignmentTarget: string | undefined = undefined;
    let cmdStart = 0;

    while (cmdStart < effectiveWords.length) {
      const raw = effectiveWords[cmdStart]?.raw ?? "";
      const target = isVarAssign(raw);
      if (target === undefined) break;
      assignmentTarget = target;
      cmdStart += 1;
    }

    const cmdWords = Arr.drop(effectiveWords, cmdStart);
    if (cmdWords.length > 0) {
      errexit = updateErrexit(errexit, cmdWords);
      commands.push({
        line: seg.line,
        words: cmdWords,
        connectorAfter: seg.connectorAfter,
        outerConnectorAfter,
        outerNextWords,
        inConditional,
        negated,
        errexit,
        insideSubstitution,
        assignmentTarget,
        isPureAssignment: false,
      });
    } else if (effectiveWords.length > 0) {
      commands.push({
        line: seg.line,
        words: effectiveWords,
        connectorAfter: seg.connectorAfter,
        outerConnectorAfter,
        outerNextWords,
        inConditional,
        negated,
        errexit,
        insideSubstitution,
        assignmentTarget,
        isPureAssignment: true,
      });
    }

    for (const sub of seg.substitutions) {
      const subLines = joinContinuations(stripHeredocs(sub.text));
      const adjusted = Arr.map(subLines, (sl) => ({
        line: sub.line + sl.line - 1,
        text: sl.text,
      }));
      const subSegs = Arr.flatMap(adjusted, tokenizeLine);
      for (const subCmd of parseSegments(
        subSegs,
        errexit,
        true,
        seg.connectorAfter,
        nextSegWords,
        inConditional,
        negated
      )) {
        commands.push({
          ...subCmd,
          assignmentTarget: subCmd.assignmentTarget ?? sub.assignmentTarget,
        });
      }
    }

    if (
      seg.connectorAfter === ";" ||
      seg.connectorAfter === "" ||
      seg.connectorAfter === "\n"
    ) {
      pendingNegated = false;
    } else if (seg.connectorAfter === "&&" || seg.connectorAfter === "||") {
      pendingNegated = false;
    }
  }

  return commands;
};

export const parseShellCommands = (input: {
  readonly script: string;
  readonly startLine?: number;
}): ReadonlyArray<ShellCommand> => {
  const startLine = input.startLine ?? 1;
  const withoutHeredocs = stripHeredocs(input.script);
  const joined = joinContinuations(withoutHeredocs);
  const shifted = Arr.map(joined, (ln) => ({
    line: startLine + ln.line - 1,
    text: ln.text,
  }));
  const segments = Arr.flatMap(shifted, tokenizeLine);
  return parseSegments(segments, true, false, "", [], false, false);
};

export const stripShellCommentsAndHeredocs = (script: string): string => {
  const lines = stripHeredocs(script);
  return Arr.join(
    Arr.map(lines, (ln) =>
      Str.startsWith("#")(Str.trimStart(ln.text)) ? "" : ln.text
    ),
    "\n"
  );
};
