import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { shellScanOps } from "./shell-scan.ts";
import {
  type FlowToken,
  type PipelineToken,
  type RawLine,
  type RawSubstitution,
  type Segment,
  shellLexUtils,
  type ShellOptions,
  type ShellRedirect,
  type ShellStatement,
  type ShellWord,
} from "./shell-types.ts";

const { isBlankChar, isVarAssign } = shellLexUtils;
const {
  isNumericFdPrefix,
  isRedirectionOp,
  parseRedirection,
  scanArithmetic,
  scanBacktick,
  scanParamExpansion,
  scanSubstitution,
} = shellScanOps;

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

export const shellTokenOps = {
  tokenizeLine,
  updateShellOptions,
  expandFlowTokens,
  isPipeConnector,
  parsePipelineTokens,
};
