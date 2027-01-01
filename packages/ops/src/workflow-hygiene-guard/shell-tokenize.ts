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

const isGlobChar = (ch: string): boolean =>
  ch === "*" || ch === "?" || ch === "[";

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
    while (i < text.length && shellLexUtils.isBlankChar(text[i] ?? "")) i += 1;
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
      const parsed = shellScanOps.parseRedirection(
        text,
        i,
        "",
        line.line,
        subs
      );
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
      const scanned = shellScanOps.scanArithmetic(text, i);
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
    if (shellScanOps.isRedirectionOp(ch)) {
      const parsed = shellScanOps.parseRedirection(
        text,
        i,
        "",
        line.line,
        subs
      );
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
        shellLexUtils.isBlankChar(wch) ||
        wch === ";" ||
        wch === "&" ||
        wch === "|" ||
        wch === "(" ||
        wch === ")"
      ) {
        break;
      }
      if (shellScanOps.isRedirectionOp(wch)) {
        const prefix = Str.slice(wordStart, i)(text);
        if (shellScanOps.isNumericFdPrefix(prefix)) {
          const parsed = shellScanOps.parseRedirection(
            text,
            i,
            prefix,
            line.line,
            subs
          );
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
            const scanned = shellScanOps.scanParamExpansion(
              text,
              i,
              line.line,
              shellLexUtils.isVarAssign(rawSoFar),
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
            const scanned = shellScanOps.scanSubstitution(text, i + 2);
            const rawSoFar = Str.slice(wordStart, i)(text);
            subs.push({
              text: scanned.content,
              line: line.line,
              assignmentTarget: shellLexUtils.isVarAssign(rawSoFar),
            });
            value += `$(${scanned.content})`;
            i = scanned.endIdx;
            continue;
          }
          if (dch === "`") {
            const scanned = shellScanOps.scanBacktick(text, i + 1);
            const rawSoFar = Str.slice(wordStart, i)(text);
            subs.push({
              text: scanned.content,
              line: line.line,
              assignmentTarget: shellLexUtils.isVarAssign(rawSoFar),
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
        const scanned = shellScanOps.scanParamExpansion(
          text,
          i,
          line.line,
          shellLexUtils.isVarAssign(rawSoFar),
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
        const scanned = shellScanOps.scanSubstitution(text, i + 2);
        const rawSoFar = Str.slice(wordStart, i)(text);
        subs.push({
          text: scanned.content,
          line: line.line,
          assignmentTarget: shellLexUtils.isVarAssign(rawSoFar),
        });
        value += `$(${scanned.content})`;
        i = scanned.endIdx;
        continue;
      }
      if (wch === "`") {
        const scanned = shellScanOps.scanBacktick(text, i + 1);
        const rawSoFar = Str.slice(wordStart, i)(text);
        subs.push({
          text: scanned.content,
          line: line.line,
          assignmentTarget: shellLexUtils.isVarAssign(rawSoFar),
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
        if (
          !(
            shellScanOps.isNumericFdPrefix(raw) &&
            shellScanOps.isRedirectionOp(text[i] ?? "")
          )
        ) {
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

const isPipeConnector = (connector: string): boolean =>
  connector === "|" || connector === "|&";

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

export const shellTokenOps = {
  tokenizeLine,
  updateShellOptions,
  expandFlowTokens,
  isPipeConnector,
  parsePipelineTokens,
};
