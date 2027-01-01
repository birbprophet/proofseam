import * as Str from "effect/String";

import {
  type RawSubstitution,
  shellLexUtils,
  type ShellRedirect,
} from "./shell-types.ts";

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
  while (i < text.length && shellLexUtils.isBlankChar(text[i] ?? "")) i += 1;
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
      shellLexUtils.isBlankChar(ch) ||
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

export const shellScanOps = {
  scanSubstitution,
  scanBacktick,
  scanParamExpansion,
  scanArithmetic,
  isRedirectionOp,
  isNumericFdPrefix,
  parseRedirection,
};
