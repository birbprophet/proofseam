import { readdirSync, readFileSync } from "node:fs";
import { join, relative } from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { guardProofOps, type GuardTarget } from "./guard-proof.ts";
import { IDENT_CHAR, lexerOps } from "./lexer.ts";

const RETURN_WORD = /(?<![.\w#])return\b/y;
const FN_WORD = /\bfn\b/;
const IF_EARLY_EXIT = /^if\s+([\s\S]+)$/;
const IF_POSITIVE = /^(?:else\s+)?if\s+([\s\S]+)$/;
const QUALIFIED_BOX_PREFIX =
  /^(?:::\s*)?(?:[A-Za-z_][A-Za-z0-9_]*\s*::\s*)*Box\b/;
const AS_WORD = /as\b/y;
const NEW_WORD = /new\b/y;

const UTF8_DECODER = new TextDecoder("utf-8", { fatal: true });

const isScopeBoundaryHeader = (header: string): boolean =>
  FN_WORD.test(header) || /(?:^|[\s=(,])(?:move\s*)?\|[^|]*\|$/.test(header);

interface EarlyExitRecord {
  readonly target: GuardTarget;
  readonly guardStart: number;
  readonly guardEnd: number;
}

interface Frame {
  readonly header: string;
  readonly headerStart: number;
  readonly bodyStart: number;
  readonly earlyExitGuards: Array<EarlyExitRecord>;
  stmtStart: number;
  paren: number;
  bracket: number;
  hasTopLevelReturn: boolean;
}

const hasExactCapacityGuard = (
  cleaned: string,
  callIndex: number,
  receiver: string
): boolean => {
  const stack: Array<Frame> = [];
  let stmtStart = 0;

  for (let i = 0; i < callIndex; i += 1) {
    const c = cleaned[i];
    const top = stack[stack.length - 1];
    if (c === "(") {
      if (top !== undefined) {
        top.paren += 1;
      }
      continue;
    }
    if (c === ")") {
      if (top !== undefined) {
        top.paren = Math.max(0, top.paren - 1);
      }
      continue;
    }
    if (c === "[") {
      if (top !== undefined) {
        top.bracket += 1;
      }
      continue;
    }
    if (c === "]") {
      if (top !== undefined) {
        top.bracket = Math.max(0, top.bracket - 1);
      }
      continue;
    }
    if (c === ";") {
      if (top === undefined || (top.paren === 0 && top.bracket === 0)) {
        stmtStart = i + 1;
        if (top !== undefined) {
          top.stmtStart = i + 1;
        }
      }
      continue;
    }
    if (c === "{") {
      const headerStart = lexerOps.skipWhitespace(cleaned, stmtStart);
      const header = Str.trim(Str.slice(cleaned, headerStart, i));
      stack.push({
        header,
        headerStart,
        bodyStart: i + 1,
        earlyExitGuards: [],
        stmtStart: i + 1,
        paren: 0,
        bracket: 0,
        hasTopLevelReturn: false,
      });
      stmtStart = i + 1;
      continue;
    }
    if (c === "}") {
      const popped = stack.pop();
      const parent = stack[stack.length - 1];
      if (
        popped !== undefined &&
        parent !== undefined &&
        popped.hasTopLevelReturn
      ) {
        const match = IF_EARLY_EXIT.exec(popped.header);
        if (match !== null) {
          for (const target of guardProofOps.extractEarlyExitTargets(
            match[1] ?? "",
            receiver
          )) {
            parent.earlyExitGuards.push({
              target,
              guardStart: popped.headerStart,
              guardEnd: i + 1,
            });
          }
        }
      }
      stmtStart = i + 1;
      if (parent !== undefined && parent.paren === 0 && parent.bracket === 0) {
        parent.stmtStart = i + 1;
      }
      continue;
    }
    if (
      top !== undefined &&
      top.paren === 0 &&
      top.bracket === 0 &&
      c === "r"
    ) {
      RETURN_WORD.lastIndex = i;
      if (
        RETURN_WORD.test(cleaned) &&
        Str.trim(Str.slice(cleaned, top.stmtStart, i)).length === 0
      ) {
        top.hasTopLevelReturn = true;
      }
    }
  }

  for (let k = stack.length - 1; k >= 0; k -= 1) {
    const frame = stack[k];
    if (frame === undefined) {
      continue;
    }
    for (let g = frame.earlyExitGuards.length - 1; g >= 0; g -= 1) {
      const rec = frame.earlyExitGuards[g];
      if (
        rec !== undefined &&
        guardProofOps.verifyGuardProof(cleaned, receiver, {
          target: rec.target,
          initFrameStart: frame.bodyStart,
          guardStart: rec.guardStart,
          guardEnd: rec.guardEnd,
          isPositiveBranch: false,
          callIndex,
        })
      ) {
        return true;
      }
    }
    const posMatch = IF_POSITIVE.exec(frame.header);
    if (posMatch !== null) {
      const parent = stack[k - 1];
      const initFrameStart =
        parent !== undefined ? parent.bodyStart : frame.bodyStart;
      for (const target of guardProofOps.extractPositiveTargets(
        posMatch[1] ?? "",
        receiver
      )) {
        if (
          guardProofOps.verifyGuardProof(cleaned, receiver, {
            target,
            initFrameStart,
            guardStart: frame.headerStart,
            guardEnd: frame.bodyStart,
            isPositiveBranch: true,
            callIndex,
          })
        ) {
          return true;
        }
      }
    }
    if (isScopeBoundaryHeader(frame.header)) {
      break;
    }
  }
  return false;
};

const findSimpleReceiver = (
  cleaned: string,
  callIndex: number
): string | undefined => {
  let i = callIndex - 1;
  while (i >= 0 && /\s/.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  if (i < 0 || cleaned[i] !== ".") {
    return undefined;
  }
  i -= 1;
  while (i >= 0 && /\s/.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  const end = i + 1;
  while (i >= 0 && IDENT_CHAR.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  const start = i + 1;
  if (start >= end) {
    return undefined;
  }
  const ident = Str.slice(cleaned, start, end);
  if (/^[0-9]/.test(ident)) {
    return undefined;
  }
  let before = start - 1;
  while (before >= 0 && /\s/.test(cleaned[before] ?? "")) {
    before -= 1;
  }
  if (
    before >= 0 &&
    (cleaned[before] === "." ||
      (cleaned[before] === ":" && cleaned[before - 1] === ":"))
  ) {
    return undefined;
  }
  return ident;
};

const extractQualifiedSelfType = (inner: string): string => {
  let angle = 0;
  let paren = 0;
  let bracket = 0;
  for (let i = 0; i < inner.length; i += 1) {
    const c = inner[i];
    if (c === "<") {
      angle += 1;
    } else if (c === ">" && inner[i - 1] !== "-" && inner[i - 1] !== "=") {
      angle = Math.max(0, angle - 1);
    } else if (c === "(") {
      paren += 1;
    } else if (c === ")") {
      paren = Math.max(0, paren - 1);
    } else if (c === "[") {
      bracket += 1;
    } else if (c === "]") {
      bracket = Math.max(0, bracket - 1);
    } else if (angle === 0 && paren === 0 && bracket === 0 && c === "a") {
      const prev = i > 0 ? inner[i - 1] : undefined;
      if (prev === undefined || !IDENT_CHAR.test(prev)) {
        AS_WORD.lastIndex = i;
        if (AS_WORD.test(inner)) {
          return Str.trim(Str.slice(inner, 0, i));
        }
      }
    }
  }
  return Str.trim(inner);
};

const isQualifiedBoxType = (inner: string): boolean => {
  const selfType = extractQualifiedSelfType(inner);
  const prefixMatch = QUALIFIED_BOX_PREFIX.exec(selfType);
  if (prefixMatch === null) {
    return false;
  }
  let rest = Str.trim(Str.slice(selfType, prefixMatch[0].length));
  if (rest.length === 0) {
    return true;
  }
  if (Str.startsWith(rest, "::")) {
    rest = Str.trim(Str.slice(rest, 2));
  }
  if (!Str.startsWith(rest, "<")) {
    return false;
  }
  return lexerOps.skipBalancedAngles(rest, 0) === rest.length;
};

const findBoxNewViolations = (
  cleaned: string,
  rel: string
): ReadonlyArray<string> => {
  const errors: Array<string> = [];
  const boxPattern = /\bBox\b/g;
  for (
    let match = boxPattern.exec(cleaned);
    match !== null;
    match = boxPattern.exec(cleaned)
  ) {
    let i = lexerOps.skipWhitespace(cleaned, match.index + match[0].length);
    if (!Str.startsWith(cleaned, "::", i)) {
      continue;
    }
    i = lexerOps.skipWhitespace(cleaned, i + 2);
    if (cleaned[i] === "<") {
      const afterAngle = lexerOps.skipBalancedAngles(cleaned, i);
      if (afterAngle === undefined) {
        continue;
      }
      i = lexerOps.skipWhitespace(cleaned, afterAngle);
      if (!Str.startsWith(cleaned, "::", i)) {
        continue;
      }
      i = lexerOps.skipWhitespace(cleaned, i + 2);
    }
    NEW_WORD.lastIndex = i;
    if (NEW_WORD.test(cleaned)) {
      errors.push(
        `${rel}:${lexerOps.lineAt(cleaned, match.index)}: banned Box::new`
      );
    }
  }

  for (let i = 0; i < cleaned.length; i += 1) {
    if (cleaned[i] !== "<") {
      continue;
    }
    let prev = i - 1;
    while (prev >= 0 && /\s/.test(cleaned[prev] ?? "")) {
      prev -= 1;
    }
    if (prev >= 1 && cleaned[prev] === ":" && cleaned[prev - 1] === ":") {
      continue;
    }
    const afterAngle = lexerOps.skipBalancedAngles(cleaned, i);
    if (afterAngle === undefined) {
      continue;
    }
    let k = lexerOps.skipWhitespace(cleaned, afterAngle);
    if (!Str.startsWith(cleaned, "::", k)) {
      continue;
    }
    k = lexerOps.skipWhitespace(cleaned, k + 2);
    NEW_WORD.lastIndex = k;
    if (!NEW_WORD.test(cleaned)) {
      continue;
    }
    const inner = Str.slice(cleaned, i + 1, afterAngle - 1);
    if (isQualifiedBoxType(inner)) {
      errors.push(`${rel}:${lexerOps.lineAt(cleaned, i)}: banned Box::new`);
    }
  }
  return errors;
};

const BANNED: ReadonlyArray<Readonly<{ name: string; pattern: RegExp }>> = [
  { name: "shrink_to_fit", pattern: /\bshrink_to_fit\s*\(/g },
  { name: "shrink_to", pattern: /\bshrink_to\s*\(/g },
];

const collectRustFiles = (dir: string): ReadonlyArray<string> => {
  const out: Array<string> = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...collectRustFiles(full));
    } else if (
      entry.isFile() &&
      Str.endsWith(entry.name, ".rs") &&
      !Str.endsWith(entry.name, "_test.rs")
    ) {
      out.push(full);
    }
  }
  return Arr.sort(out, Order.String);
};

const checkFile = (root: string, file: string): ReadonlyArray<string> => {
  const raw = UTF8_DECODER.decode(readFileSync(file));
  const cleaned = lexerOps.stripCfgTest(lexerOps.stripCommentsAndLiterals(raw));
  const rel = relative(root, file);
  const errors: Array<string> = [];

  for (const rule of BANNED) {
    rule.pattern.lastIndex = 0;
    for (
      let match = rule.pattern.exec(cleaned);
      match !== null;
      match = rule.pattern.exec(cleaned)
    ) {
      errors.push(
        `${rel}:${lexerOps.lineAt(cleaned, match.index)}: banned ${rule.name}`
      );
    }
  }

  errors.push(...findBoxNewViolations(cleaned, rel));

  const boxedCall = /\binto_boxed_slice\s*\(/g;
  for (
    let match = boxedCall.exec(cleaned);
    match !== null;
    match = boxedCall.exec(cleaned)
  ) {
    const receiver = findSimpleReceiver(cleaned, match.index);
    if (receiver === undefined) {
      errors.push(
        `${rel}:${lexerOps.lineAt(cleaned, match.index)}: unguarded into_boxed_slice()`
      );
    } else if (!hasExactCapacityGuard(cleaned, match.index, receiver)) {
      errors.push(
        `${rel}:${lexerOps.lineAt(cleaned, match.index)}: unguarded ${receiver}.into_boxed_slice()`
      );
    }
  }

  return errors;
};

export const allocCheckOps = {
  collectRustFiles,
  checkFile,
};
