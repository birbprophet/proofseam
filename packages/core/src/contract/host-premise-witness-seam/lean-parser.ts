import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import {
  constantOps,
  hasLeanProofBody,
  LEAN_IDENT_CHAR_RE,
  LEAN_NON_PROOF_DECL_KINDS,
  LEAN_QUALIFIED_NAME_RE,
  LEAN_SORRY_RE,
  stripLeanAttributesAndModifiers,
} from "./constants.ts";

const { tryConsumeLeanCharLiteral } = constantOps;

export interface LeanProofDecl {
  readonly qualifiedName: string;
  readonly hasProof: boolean;
  readonly hasSorry: boolean;
}

const stripLeanStep = (
  content: string,
  checkBlockDepth: (blockDepth: number) => boolean
): string => {
  const out: Array<string> = [];
  const n = content.length;
  let blockDepth = 0;
  let prevWasIdentChar = false;
  let i = 0;
  while (i < n) {
    const ch = content[i];
    const next = content[i + 1];
    if (checkBlockDepth(blockDepth)) {
      if (ch === "/" && next === "-") {
        blockDepth += 1;
        out.push(" ", " ");
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth -= 1;
        out.push(" ", " ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i += 1;
      }
      prevWasIdentChar = false;
      continue;
    }
    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out.push(" ", " ");
      prevWasIdentChar = false;
      i += 2;
      continue;
    }
    if (ch === "-" && next === "-") {
      while (i < n && content[i] !== "\n") {
        out.push(" ");
        i += 1;
      }
      prevWasIdentChar = false;
      continue;
    }
    if (ch === "'" && !prevWasIdentChar) {
      const charEnd = tryConsumeLeanCharLiteral(content, i);
      if (charEnd !== -1) {
        for (let k = i; k < charEnd; k += 1) out.push(" ");
        prevWasIdentChar = false;
        i = charEnd;
        continue;
      }
    }
    if (ch === '"') {
      out.push(" ");
      i += 1;
      while (i < n) {
        if (content[i] === "\\" && i + 1 < n) {
          out.push(" ", content[i + 1] === "\n" ? "\n" : " ");
          i += 2;
          continue;
        }
        if (content[i] === '"') {
          out.push(" ");
          i += 1;
          break;
        }
        out.push(content[i] === "\n" ? "\n" : " ");
        i += 1;
      }
      prevWasIdentChar = false;
      continue;
    }
    const cpOpt = Str.codePointAt(i)(content);
    if (Option.isNone(cpOpt)) {
      i += 1;
      prevWasIdentChar = false;
      continue;
    }
    const cp = cpOpt.value;
    const step = cp > 0xffff ? 2 : 1;
    const chStr = String.fromCodePoint(cp);
    out.push(chStr);
    prevWasIdentChar = LEAN_IDENT_CHAR_RE.test(chStr);
    i += step;
  }
  return Arr.join(out, "");
};

const walkLeanDecls = (
  sanitized: string,
  classifyProof: (kw: string) => boolean,
  isNamespace: (kw: string) => boolean
): ReadonlyArray<LeanProofDecl> => {
  const scopes: Array<{
    readonly kind: "namespace" | "section";
    parts: Array<string>;
  }> = [];
  const currentNamespace = (): ReadonlyArray<string> =>
    Arr.flatMap(scopes, (s) => (s.kind === "namespace" ? s.parts : []));
  const popScope = (endParts: ReadonlyArray<string>): void => {
    if (endParts.length === 0) {
      scopes.pop();
      return;
    }
    let remaining = endParts.length;
    while (remaining > 0 && scopes.length > 0) {
      const top = scopes[scopes.length - 1];
      if (top === undefined) break;
      if (top.parts.length === 0) {
        scopes.pop();
        continue;
      }
      const matchLen = Math.min(remaining, top.parts.length);
      let ok = true;
      for (let k = 0; k < matchLen; k += 1) {
        if (
          top.parts[top.parts.length - 1 - k] !== endParts[remaining - 1 - k]
        ) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      top.parts = top.parts.slice(0, top.parts.length - matchLen);
      remaining -= matchLen;
      if (top.parts.length === 0) scopes.pop();
    }
  };
  const finalized: Array<LeanProofDecl> = [];
  let pending: {
    readonly qualifiedName: string;
    readonly bodyStart: number;
  } | null = null;
  let offset = 0;
  const totalLen = sanitized.length;
  while (offset <= totalLen) {
    const nlOpt = Str.indexOf("\n")(Str.slice(offset)(sanitized));
    const lineEnd = Option.isNone(nlOpt) ? totalLen : offset + nlOpt.value;
    const rawLine = Str.slice(offset, lineEnd)(sanitized);
    const isAtCol0 = rawLine.length > 0 && !/^\s/u.test(rawLine);
    const stripped = isAtCol0 ? stripLeanAttributesAndModifiers(rawLine) : "";
    const strippedStart = rawLine.length - stripped.length;
    const kwMatch = isAtCol0
      ? /^([A-Za-z_]+)(?![\p{L}\p{M}\p{N}_'!?.])/u.exec(stripped)
      : null;
    if (kwMatch !== null) {
      const kw = kwMatch[1] ?? "";
      const afterKwRaw = Str.slice(kw.length)(stripped);
      const afterKw = Str.trimStart(afterKwRaw);
      const nameStartInLine =
        strippedStart + kw.length + (afterKwRaw.length - afterKw.length);
      const isScope = kw === "namespace" || kw === "section" || kw === "end";
      const isProofDecl = classifyProof(kw);
      const isNonProofDecl = LEAN_NON_PROOF_DECL_KINDS.has(kw);
      if (isScope || isProofDecl || isNonProofDecl) {
        if (pending !== null) {
          const body = Str.slice(pending.bodyStart, offset)(sanitized);
          finalized.push({
            qualifiedName: pending.qualifiedName,
            hasProof: hasLeanProofBody(body),
            hasSorry: LEAN_SORRY_RE.test(body),
          });
          pending = null;
        }
        if (isNamespace(kw)) {
          const nameMatch = LEAN_QUALIFIED_NAME_RE.exec(afterKw);
          if (nameMatch !== null) {
            scopes.push({
              kind: "namespace",
              parts: [...Str.split(".")(nameMatch[1] ?? "")],
            });
          }
        } else if (kw === "section") {
          const nameMatch = LEAN_QUALIFIED_NAME_RE.exec(afterKw);
          scopes.push({
            kind: "section",
            parts:
              nameMatch === null ? [] : [...Str.split(".")(nameMatch[1] ?? "")],
          });
        } else if (kw === "end") {
          const nameMatch = LEAN_QUALIFIED_NAME_RE.exec(afterKw);
          popScope(
            nameMatch === null ? [] : [...Str.split(".")(nameMatch[1] ?? "")]
          );
        } else if (isProofDecl) {
          const nameMatch = LEAN_QUALIFIED_NAME_RE.exec(afterKw);
          if (nameMatch !== null) {
            const declName = nameMatch[1] ?? "";
            const qualifiedName = Arr.join(
              [...currentNamespace(), ...Str.split(".")(declName)],
              "."
            );
            pending = {
              qualifiedName,
              bodyStart: offset + nameStartInLine + declName.length,
            };
          }
        }
      }
    }
    if (Option.isNone(nlOpt)) break;
    offset = lineEnd + 1;
  }
  if (pending !== null) {
    const body = Str.slice(pending.bodyStart, totalLen)(sanitized);
    finalized.push({
      qualifiedName: pending.qualifiedName,
      hasProof: hasLeanProofBody(body),
      hasSorry: LEAN_SORRY_RE.test(body),
    });
  }
  return finalized;
};

export const leanParserOps = { stripLeanStep, walkLeanDecls };
