import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  LEAN_DECL_KEYWORDS,
  LEAN_MODIFIERS,
  leanParseOps,
  type LeanToken,
  parseLeanTypeAnnotation,
} from "./lean-parse.ts";
import { type ExtractionError, lexOps } from "./lex-common.ts";
import {
  type ExtractedBinding,
  MAX_CONFIG_PARITY_EXPRESSION_LENGTH,
  type ParityTableEntry,
} from "./schema.ts";
import { canonOps } from "./value-canon.ts";

const {
  parseLeanValue,
  readLeanDottedIdent,
  tokenizeLean,
  validateLeanScalarAgainstType,
} = leanParseOps;
const { extFail } = lexOps;
const { canonicalParityValue } = canonOps;

interface LeanMatch {
  readonly rhs: ReadonlyArray<LeanToken>;
  readonly typeTokens: ReadonlyArray<LeanToken> | undefined;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractLeanConst = (
  source: string,
  selector: string,
  ordered: boolean,
  hooks: {
    readonly isNestedBlockOpen: (src: string, i: number) => boolean;
    readonly isWhereStop: (rhsStop: LeanToken | undefined) => boolean;
    readonly checkAmbiguous: (
      matches: ReadonlyArray<LeanMatch>,
      selector: string
    ) => Result.Result<void, ExtractionError>;
  }
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (
    !/^[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*$/u.test(
      selector
    )
  )
    return extFail(
      "invalid-selector",
      `Invalid Lean constant selector: ${selector}`
    );
  const tokRes = tokenizeLean(source, hooks.isNestedBlockOpen);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopeStack: Array<{
    readonly kind: "namespace" | "section";
    readonly name: string | null;
  }> = [];
  const matches: Array<LeanMatch> = [];
  let braceDepth = 0;

  const isDeclStart = (idx: number): boolean => {
    const t = tokens[idx];
    if (t === undefined) return false;
    if (t.kind === "symbol" && t.text === "@[") return true;
    return t.kind === "ident" && LEAN_DECL_KEYWORDS.has(t.text);
  };

  let i = 0;
  while (i < tokens.length) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "symbol") {
      if (t.text === "{") braceDepth += 1;
      else if (t.text === "}" && braceDepth > 0) braceDepth -= 1;
      i += 1;
      continue;
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "namespace") {
      const nameRead = readLeanDottedIdent(tokens, i + 1);
      if (nameRead !== undefined) {
        const parts = Str.split(".")(nameRead[0]);
        for (const part of parts) {
          scopeStack.push({ kind: "namespace", name: part });
        }
        i = nameRead[1];
        continue;
      }
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "section") {
      const nextTok = tokens[i + 1];
      if (
        nextTok !== undefined &&
        nextTok.line === t.line &&
        nextTok.kind === "ident" &&
        !LEAN_DECL_KEYWORDS.has(nextTok.text)
      ) {
        const nameRead = readLeanDottedIdent(tokens, i + 1);
        if (nameRead !== undefined) {
          const parts = Str.split(".")(nameRead[0]);
          for (const part of parts) {
            scopeStack.push({ kind: "section", name: part });
          }
          i = nameRead[1];
          continue;
        }
      }
      scopeStack.push({ kind: "section", name: null });
      i += 1;
      continue;
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "end") {
      const nextTok = tokens[i + 1];
      if (
        nextTok !== undefined &&
        nextTok.line === t.line &&
        nextTok.kind === "ident" &&
        !LEAN_DECL_KEYWORDS.has(nextTok.text)
      ) {
        const nameRead = readLeanDottedIdent(tokens, i + 1);
        if (nameRead !== undefined) {
          const parts = Str.split(".")(nameRead[0]);
          if (scopeStack.length < parts.length)
            return extFail(
              "unparseable-expression",
              `Unmatched Lean 'end ${nameRead[0]}'`
            );
          for (let p = parts.length - 1; p >= 0; p -= 1) {
            const top = scopeStack[scopeStack.length - 1];
            const expectedPart = parts[p];
            if (top === undefined || top.name !== expectedPart)
              return extFail(
                "unparseable-expression",
                `Unmatched Lean 'end ${nameRead[0]}'`
              );
            scopeStack.pop();
          }
          i = nameRead[1];
          continue;
        }
      }
      if (scopeStack.length === 0)
        return extFail("unparseable-expression", "Unmatched Lean 'end'");
      scopeStack.pop();
      i += 1;
      continue;
    }
    if (t.kind === "ident" && (t.text === "def" || t.text === "abbrev")) {
      let prev = i - 1;
      while (
        prev >= 0 &&
        tokens[prev]?.kind === "ident" &&
        LEAN_MODIFIERS.has(tokens[prev]?.text ?? "")
      ) {
        prev -= 1;
      }
      const nameRead = readLeanDottedIdent(tokens, i + 1);
      if (nameRead === undefined) {
        i += 1;
        continue;
      }
      const [declName, afterName] = nameRead;
      const nsParts: Array<string> = [];
      for (const frame of scopeStack) {
        if (frame.kind === "namespace" && frame.name !== null)
          nsParts.push(frame.name);
      }
      const fullName =
        nsParts.length > 0 ? `${Arr.join(nsParts, ".")}.${declName}` : declName;
      if (fullName !== selector) {
        i = afterName;
        continue;
      }
      let j = afterName;
      let hasParamBinders = false;
      let colonIdx = -1;
      let pDepth = 0;
      let assignIdx = -1;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur === undefined) break;
        if (pDepth === 0) {
          if (cur.kind === "symbol" && cur.text === ":=") {
            assignIdx = j;
            break;
          }
          if (cur.kind === "symbol" && cur.text === ":" && colonIdx < 0) {
            colonIdx = j;
            j += 1;
            continue;
          }
          if (
            colonIdx < 0 &&
            (cur.kind === "ident" ||
              (cur.kind === "symbol" &&
                (cur.text === "(" || cur.text === "{" || cur.text === "[")))
          ) {
            hasParamBinders = true;
          }
          if (cur.kind === "symbol" && cur.text === ";") break;
          if (isDeclStart(j) && j > afterName) break;
        }
        if (
          cur.kind === "symbol" &&
          (cur.text === "(" || cur.text === "{" || cur.text === "[")
        )
          pDepth += 1;
        else if (
          cur.kind === "symbol" &&
          (cur.text === ")" || cur.text === "}" || cur.text === "]") &&
          pDepth > 0
        )
          pDepth -= 1;
        j += 1;
      }
      if (hasParamBinders)
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} takes parameters and is not a constant`
        );
      if (assignIdx < 0)
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} has no ':=' value`
        );
      let k = assignIdx + 1;
      let rDepth = 0;
      while (k < tokens.length) {
        const cur = tokens[k];
        if (cur === undefined) break;
        if (rDepth === 0) {
          if (cur.kind === "symbol" && cur.text === ";") break;
          if (isDeclStart(k)) break;
        }
        if (
          cur.kind === "symbol" &&
          (cur.text === "(" || cur.text === "{" || cur.text === "[")
        )
          rDepth += 1;
        else if (
          cur.kind === "symbol" &&
          (cur.text === ")" || cur.text === "}" || cur.text === "]") &&
          rDepth > 0
        )
          rDepth -= 1;
        k += 1;
      }
      const rhsStop = tokens[k];
      if (hooks.isWhereStop(rhsStop))
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} has a 'where' clause and is not a simple constant`
        );
      matches.push({
        rhs: tokens.slice(assignIdx + 1, k),
        typeTokens:
          colonIdx >= 0 ? tokens.slice(colonIdx + 1, assignIdx) : undefined,
        fullName,
        tokenIndex: i,
      });
      i = k;
      continue;
    }
    i += 1;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Lean constant not found: ${selector}`);
  const ambErr = hooks.checkAmbiguous(matches, selector);
  if (Result.isFailure(ambErr)) return Result.fail(ambErr.failure);
  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Lean constant not found: ${selector}`);
  if (firstMatch.rhs.length > MAX_CONFIG_PARITY_EXPRESSION_LENGTH)
    return extFail(
      "unparseable-expression",
      `Lean expression too long: ${selector}`
    );
  const resolvedDeclId = `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`;
  const parsedValRes = parseLeanValue(firstMatch.rhs, ordered);
  if (Result.isFailure(parsedValRes)) return Result.fail(parsedValRes.failure);
  if (firstMatch.typeTokens === undefined)
    return Result.succeed({ value: parsedValRes.success, resolvedDeclId });
  const typeRes = parseLeanTypeAnnotation(firstMatch.typeTokens);
  if (Result.isFailure(typeRes)) return Result.fail(typeRes.failure);
  const value = parsedValRes.success;
  if (typeRes.success.kind === "scalar") {
    if (value.kind === "table" || value.kind === "enum")
      return extFail(
        "unparseable-expression",
        `Lean value of kind '${value.kind}' does not match declared type ${typeRes.success.name}`
      );
    const scalarRes = validateLeanScalarAgainstType(
      value,
      typeRes.success.name
    );
    if (Result.isFailure(scalarRes)) return Result.fail(scalarRes.failure);
    return Result.succeed({ value: scalarRes.success, resolvedDeclId });
  }
  if (value.kind !== "table")
    return extFail(
      "unparseable-expression",
      `Lean value of kind '${value.kind}' does not match declared list table type`
    );
  const validatedEntries: Array<ParityTableEntry> = [];
  for (const entry of value.entries) {
    const vRes = validateLeanScalarAgainstType(
      entry.value,
      typeRes.success.valueType
    );
    if (Result.isFailure(vRes)) return Result.fail(vRes.failure);
    validatedEntries.push({ key: entry.key, value: vRes.success });
  }
  return Result.succeed({
    value: canonicalParityValue(
      { kind: "table", entries: validatedEntries },
      ordered
    ),
    resolvedDeclId,
  });
};

export const leanOps = {
  extractLeanConst,
};
