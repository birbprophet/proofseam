import * as Arr from "effect/Array";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SpockContractClauseKind } from "../schema.ts";

export interface SpockToken {
  readonly kind: "ident" | "number" | "string" | "op";
  readonly text: string;
}

interface SpockContractClause {
  readonly kind: SpockContractClauseKind;
  readonly actionName: string | null;
  readonly exprText: string;
  readonly tokens: ReadonlyArray<SpockToken>;
}

interface SpockActionDecl {
  readonly name: string;
  readonly params: ReadonlyArray<string>;
  readonly clauses: ReadonlyArray<SpockContractClause>;
}

interface ParsedSpockSpec {
  readonly models: ReadonlySet<string>;
  readonly structFields: ReadonlySet<string>;
  readonly actions: ReadonlyMap<string, SpockActionDecl>;
  readonly allClauses: ReadonlyArray<SpockContractClause>;
}

export const tokenizeSpock = (
  source: string
): R.Result<ReadonlyArray<SpockToken>, string> => {
  const tokens: Array<SpockToken> = [];
  const len = source.length;
  let i = 0;
  while (i < len) {
    const ch = source[i] ?? "";
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      let closed = false;
      while (i + 1 < len) {
        if (source[i] === "*" && source[i + 1] === "/") {
          i += 2;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return R.fail("Unterminated block comment in Spock spec");
      continue;
    }
    if (ch === '"') {
      i += 1;
      let val = "";
      let closed = false;
      while (i < len) {
        const c = source[i] ?? "";
        if (c === "\\") {
          const next = source[i + 1];
          if (next === undefined) break;
          val += next;
          i += 2;
          continue;
        }
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        val += c;
        i += 1;
      }
      if (!closed) return R.fail("Unterminated string literal in Spock spec");
      tokens.push({ kind: "string", text: val });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      let end = i + 1;
      while (end < len && /[0-9_]/u.test(source[end] ?? "")) end += 1;
      tokens.push({
        kind: "number",
        text: Str.replaceAll("_", "")(Str.slice(i, end)(source)),
      });
      i = end;
      continue;
    }
    if (/[A-Za-z_]/u.test(ch)) {
      let end = i + 1;
      while (end < len && /[A-Za-z0-9_]/u.test(source[end] ?? "")) end += 1;
      tokens.push({ kind: "ident", text: Str.slice(i, end)(source) });
      i = end;
      continue;
    }
    const three = Str.slice(i, i + 3)(source);
    if (three === "==>") {
      tokens.push({ kind: "op", text: three });
      i += 3;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (
      two === "==" ||
      two === "!=" ||
      two === "<=" ||
      two === ">=" ||
      two === "&&" ||
      two === "||" ||
      two === "::" ||
      two === "->" ||
      two === ".."
    ) {
      tokens.push({ kind: "op", text: two });
      i += 2;
      continue;
    }
    tokens.push({ kind: "op", text: ch });
    i += 1;
  }
  return R.succeed(tokens);
};

const clauseKindOf = (
  tok: SpockToken | undefined
): SpockContractClauseKind | undefined => {
  if (tok?.kind !== "ident") return undefined;
  if (
    tok.text === "requires" ||
    tok.text === "ensures" ||
    tok.text === "guarantees"
  )
    return tok.text;
  return undefined;
};

const skipBalanced = (
  tokens: ReadonlyArray<SpockToken>,
  start: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  for (let i = start; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind === "op" && t.text === open) depth += 1;
    else if (t?.kind === "op" && t.text === close) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const parseActionParams = (
  paramTokens: ReadonlyArray<SpockToken>
): ReadonlyArray<string> => {
  const params: Array<string> = [];
  let i = 0;
  while (i < paramTokens.length) {
    const tok = paramTokens[i];
    if (tok?.kind === "ident") {
      if (tok.text !== "self") params.push(tok.text);
      while (
        i < paramTokens.length &&
        !(paramTokens[i]?.kind === "op" && paramTokens[i]?.text === ",")
      )
        i += 1;
    }
    i += 1;
  }
  return params;
};

export const parseSpockSpec = (
  source: string
): R.Result<ParsedSpockSpec, string> => {
  const tokRes = tokenizeSpock(source);
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure);
  const tokens = tokRes.success;
  if (tokens.length === 0) return R.fail("Spock spec is empty");
  const models = new Set<string>();
  const structFields = new Set<string>();
  const actions = new Map<string, SpockActionDecl>();
  const allClauses: Array<SpockContractClause> = [];

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    if (t.text === "model") {
      const nameTok = tokens[i + 1];
      if (nameTok?.kind === "ident") models.add(nameTok.text);
      continue;
    }
    if (t.text === "struct") {
      const openIdx = i + 2;
      const openTok = tokens[openIdx];
      if (openTok?.kind === "op" && openTok.text === "{") {
        const closeIdx = skipBalanced(tokens, openIdx, "{", "}");
        if (closeIdx < 0) return R.fail("Unterminated struct in Spock spec");
        let j = openIdx + 1;
        while (j < closeIdx) {
          const fName = tokens[j];
          const colon = tokens[j + 1];
          if (
            fName?.kind === "ident" &&
            colon?.kind === "op" &&
            colon.text === ":"
          ) {
            structFields.add(fName.text);
            while (
              j < closeIdx &&
              !(tokens[j]?.kind === "op" && tokens[j]?.text === ",")
            )
              j += 1;
          }
          j += 1;
        }
        i = closeIdx;
      }
      continue;
    }
    if (t.text === "action") {
      const nameTok = tokens[i + 1];
      const openParen = tokens[i + 2];
      if (
        nameTok?.kind !== "ident" ||
        openParen?.kind !== "op" ||
        openParen.text !== "("
      )
        continue;
      const closeParen = skipBalanced(tokens, i + 2, "(", ")");
      if (closeParen < 0)
        return R.fail(`Unterminated params in action ${nameTok.text}`);
      const params = parseActionParams(tokens.slice(i + 3, closeParen));
      let j = closeParen + 1;
      if (tokens[j]?.kind === "op" && tokens[j]?.text === "->") {
        j += 1;
        while (
          j < tokens.length &&
          clauseKindOf(tokens[j]) === undefined &&
          !(tokens[j]?.kind === "op" && tokens[j]?.text === "{")
        )
          j += 1;
      }
      const actionClauses: Array<SpockContractClause> = [];
      for (
        let clauseKind = clauseKindOf(tokens[j]);
        j < tokens.length && clauseKind !== undefined;
        clauseKind = clauseKindOf(tokens[j])
      ) {
        j += 1;
        const start = j;
        let pDepth = 0;
        let bDepth = 0;
        while (j < tokens.length) {
          const cur = tokens[j];
          if (cur?.kind === "op" && cur.text === "(") pDepth += 1;
          else if (cur?.kind === "op" && cur.text === ")" && pDepth > 0)
            pDepth -= 1;
          else if (cur?.kind === "op" && cur.text === "{") {
            if (pDepth === 0 && bDepth === 0) break;
            bDepth += 1;
          } else if (cur?.kind === "op" && cur.text === "}" && bDepth > 0)
            bDepth -= 1;
          else if (
            pDepth === 0 &&
            bDepth === 0 &&
            clauseKindOf(cur) !== undefined
          )
            break;
          j += 1;
        }
        const clauseTokens = tokens.slice(start, j);
        const clause: SpockContractClause = {
          kind: clauseKind,
          actionName: nameTok.text,
          exprText: Arr.join(
            Arr.map(clauseTokens, (ct) => ct.text),
            " "
          ),
          tokens: clauseTokens,
        };
        actionClauses.push(clause);
        allClauses.push(clause);
      }
      actions.set(nameTok.text, {
        name: nameTok.text,
        params,
        clauses: actionClauses,
      });
      if (tokens[j]?.kind === "op" && tokens[j]?.text === "{") {
        const closeBody = skipBalanced(tokens, j, "{", "}");
        if (closeBody < 0)
          return R.fail(`Unterminated body in action ${nameTok.text}`);
        i = closeBody;
      }
      continue;
    }
    if (t.text === "guarantees") {
      const start = i + 1;
      let j = start;
      let pDepth = 0;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur?.kind === "op" && cur.text === "(") pDepth += 1;
        else if (cur?.kind === "op" && cur.text === ")" && pDepth > 0)
          pDepth -= 1;
        else if (
          pDepth === 0 &&
          cur?.kind === "op" &&
          (cur.text === ";" || cur.text === "}")
        )
          break;
        j += 1;
      }
      const clauseTokens = tokens.slice(start, j);
      allClauses.push({
        kind: "guarantees",
        actionName: null,
        exprText: Arr.join(
          Arr.map(clauseTokens, (ct) => ct.text),
          " "
        ),
        tokens: clauseTokens,
      });
      i = j;
    }
  }
  return R.succeed({ models, structFields, actions, allClauses });
};

export const isTrivialContract = (
  tokens: ReadonlyArray<SpockToken>
): boolean => {
  let lo = 0;
  let hi = tokens.length;
  while (
    hi - lo >= 2 &&
    tokens[lo]?.kind === "op" &&
    tokens[lo]?.text === "(" &&
    tokens[hi - 1]?.kind === "op" &&
    tokens[hi - 1]?.text === ")"
  ) {
    lo += 1;
    hi -= 1;
  }
  return (
    hi - lo === 1 && tokens[lo]?.kind === "ident" && tokens[lo]?.text === "true"
  );
};
