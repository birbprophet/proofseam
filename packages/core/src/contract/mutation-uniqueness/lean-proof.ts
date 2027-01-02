import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { digestOf, type Sha256Digest } from "../text.ts";
import type { ClassifiedProofScope } from "./schema.ts";

interface LeanToken {
  readonly kind: "ident" | "punct" | "number" | "string";
  readonly text: string;
}

const SINGLETON_TYPES: ReadonlySet<string> = new Set([
  "Unit",
  "PUnit",
  "Empty",
  "PEmpty",
]);

const PROP_HINT_OPS: ReadonlySet<string> = new Set([
  "=",
  "≠",
  "!=",
  "<",
  "≤",
  "<=",
  ">",
  "≥",
  ">=",
  "→",
  "->",
  "↔",
  "<->",
  "∧",
  "/\\",
  "∨",
  "\\/",
  "¬",
  "Not",
  "Prop",
  "True",
  "False",
  "Eq",
  "Iff",
  "And",
  "Or",
  "LE",
  "LT",
]);

const ESCAPE_TOKENS: ReadonlySet<string> = new Set([
  "sorry",
  "admit",
  "sorryAx",
  "native_decide",
  "unsafe",
  "implemented_by",
]);

const TOP_LEVEL_DECL_KEYWORDS: ReadonlySet<string> = new Set([
  "theorem",
  "lemma",
  "def",
  "abbrev",
  "structure",
  "inductive",
  "class",
  "instance",
  "axiom",
  "opaque",
  "constant",
  "end",
  "namespace",
  "section",
  "import",
  "open",
  "variable",
  "universe",
  "set_option",
  "attribute",
  "deriving",
  "#check",
  "#eval",
  "#print",
]);

const isIdentStart = (ch: string): boolean =>
  ch !== "λ" && ch !== "Π" && ch !== "Σ" && /[\p{L}_]/u.test(ch);

const isIdentCont = (ch: string): boolean =>
  /[\p{L}\p{M}\p{N}_'!?′″‴\u208A-\u208E\u207A-\u207E]/u.test(ch);

const charAt = (src: string, idx: number): string =>
  Option.getOrElse(Str.charAt(idx)(src), () => "");

const codePointCharAt = (src: string, idx: number): string => {
  const cp = Option.getOrUndefined(Str.codePointAt(idx)(src));
  return cp === undefined ? "" : String.fromCodePoint(cp);
};

const readIdentSegment = (src: string, start: number): number => {
  const n = src.length;
  const ch = codePointCharAt(src, start);
  if (ch === "«") {
    let j = start + 1;
    while (j < n && charAt(src, j) !== "»") j += 1;
    if (j >= n || j === start + 1) return -1;
    return j + 1;
  }
  if (!isIdentStart(ch)) return start;
  let j = start + ch.length;
  while (j < n) {
    const c = codePointCharAt(src, j);
    if (c === "!" && charAt(src, j + 1) === "=") break;
    if (!isIdentCont(c)) break;
    j += c.length;
  }
  return j;
};

export const tokenizeLean = (
  src: string
): { readonly tokens: ReadonlyArray<LeanToken>; readonly ok: boolean } => {
  const tokens: Array<LeanToken> = [];
  let i = 0;
  const n = src.length;
  while (i < n) {
    const ch = codePointCharAt(src, i);
    if (/\s/u.test(ch)) {
      i += ch.length;
      continue;
    }
    if (ch === "-" && charAt(src, i + 1) === "-") {
      i += 2;
      while (i < n && charAt(src, i) !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && charAt(src, i + 1) === "-") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (charAt(src, i) === "/" && charAt(src, i + 1) === "-") {
          depth += 1;
          i += 2;
        } else if (charAt(src, i) === "-" && charAt(src, i + 1) === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return { tokens, ok: false };
      continue;
    }
    if (ch === '"') {
      const start = i;
      i += 1;
      let closed = false;
      while (i < n) {
        const c = charAt(src, i);
        if (c === "\\") {
          i += 2;
          continue;
        }
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return { tokens, ok: false };
      tokens.push({ kind: "string", text: Str.slice(start, i)(src) });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      const start = i;
      while (i < n && /[0-9a-zA-Z_.]/u.test(charAt(src, i))) i += 1;
      tokens.push({ kind: "number", text: Str.slice(start, i)(src) });
      continue;
    }
    if (ch === "∀" || ch === "∃") {
      tokens.push({ kind: "ident", text: ch });
      i += ch.length;
      continue;
    }
    if (ch === "#" && /[a-z]/u.test(charAt(src, i + 1))) {
      const start = i;
      i += 1;
      while (i < n) {
        const c = codePointCharAt(src, i);
        if (!isIdentCont(c)) break;
        i += c.length;
      }
      tokens.push({ kind: "ident", text: Str.slice(start, i)(src) });
      continue;
    }
    if (ch === "«" || isIdentStart(ch)) {
      const start = i;
      let end = readIdentSegment(src, i);
      if (end < 0) return { tokens, ok: false };
      while (end < n && charAt(src, end) === ".") {
        const nextIdx = end + 1;
        if (nextIdx >= n) break;
        const nextCh = codePointCharAt(src, nextIdx);
        if (nextCh === "«" || isIdentStart(nextCh)) {
          const segEnd = readIdentSegment(src, nextIdx);
          if (segEnd < 0) return { tokens, ok: false };
          end = segEnd;
          continue;
        }
        break;
      }
      tokens.push({ kind: "ident", text: Str.slice(start, end)(src) });
      i = end;
      continue;
    }
    const two = Str.slice(i, i + 2)(src);
    const three = Str.slice(i, i + 3)(src);
    if (three === "<->") {
      tokens.push({ kind: "punct", text: three });
      i += 3;
      continue;
    }
    if (
      two === ":=" ||
      two === "->" ||
      two === "<=" ||
      two === ">=" ||
      two === "!=" ||
      two === "/\\" ||
      two === "\\/" ||
      two === "{{" ||
      two === "}}"
    ) {
      tokens.push({ kind: "punct", text: two });
      i += 2;
      continue;
    }
    tokens.push({ kind: "punct", text: ch });
    i += ch.length;
  }
  return { tokens, ok: true };
};

const matchClose = (
  tokens: ReadonlyArray<LeanToken>,
  openIdx: number,
  openText: string,
  closeText: string
): number => {
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i]?.text;
    if (t === openText) depth += 1;
    else if (t === closeText) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

interface ParsedBinder {
  readonly names: ReadonlyArray<string>;
  readonly typeTokens: ReadonlyArray<LeanToken>;
  readonly isInstance: boolean;
}

const isPropOrHypothesisType = (
  typeTokens: ReadonlyArray<LeanToken>
): boolean => {
  if (typeTokens.length === 0) return false;
  if (Arr.some(typeTokens, (t) => PROP_HINT_OPS.has(t.text))) return true;
  return false;
};

const isSingletonType = (typeTokens: ReadonlyArray<LeanToken>): boolean => {
  const first = typeTokens[0]?.text;
  if (first === undefined) return false;
  if (typeTokens.length === 1 && SINGLETON_TYPES.has(first)) return true;
  if (
    first === "Fin" &&
    typeTokens.length === 2 &&
    (typeTokens[1]?.text === "0" || typeTokens[1]?.text === "1")
  )
    return true;
  return false;
};

const isExFalsoHypothesis = (typeTokens: ReadonlyArray<LeanToken>): boolean =>
  typeTokens.length === 1 && typeTokens[0]?.text === "False";

const parseBracketedBinder = (
  inner: ReadonlyArray<LeanToken>,
  isInstance: boolean
): ParsedBinder | undefined => {
  if (inner.length === 0) return undefined;
  let colonIdx = -1;
  let depth = 0;
  for (let i = 0; i < inner.length; i += 1) {
    const t = inner[i]?.text ?? "";
    if (t === "(" || t === "{" || t === "[" || t === "{{" || t === "⦃")
      depth += 1;
    else if (t === ")" || t === "}" || t === "]" || t === "}}" || t === "⦄")
      depth -= 1;
    else if (t === ":" && depth === 0) {
      colonIdx = i;
      break;
    }
  }
  if (colonIdx <= 0) {
    if (isInstance) return { names: [], typeTokens: inner, isInstance: true };
    const names = Arr.filter(
      inner,
      (t) => t.kind === "ident" && t.text !== "_"
    );
    return {
      names: Arr.map(names, (t) => t.text),
      typeTokens: [],
      isInstance: false,
    };
  }
  const lhs = inner.slice(0, colonIdx);
  const rhs = inner.slice(colonIdx + 1);
  if (rhs.length === 0) return undefined;
  const names: Array<string> = [];
  for (const tok of lhs) {
    if (tok.kind !== "ident") return undefined;
    names.push(tok.text);
  }
  return { names, typeTokens: rhs, isInstance };
};

const closingBracket = (tk: string): string => {
  switch (tk) {
    case "(":
      return ")";
    case "{":
      return "}";
    case "[":
      return "]";
    case "{{":
      return "}}";
    default:
      return "⦄";
  }
};

const parseForallPrefix = (
  typeTokens: ReadonlyArray<LeanToken>
): {
  readonly binders: ReadonlyArray<ParsedBinder>;
  readonly bodyTokens: ReadonlyArray<LeanToken>;
} => {
  const binders: Array<ParsedBinder> = [];
  let i = 0;
  while (i < typeTokens.length) {
    const cur = typeTokens[i]?.text;
    if (cur !== "∀" && cur !== "forall") break;
    i += 1;
    let commaIdx = -1;
    let depth = 0;
    for (let j = i; j < typeTokens.length; j += 1) {
      const t = typeTokens[j]?.text ?? "";
      if (t === "(" || t === "{" || t === "[" || t === "{{" || t === "⦃")
        depth += 1;
      else if (t === ")" || t === "}" || t === "]" || t === "}}" || t === "⦄")
        depth -= 1;
      else if (t === "," && depth === 0) {
        commaIdx = j;
        break;
      }
    }
    if (commaIdx < 0) break;
    const seg = typeTokens.slice(i, commaIdx);
    let k = 0;
    while (k < seg.length) {
      const tk = seg[k]?.text ?? "";
      if (tk === "(" || tk === "{" || tk === "[" || tk === "{{" || tk === "⦃") {
        const end = matchClose(seg, k, tk, closingBracket(tk));
        if (end < 0) break;
        const parsed = parseBracketedBinder(seg.slice(k + 1, end), tk === "[");
        if (parsed !== undefined) binders.push(parsed);
        k = end + 1;
      } else {
        const parsed = parseBracketedBinder(seg.slice(k), false);
        if (parsed !== undefined) binders.push(parsed);
        break;
      }
    }
    i = commaIdx + 1;
  }
  return { binders, bodyTokens: typeTokens.slice(i) };
};

const stripOuterParensTokens = (
  tokens: ReadonlyArray<LeanToken>
): ReadonlyArray<LeanToken> => {
  let cur = tokens;
  while (
    cur.length >= 2 &&
    cur[0]?.text === "(" &&
    matchClose(cur, 0, "(", ")") === cur.length - 1
  ) {
    cur = cur.slice(1, -1);
  }
  return cur;
};

const isSyntacticallyVacuousBody = (
  bodyTokens: ReadonlyArray<LeanToken>
): boolean => {
  const core = stripOuterParensTokens(bodyTokens);
  if (core.length === 0) return true;
  if (core.length === 1 && core[0]?.text === "True") return true;
  let depth = 0;
  let arrowIdx = -1;
  let eqIdx = -1;
  for (let i = 0; i < core.length; i += 1) {
    const t = core[i]?.text ?? "";
    if (t === "(" || t === "{" || t === "[") depth += 1;
    else if (t === ")" || t === "}" || t === "]") depth -= 1;
    else if (depth === 0) {
      if ((t === "→" || t === "->") && arrowIdx < 0) arrowIdx = i;
      if (t === "=" && eqIdx < 0) eqIdx = i;
    }
  }
  if (arrowIdx > 0) {
    const ant = stripOuterParensTokens(core.slice(0, arrowIdx));
    if (ant.length === 1 && ant[0]?.text === "False") return true;
    const cons = core.slice(arrowIdx + 1);
    if (isSyntacticallyVacuousBody(cons)) return true;
  }
  if (eqIdx > 0 && eqIdx < core.length - 1) {
    const lhs = Arr.map(
      stripOuterParensTokens(core.slice(0, eqIdx)),
      (t) => t.text
    );
    const rhs = Arr.map(
      stripOuterParensTokens(core.slice(eqIdx + 1)),
      (t) => t.text
    );
    if (
      lhs.length > 0 &&
      lhs.length === rhs.length &&
      Arr.every(lhs, (t, idx) => rhs[idx] === t)
    )
      return true;
  }
  return false;
};

export interface LeanTheoremAnalysis {
  readonly status: "ok" | "missing" | "unparseable" | "mismatch";
  readonly scope: ClassifiedProofScope;
  readonly universalBinders: ReadonlyArray<string>;
  readonly unusedBinders: ReadonlyArray<string>;
  readonly reason?: string;
  readonly digest: Sha256Digest | null;
}

interface ExtractedLeanDecl {
  readonly analysis: LeanTheoremAnalysis;
  readonly declKind?: string;
  readonly declName?: string;
  readonly headerTokens?: ReadonlyArray<LeanToken>;
  readonly typeTokens?: ReadonlyArray<LeanToken>;
  readonly assignToken?: string;
  readonly proofTokens?: ReadonlyArray<LeanToken>;
}

const analyzeDeclTokens = (
  headerBinders: ReadonlyArray<ParsedBinder>,
  typeTokens: ReadonlyArray<LeanToken>,
  proofTokens: ReadonlyArray<LeanToken>,
  theoremName: string
): LeanTheoremAnalysis => {
  if (typeTokens.length === 0) {
    return {
      status: "unparseable",
      scope: "vacuous",
      universalBinders: [],
      unusedBinders: [],
      reason: `Theorem ${theoremName} has an empty type signature`,
      digest: null,
    };
  }
  const digest = digestOf("lean-theorem-claim/1", [
    theoremName,
    Arr.join(
      Arr.map(typeTokens, (t) => t.text),
      " "
    ),
    Arr.join(
      Arr.map(proofTokens, (t) => t.text),
      " "
    ),
  ]);
  for (const tok of [...typeTokens, ...proofTokens]) {
    if (ESCAPE_TOKENS.has(tok.text)) {
      return {
        status: "ok",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Theorem ${theoremName} uses forbidden escape token ${tok.text}`,
        digest,
      };
    }
  }
  const { binders: forallBinders, bodyTokens } = parseForallPrefix(typeTokens);
  const allBinders = [...headerBinders, ...forallBinders];

  for (const b of allBinders) {
    if (isExFalsoHypothesis(b.typeTokens)) {
      return {
        status: "ok",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Theorem ${theoremName} assumes False hypothesis`,
        digest,
      };
    }
  }

  if (isSyntacticallyVacuousBody(bodyTokens)) {
    return {
      status: "ok",
      scope: "vacuous",
      universalBinders: [],
      unusedBinders: [],
      reason: `Theorem ${theoremName} has a vacuous or syntactically reflexive conclusion`,
      digest,
    };
  }

  const bodyIdents = new Set<string>();
  for (const tok of bodyTokens) {
    if (tok.kind === "ident") {
      bodyIdents.add(tok.text);
      bodyIdents.add(Str.split(".")(tok.text)[0]);
    }
  }

  const universalBinders: Array<string> = [];
  const unusedBinders: Array<string> = [];

  for (const b of allBinders) {
    if (b.isInstance) continue;
    if (isPropOrHypothesisType(b.typeTokens)) continue;
    if (isSingletonType(b.typeTokens)) {
      for (const name of b.names) {
        if (name !== "_") unusedBinders.push(name);
      }
      continue;
    }
    for (const name of b.names) {
      if (name === "_") {
        unusedBinders.push("_");
        continue;
      }
      if (bodyIdents.has(name)) {
        universalBinders.push(name);
      } else {
        unusedBinders.push(name);
      }
    }
  }

  if (universalBinders.length > 0) {
    return {
      status: "ok",
      scope: "universal",
      universalBinders,
      unusedBinders,
      digest,
    };
  }

  if (unusedBinders.length > 0) {
    return {
      status: "ok",
      scope: "vacuous",
      universalBinders: [],
      unusedBinders,
      reason: `Theorem ${theoremName} declares only unused or singleton binders (${Arr.join(unusedBinders, ", ")})`,
      digest,
    };
  }

  return {
    status: "ok",
    scope: "ground-example",
    universalBinders: [],
    unusedBinders: [],
    digest,
  };
};

const tokensEqual = (
  left: ReadonlyArray<string>,
  right: ReadonlyArray<string>
): boolean =>
  left.length === right.length && Arr.every(left, (t, idx) => right[idx] === t);

const NON_SCOPE_NAME_KEYWORDS: ReadonlySet<string> = new Set([
  ...TOP_LEVEL_DECL_KEYWORDS,
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
  "scoped",
  "local",
  "mutual",
  "where",
  "by",
  "with",
  "in",
  "at",
  "match",
  "fun",
  "let",
  "have",
  "show",
  "do",
  "if",
  "then",
  "else",
  "forall",
  "∀",
  "∃",
]);

type ScopeFrame =
  | { readonly kind: "namespace"; readonly parts: ReadonlyArray<string> }
  | { readonly kind: "section"; readonly parts: ReadonlyArray<string> }
  | { readonly kind: "mutual" };

const isScopeNameToken = (tok: LeanToken | undefined): tok is LeanToken =>
  tok !== undefined &&
  tok.kind === "ident" &&
  !NON_SCOPE_NAME_KEYWORDS.has(tok.text);

const splitScopeParts = (name: string): ReadonlyArray<string> | undefined => {
  const parts: Array<string> = [];
  let start = 0;
  let inGuillemet = false;
  for (let i = 0; i < name.length; i += 1) {
    const ch = charAt(name, i);
    if (ch === "«") {
      if (inGuillemet) return undefined;
      inGuillemet = true;
    } else if (ch === "»") {
      if (!inGuillemet) return undefined;
      inGuillemet = false;
    } else if (ch === "." && !inGuillemet) {
      if (i === start) return undefined;
      parts.push(Str.slice(start, i)(name));
      start = i + 1;
    }
  }
  if (inGuillemet || start >= name.length) return undefined;
  parts.push(Str.slice(start)(name));
  return parts.length === 0 ? undefined : parts;
};

const closeNamedScope = (
  stack: Array<ScopeFrame>,
  parts: ReadonlyArray<string>
): boolean => {
  for (let idx = parts.length - 1; idx >= 0; idx -= 1) {
    const expected = parts[idx];
    const top = stack.at(-1);
    if (
      top === undefined ||
      top.kind === "mutual" ||
      top.parts.length === 0 ||
      top.parts.at(-1) !== expected
    ) {
      return false;
    }
    if (top.parts.length === 1) {
      stack.pop();
    } else {
      stack[stack.length - 1] = {
        kind: top.kind,
        parts: top.parts.slice(0, -1),
      };
    }
  }
  return true;
};

const activeNamespaceParts = (
  stack: ReadonlyArray<ScopeFrame>
): ReadonlyArray<string> => {
  const parts: Array<string> = [];
  for (const frame of stack) {
    if (frame.kind === "namespace") {
      for (const part of frame.parts) parts.push(part);
    }
  }
  return parts;
};

const resolveQualifiedDeclName = (
  stack: ReadonlyArray<ScopeFrame>,
  declName: string
): string => {
  if (Str.startsWith("_root_.")(declName)) {
    return Str.slice(7)(declName);
  }
  const nsParts = activeNamespaceParts(stack);
  if (nsParts.length === 0) return declName;
  return `${Arr.join(nsParts, ".")}.${declName}`;
};

const normalizeTargetName = (theoremName: string): string =>
  Str.startsWith("_root_.")(theoremName)
    ? Str.slice(7)(theoremName)
    : theoremName;

const unparseableScope = (
  theoremName: string,
  detail: string
): ExtractedLeanDecl => ({
  analysis: {
    status: "unparseable",
    scope: "vacuous",
    universalBinders: [],
    unusedBinders: [],
    reason: `Invalid Lean namespace scope while resolving ${theoremName}: ${detail}`,
    digest: null,
  },
});

const extractFromTokens = (
  tokens: ReadonlyArray<LeanToken>,
  theoremName: string
): ExtractedLeanDecl => {
  const targetName = normalizeTargetName(theoremName);
  const scopeStack: Array<ScopeFrame> = [];
  let scanDepth = 0;
  let foundIdx = -1;
  let foundKind = "";
  let foundName = "";
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === undefined) continue;
    const kw = tok.text;
    if (kw === "(" || kw === "{" || kw === "[" || kw === "{{" || kw === "⦃") {
      scanDepth += 1;
      continue;
    }
    if (kw === ")" || kw === "}" || kw === "]" || kw === "}}" || kw === "⦄") {
      if (scanDepth > 0) scanDepth -= 1;
      continue;
    }
    if (scanDepth !== 0 || tok.kind !== "ident") continue;

    if (kw === "namespace") {
      const next = tokens[i + 1];
      if (!isScopeNameToken(next)) {
        return unparseableScope(theoremName, "missing namespace identifier");
      }
      const parts = splitScopeParts(next.text);
      if (parts === undefined) {
        return unparseableScope(
          theoremName,
          `malformed namespace ${next.text}`
        );
      }
      scopeStack.push({ kind: "namespace", parts });
      i += 1;
      continue;
    }
    if (kw === "section") {
      const next = tokens[i + 1];
      if (isScopeNameToken(next)) {
        const parts = splitScopeParts(next.text);
        if (parts === undefined) {
          return unparseableScope(
            theoremName,
            `malformed section ${next.text}`
          );
        }
        scopeStack.push({ kind: "section", parts });
        i += 1;
      } else {
        scopeStack.push({ kind: "section", parts: [] });
      }
      continue;
    }
    if (kw === "mutual") {
      scopeStack.push({ kind: "mutual" });
      continue;
    }
    if (kw === "end") {
      const next = tokens[i + 1];
      if (isScopeNameToken(next)) {
        const parts = splitScopeParts(next.text);
        if (parts === undefined || !closeNamedScope(scopeStack, parts)) {
          return unparseableScope(theoremName, `mismatched end ${next.text}`);
        }
        i += 1;
      } else {
        if (scopeStack.length === 0) {
          return unparseableScope(theoremName, "unmatched anonymous end");
        }
        scopeStack.pop();
      }
      continue;
    }

    const next = tokens[i + 1];
    if (
      (kw === "theorem" || kw === "lemma" || kw === "axiom") &&
      next !== undefined &&
      next.kind === "ident"
    ) {
      const qualifiedName = resolveQualifiedDeclName(scopeStack, next.text);
      if (qualifiedName === targetName) {
        foundIdx = i;
        foundKind = kw;
        foundName = next.text;
        break;
      }
    }
  }
  if (foundIdx < 0) {
    return {
      analysis: {
        status: "missing",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Theorem ${theoremName} not found in Lean source`,
        digest: null,
      },
    };
  }
  if (foundKind === "axiom") {
    return {
      analysis: {
        status: "ok",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Declaration ${theoremName} is an axiom, not a proved theorem`,
        digest: digestOf("lean-axiom-claim/1", [theoremName]),
      },
    };
  }

  const headerBinders: Array<ParsedBinder> = [];
  let i = foundIdx + 2;
  let colonIdx = -1;
  while (i < tokens.length) {
    const tk = tokens[i]?.text ?? "";
    if (tk === ":") {
      colonIdx = i;
      break;
    }
    if (tk === ":=" || tk === "where") {
      return {
        analysis: {
          status: "unparseable",
          scope: "vacuous",
          universalBinders: [],
          unusedBinders: [],
          reason: `Theorem ${theoremName} is missing an explicit type annotation`,
          digest: null,
        },
      };
    }
    if (tk === "(" || tk === "{" || tk === "[" || tk === "{{" || tk === "⦃") {
      const end = matchClose(tokens, i, tk, closingBracket(tk));
      if (end < 0) {
        return {
          analysis: {
            status: "unparseable",
            scope: "vacuous",
            universalBinders: [],
            unusedBinders: [],
            reason: `Unbalanced binder delimiter in theorem ${theoremName}`,
            digest: null,
          },
        };
      }
      const parsed = parseBracketedBinder(tokens.slice(i + 1, end), tk === "[");
      if (parsed === undefined) {
        return {
          analysis: {
            status: "unparseable",
            scope: "vacuous",
            universalBinders: [],
            unusedBinders: [],
            reason: `Unparseable binder in theorem ${theoremName}`,
            digest: null,
          },
        };
      }
      headerBinders.push(parsed);
      i = end + 1;
      continue;
    }
    return {
      analysis: {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Unexpected token ${tk} in theorem ${theoremName} header`,
        digest: null,
      },
    };
  }
  if (colonIdx < 0) {
    return {
      analysis: {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Missing ':' in theorem ${theoremName}`,
        digest: null,
      },
    };
  }

  let assignIdx = -1;
  let depth = 0;
  for (let j = colonIdx + 1; j < tokens.length; j += 1) {
    const tk = tokens[j]?.text ?? "";
    if (tk === "(" || tk === "{" || tk === "[" || tk === "{{" || tk === "⦃")
      depth += 1;
    else if (
      tk === ")" ||
      tk === "}" ||
      tk === "]" ||
      tk === "}}" ||
      tk === "⦄"
    )
      depth -= 1;
    else if (depth === 0 && (tk === ":=" || tk === "where")) {
      assignIdx = j;
      break;
    } else if (depth === 0 && TOP_LEVEL_DECL_KEYWORDS.has(tk)) {
      break;
    }
  }
  if (assignIdx < 0 || depth !== 0) {
    return {
      analysis: {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Theorem ${theoremName} is missing ':=' proof body or has unbalanced delimiters`,
        digest: null,
      },
    };
  }

  const headerTokens = tokens.slice(foundIdx + 2, colonIdx);
  const typeTokens = tokens.slice(colonIdx + 1, assignIdx);
  const assignToken = tokens[assignIdx]?.text ?? ":=";
  let proofEnd = tokens.length;
  let pDepth = 0;
  for (let j = assignIdx + 1; j < tokens.length; j += 1) {
    const tk = tokens[j]?.text ?? "";
    if (tk === "(" || tk === "{" || tk === "[") pDepth += 1;
    else if (tk === ")" || tk === "}" || tk === "]") pDepth -= 1;
    else if (pDepth === 0 && TOP_LEVEL_DECL_KEYWORDS.has(tk)) {
      proofEnd = j;
      break;
    }
  }
  const proofTokens = tokens.slice(assignIdx + 1, proofEnd);
  if (proofTokens.length === 0) {
    return {
      analysis: {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Theorem ${theoremName} has an empty proof body`,
        digest: null,
      },
    };
  }
  return {
    analysis: analyzeDeclTokens(
      headerBinders,
      typeTokens,
      proofTokens,
      theoremName
    ),
    declKind: foundKind,
    declName: foundName,
    headerTokens,
    typeTokens,
    assignToken,
    proofTokens,
  };
};

const statementMatchesDecl = (
  stmtTexts: ReadonlyArray<string>,
  theoremName: string,
  decl: ExtractedLeanDecl
): boolean => {
  if (
    decl.declKind === undefined ||
    decl.declName === undefined ||
    decl.headerTokens === undefined ||
    decl.typeTokens === undefined ||
    decl.assignToken === undefined ||
    decl.proofTokens === undefined
  ) {
    return false;
  }
  const headerTexts = Arr.map(decl.headerTokens, (t) => t.text);
  const typeTexts = Arr.map(decl.typeTokens, (t) => t.text);
  const proofTexts = Arr.map(decl.proofTokens, (t) => t.text);
  if (headerTexts.length === 0 && tokensEqual(stmtTexts, typeTexts)) {
    return true;
  }
  const headerAndType = [...headerTexts, ":", ...typeTexts];
  if (headerTexts.length > 0 && tokensEqual(stmtTexts, headerAndType)) {
    return true;
  }
  for (const nm of Arr.dedupe([decl.declName, theoremName])) {
    const sig = [decl.declKind, nm, ...headerAndType];
    if (tokensEqual(stmtTexts, sig)) return true;
    const full = [...sig, decl.assignToken, ...proofTexts];
    if (tokensEqual(stmtTexts, full)) return true;
  }
  return false;
};

export const analyzeLeanTheoremClaim = (input: {
  readonly theorem: string;
  readonly source: string | null;
  readonly statement?: string | undefined;
  readonly proofBody?: string | undefined;
}): LeanTheoremAnalysis => {
  if (input.source === null) {
    return {
      status: "missing",
      scope: "vacuous",
      universalBinders: [],
      unusedBinders: [],
      reason: `Source file missing for theorem ${input.theorem}`,
      digest: null,
    };
  }
  const lex = tokenizeLean(input.source);
  if (!lex.ok) {
    return {
      status: "unparseable",
      scope: "vacuous",
      universalBinders: [],
      unusedBinders: [],
      reason: `Unparseable Lean source for theorem ${input.theorem}`,
      digest: null,
    };
  }
  const extracted = extractFromTokens(lex.tokens, input.theorem);
  if (
    extracted.analysis.status !== "ok" ||
    extracted.analysis.scope === "vacuous"
  ) {
    return extracted.analysis;
  }

  if (input.statement !== undefined) {
    const stmtLex = tokenizeLean(input.statement);
    if (!stmtLex.ok || stmtLex.tokens.length === 0) {
      return {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Unparseable Lean statement for ${input.theorem}`,
        digest: null,
      };
    }
    const stmtTexts = Arr.map(stmtLex.tokens, (t) => t.text);
    if (!statementMatchesDecl(stmtTexts, input.theorem, extracted)) {
      return {
        status: "mismatch",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Inline statement for ${input.theorem} does not match Lean source declaration`,
        digest: null,
      };
    }
  }

  if (input.proofBody !== undefined) {
    const bodyLex = tokenizeLean(input.proofBody);
    if (!bodyLex.ok || bodyLex.tokens.length === 0) {
      return {
        status: "unparseable",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Unparseable Lean proofBody for ${input.theorem}`,
        digest: null,
      };
    }
    const bodyTexts = Arr.map(bodyLex.tokens, (t) => t.text);
    const sourceProofTexts = Arr.map(
      extracted.proofTokens ?? [],
      (t) => t.text
    );
    if (!tokensEqual(bodyTexts, sourceProofTexts)) {
      return {
        status: "mismatch",
        scope: "vacuous",
        universalBinders: [],
        unusedBinders: [],
        reason: `Inline proofBody for ${input.theorem} does not match Lean source proof body`,
        digest: null,
      };
    }
  }

  return extracted.analysis;
};
