import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { digestOf } from "../../text.ts";
import {
  analyzeDeclTokens,
  type LeanTheoremAnalysis,
  parseBracketedBinder,
  type ParsedBinder,
} from "./analysis.ts";
import {
  closingBracket,
  type LeanToken,
  matchClose,
  TOP_LEVEL_DECL_KEYWORDS,
  tokenizeLean,
} from "./tokenize.ts";

const charAt = (src: string, idx: number): string =>
  Option.getOrElse(Str.charAt(idx)(src), () => "");

interface ExtractedLeanDecl {
  readonly analysis: LeanTheoremAnalysis;
  readonly declKind?: string;
  readonly declName?: string;
  readonly headerTokens?: ReadonlyArray<LeanToken>;
  readonly typeTokens?: ReadonlyArray<LeanToken>;
  readonly assignToken?: string;
  readonly proofTokens?: ReadonlyArray<LeanToken>;
}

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
      const end = matchClose({
        tokens,
        openIdx: i,
        openText: tk,
        closeText: closingBracket(tk),
      });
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
      const parsed = parseBracketedBinder({
        inner: tokens.slice(i + 1, end),
        isInstance: tk === "[",
      });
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
    analysis: analyzeDeclTokens({
      headerBinders,
      typeTokens,
      proofTokens,
      theoremName,
    }),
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
