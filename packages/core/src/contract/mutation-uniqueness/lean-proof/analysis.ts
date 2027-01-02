import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { digestOf, type Sha256Digest } from "../../text.ts";
import type { ClassifiedProofScope } from "../schema.ts";
import { closingBracket, type LeanToken, matchClose } from "./tokenize.ts";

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

export interface ParsedBinder {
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

export const parseBracketedBinder = ({
  inner,
  isInstance,
}: {
  readonly inner: ReadonlyArray<LeanToken>;
  readonly isInstance: boolean;
}): ParsedBinder | undefined => {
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
        const end = matchClose({
          tokens: seg,
          openIdx: k,
          openText: tk,
          closeText: closingBracket(tk),
        });
        if (end < 0) break;
        const parsed = parseBracketedBinder({
          inner: seg.slice(k + 1, end),
          isInstance: tk === "[",
        });
        if (parsed !== undefined) binders.push(parsed);
        k = end + 1;
      } else {
        const parsed = parseBracketedBinder({
          inner: seg.slice(k),
          isInstance: false,
        });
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
    matchClose({ tokens: cur, openIdx: 0, openText: "(", closeText: ")" }) ===
      cur.length - 1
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

export const analyzeDeclTokens = ({
  headerBinders,
  typeTokens,
  proofTokens,
  theoremName,
}: {
  readonly headerBinders: ReadonlyArray<ParsedBinder>;
  readonly typeTokens: ReadonlyArray<LeanToken>;
  readonly proofTokens: ReadonlyArray<LeanToken>;
  readonly theoremName: string;
}): LeanTheoremAnalysis => {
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
