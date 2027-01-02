import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";

export const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

export const ERASURE_CALL_RE =
  /^(?:delete|erase|purge|remove|clear|destroy|truncate|drop|unlink|rmdir|wipe)/iu;
export const ERASURE_SQL_RE =
  /\b(?:DELETE\s+FROM|TRUNCATE\s+TABLE|DROP\s+TABLE)\b/iu;

export const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

export const staticString = (node: unknown): string | undefined => {
  if (!isRec(node)) return undefined;
  if (node["type"] === "StringLiteral" && typeof node["value"] === "string")
    return node["value"];
  if (
    node["type"] === "TemplateLiteral" &&
    Arr.isArray(node["expressions"]) &&
    node["expressions"].length === 0 &&
    Arr.isArray(node["quasis"]) &&
    node["quasis"].length === 1
  ) {
    const q = node["quasis"][0];
    if (
      isRec(q) &&
      isRec(q["value"]) &&
      typeof q["value"]["cooked"] === "string"
    )
      return q["value"]["cooked"];
  }
  return undefined;
};

export const keyNameOf = (key: unknown): string | undefined => {
  if (!isRec(key)) return undefined;
  if (key["type"] === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  return staticString(key);
};

export interface FunctionUnit {
  readonly label: string;
  readonly node: SeamRec;
}

export const isFunctionNode = (node: unknown): node is SeamRec =>
  isRec(node) &&
  (node["type"] === "FunctionDeclaration" ||
    node["type"] === "FunctionExpression" ||
    node["type"] === "ArrowFunctionExpression" ||
    node["type"] === "ObjectMethod" ||
    node["type"] === "ClassMethod" ||
    node["type"] === "ClassPrivateMethod");

const functionLabelOf = (
  node: SeamRec,
  enclosingName: string | undefined
): string => {
  if (isRec(node["id"]) && typeof node["id"]["name"] === "string")
    return node["id"]["name"];
  if (isRec(node["key"]) && typeof node["key"]["name"] === "string")
    return node["key"]["name"];
  if (
    isRec(node["key"]) &&
    node["key"]["type"] === "PrivateName" &&
    isRec(node["key"]["id"]) &&
    typeof node["key"]["id"]["name"] === "string"
  ) {
    return `#${node["key"]["id"]["name"]}`;
  }
  return enclosingName ?? "<anonymous>";
};

export const collectFunctionUnits = (
  program: SeamRec
): ReadonlyArray<FunctionUnit> => {
  const units: Array<FunctionUnit> = [];
  const walk = (node: unknown, enclosingName?: string): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, enclosingName);
      return;
    }
    if (!isRec(node)) return;
    if (isFunctionNode(node)) {
      if (
        (node["type"] === "ObjectMethod" || node["type"] === "ClassMethod") &&
        node["computed"] === true
      ) {
        walk(node["key"], enclosingName);
      }
      units.push({ label: functionLabelOf(node, enclosingName), node });
      return;
    }
    const nextName =
      node["type"] === "VariableDeclarator" &&
      isRec(node["id"]) &&
      typeof node["id"]["name"] === "string"
        ? node["id"]["name"]
        : enclosingName;
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key], nextName);
    }
  };
  walk(program);
  return units;
};

export interface UnitFacts {
  readonly touchesResource: boolean;
  readonly hasScopeKey: boolean;
  readonly missingGuards: ReadonlyArray<string>;
  readonly hasErasureOp: boolean;
}

const exprReferencesScopeKey = (node: unknown, scopeKey: string): boolean => {
  if (Arr.isArray(node)) {
    return Arr.some(node, (item) => exprReferencesScopeKey(item, scopeKey));
  }
  if (!isRec(node)) return false;
  const t = node["type"];
  if (
    t === "TSAsExpression" ||
    t === "TSTypeAssertion" ||
    t === "TSNonNullExpression" ||
    t === "TSSatisfiesExpression"
  ) {
    return exprReferencesScopeKey(node["expression"], scopeKey);
  }
  if (typeof t === "string" && Str.startsWith("TS")(t)) return false;
  if (isFunctionNode(node)) return false;
  if (t === "Identifier") return node["name"] === scopeKey;
  if (t === "MemberExpression" || t === "OptionalMemberExpression") {
    if (exprReferencesScopeKey(node["object"], scopeKey)) return true;
    if (node["computed"] === true) {
      return exprReferencesScopeKey(node["property"], scopeKey);
    }
    return (
      isRec(node["property"]) &&
      node["property"]["type"] === "Identifier" &&
      node["property"]["name"] === scopeKey
    );
  }
  if (t === "ObjectProperty") {
    if (
      node["computed"] === true &&
      exprReferencesScopeKey(node["key"], scopeKey)
    ) {
      return true;
    }
    return exprReferencesScopeKey(node["value"], scopeKey);
  }
  for (const key of Rec.keys(node)) {
    if (key === "loc" || key === "start" || key === "end") continue;
    if (exprReferencesScopeKey(node[key], scopeKey)) return true;
  }
  return false;
};

const hasOptionalChain = (node: unknown): boolean => {
  if (!isRec(node)) return false;
  const t = node["type"];
  if (
    t === "ChainExpression" ||
    t === "OptionalMemberExpression" ||
    t === "OptionalCallExpression" ||
    node["optional"] === true
  ) {
    return true;
  }
  if (t === "MemberExpression") return hasOptionalChain(node["object"]);
  if (t === "CallExpression") return hasOptionalChain(node["callee"]);
  if (
    t === "TSAsExpression" ||
    t === "TSTypeAssertion" ||
    t === "TSNonNullExpression" ||
    t === "TSSatisfiesExpression"
  ) {
    return hasOptionalChain(node["expression"]);
  }
  return false;
};

const extractGuardCallSymbol = (
  node: unknown,
  guardSet: ReadonlySet<string>,
  scopeKey: string
): string | undefined => {
  if (!isRec(node) || node["type"] !== "CallExpression") return undefined;
  if (node["optional"] === true) return undefined;
  const callee = node["callee"];
  if (!isRec(callee) || hasOptionalChain(callee)) return undefined;
  let matched: string | undefined;
  if (
    callee["type"] === "Identifier" &&
    typeof callee["name"] === "string" &&
    guardSet.has(callee["name"])
  ) {
    matched = callee["name"];
  } else if (
    callee["type"] === "MemberExpression" &&
    callee["computed"] !== true &&
    callee["optional"] !== true &&
    isRec(callee["property"]) &&
    callee["property"]["type"] === "Identifier" &&
    typeof callee["property"]["name"] === "string" &&
    guardSet.has(callee["property"]["name"])
  ) {
    matched = callee["property"]["name"];
  }
  if (matched === undefined) return undefined;
  const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
  if (!Arr.some(args, (arg) => exprReferencesScopeKey(arg, scopeKey))) {
    return undefined;
  }
  return matched;
};

const intersectGuards = (
  a: ReadonlySet<string>,
  b: ReadonlySet<string>
): ReadonlySet<string> => {
  const out = new Set<string>();
  for (const sym of a) {
    if (b.has(sym)) out.add(sym);
  }
  return out;
};

export const resourceAstOps = {
  extractGuardCallSymbol,
  intersectGuards,
} as const;
