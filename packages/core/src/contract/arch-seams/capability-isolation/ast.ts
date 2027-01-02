import * as Arr from "effect/Array";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";

export const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

export const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const collectPatternBindings = (node: unknown, target: Set<string>): void => {
  if (!isRec(node)) return;
  const t = node["type"];
  if (t === "Identifier" && typeof node["name"] === "string") {
    target.add(node["name"]);
    return;
  }
  if (t === "RestElement" || t === "AssignmentPattern") {
    collectPatternBindings(node["argument"] ?? node["left"], target);
    return;
  }
  if (t === "ArrayPattern" && Arr.isArray(node["elements"])) {
    for (const elem of node["elements"]) collectPatternBindings(elem, target);
    return;
  }
  if (t === "ObjectPattern" && Arr.isArray(node["properties"])) {
    for (const prop of node["properties"]) {
      if (!isRec(prop)) continue;
      if (prop["type"] === "RestElement")
        collectPatternBindings(prop["argument"], target);
      else collectPatternBindings(prop["value"], target);
    }
  }
};

const resolveRelativeModule = (
  fromFile: string,
  specifier: string,
  sourceMap: ReadonlyMap<string, string | null>
): string | undefined => {
  if (!Str.startsWith("./")(specifier) && !Str.startsWith("../")(specifier))
    return undefined;
  const baseParts = Str.split("/")(fromFile);
  baseParts.pop();
  const relParts = Str.split("/")(specifier);
  const stack = [...baseParts];
  for (const part of relParts) {
    if (part === "" || part === ".") continue;
    if (part === "..") {
      if (stack.length === 0) return undefined;
      stack.pop();
    } else {
      stack.push(part);
    }
  }
  const base = Arr.join(stack, "/");
  const candidates = [
    base,
    `${base}.ts`,
    `${base}.tsx`,
    `${base}.mts`,
    `${base}.js`,
    `${base}.mjs`,
    `${base}/index.ts`,
    `${base}/index.js`,
  ];
  for (const c of candidates) {
    if (sourceMap.has(c)) return c;
  }
  return undefined;
};

export const staticStringLiteral = (node: unknown): string | undefined => {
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

const propertyName = (node: unknown, computed: boolean): string | undefined => {
  if (!isRec(node)) return undefined;
  if (
    !computed &&
    node["type"] === "Identifier" &&
    typeof node["name"] === "string"
  )
    return node["name"];
  if (computed) return staticStringLiteral(node);
  return undefined;
};

export const capabilityAstOps = {
  collectPatternBindings,
  propertyName,
  resolveRelativeModule,
} as const;
