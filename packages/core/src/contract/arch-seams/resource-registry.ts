import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../seam-value.ts";
import {
  type ArchSeamFinding,
  type OutcomeUnionDecl,
  type ResourceRegistrySeamDecl,
  type ScopedResourceDecl,
  sortStrings,
} from "./schema.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const ERASURE_CALL_RE =
  /^(?:delete|erase|purge|remove|clear|destroy|truncate|drop|unlink|rmdir|wipe)/iu;
const ERASURE_SQL_RE = /\b(?:DELETE\s+FROM|TRUNCATE\s+TABLE|DROP\s+TABLE)\b/iu;

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const staticString = (node: unknown): string | undefined => {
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

interface FunctionUnit {
  readonly label: string;
  readonly node: SeamRec;
}

const isFunctionNode = (node: unknown): node is SeamRec =>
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

const collectFunctionUnits = (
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

interface UnitFacts {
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

const analyzeUnit = (
  root: SeamRec,
  resourceName: string,
  scopeKey: string,
  guardSymbols: ReadonlyArray<string>
): UnitFacts => {
  const isModuleUnit = root["type"] === "Program";
  let touchesResource = false;
  let hasScopeKey = false;
  let hasErasureOp = false;
  const guardSet = new Set<string>(guardSymbols);
  const missingSet = new Set<string>();
  const resourceWordRe = new RegExp(`\\b${resourceName}\\b`, "u");

  const recordResourceTouch = (activeGuards: ReadonlySet<string>): void => {
    touchesResource = true;
    for (const sym of guardSymbols) {
      if (!activeGuards.has(sym)) missingSet.add(sym);
    }
  };

  const isPatternNode = (node: unknown): boolean => {
    if (!isRec(node)) return false;
    const t = node["type"];
    if (t === "ObjectPattern" || t === "ArrayPattern") return true;
    if (
      t === "TSAsExpression" ||
      t === "TSTypeAssertion" ||
      t === "TSNonNullExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "ParenthesizedExpression"
    ) {
      return isPatternNode(node["expression"]);
    }
    return false;
  };

  const inspectPattern = (
    node: unknown,
    activeGuards: ReadonlySet<string>,
    isAssignTarget: boolean
  ): void => {
    if (!isRec(node)) return;
    const t = node["type"];
    if (
      t === "TSAsExpression" ||
      t === "TSTypeAssertion" ||
      t === "TSNonNullExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "ParenthesizedExpression"
    ) {
      inspectPattern(node["expression"], activeGuards, isAssignTarget);
      return;
    }
    if (t === "TSParameterProperty") {
      inspectPattern(node["parameter"], activeGuards, false);
      return;
    }
    if (typeof t === "string" && Str.startsWith("TS")(t)) return;
    if (t === "Identifier") {
      if (isAssignTarget) inspectExpr(node, activeGuards);
      return;
    }
    if (t === "AssignmentPattern") {
      inspectExpr(node["right"], activeGuards);
      inspectPattern(node["left"], activeGuards, isAssignTarget);
      return;
    }
    if (t === "RestElement") {
      inspectPattern(node["argument"], activeGuards, isAssignTarget);
      return;
    }
    if (t === "ArrayPattern" && Arr.isArray(node["elements"])) {
      for (const elem of node["elements"]) {
        if (elem !== undefined && elem !== null) {
          inspectPattern(elem, activeGuards, isAssignTarget);
        }
      }
      return;
    }
    if (t === "ObjectPattern" && Arr.isArray(node["properties"])) {
      for (const prop of node["properties"]) {
        if (!isRec(prop)) continue;
        if (prop["type"] === "RestElement") {
          inspectPattern(prop["argument"], activeGuards, isAssignTarget);
          continue;
        }
        if (prop["type"] === "ObjectProperty") {
          if (prop["computed"] === true) {
            inspectExpr(prop["key"], activeGuards);
          } else if (
            isRec(prop["key"]) &&
            prop["key"]["type"] === "Identifier" &&
            typeof prop["key"]["name"] === "string"
          ) {
            if (prop["key"]["name"] === resourceName) {
              recordResourceTouch(activeGuards);
            }
          } else {
            const lit = staticString(prop["key"]);
            if (lit !== undefined) {
              if (lit === resourceName || resourceWordRe.test(lit)) {
                recordResourceTouch(activeGuards);
              }
              if (ERASURE_SQL_RE.test(lit)) {
                hasErasureOp = true;
              }
            }
          }
          inspectPattern(prop["value"], activeGuards, isAssignTarget);
        }
      }
      return;
    }
    inspectExpr(node, activeGuards);
  };

  const inspectParams = (
    params: unknown,
    activeGuards: ReadonlySet<string>
  ): void => {
    if (!Arr.isArray(params)) return;
    for (const param of params) {
      inspectPattern(param, activeGuards, false);
    }
  };

  const inspectList = (
    items: ReadonlyArray<unknown>,
    activeGuards: ReadonlySet<string>,
    isStmt: boolean
  ): ReadonlySet<string> => {
    let cur = activeGuards;
    for (const item of items) {
      cur = isStmt ? inspectStmt(item, cur) : inspectExpr(item, cur);
    }
    return cur;
  };

  const inspectExpr = (
    node: unknown,
    activeGuards: ReadonlySet<string>
  ): ReadonlySet<string> => {
    if (Arr.isArray(node)) return inspectList(node, activeGuards, false);
    if (!isRec(node)) return activeGuards;
    const t = node["type"];
    if (
      t === "TSAsExpression" ||
      t === "TSTypeAssertion" ||
      t === "TSNonNullExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "ParenthesizedExpression"
    ) {
      return inspectExpr(node["expression"], activeGuards);
    }
    if (
      t === "AssignmentPattern" ||
      t === "ObjectPattern" ||
      t === "ArrayPattern" ||
      t === "RestElement" ||
      t === "TSParameterProperty"
    ) {
      inspectPattern(node, activeGuards, false);
      return activeGuards;
    }
    if (typeof t === "string" && Str.startsWith("TS")(t)) return activeGuards;
    if (isFunctionNode(node)) {
      if (
        (t === "ObjectMethod" || t === "ClassMethod") &&
        node["computed"] === true
      ) {
        inspectExpr(node["key"], activeGuards);
      }
      if (isModuleUnit) return activeGuards;
      const innerInit: ReadonlySet<string> =
        t === "FunctionDeclaration" ? new Set<string>() : activeGuards;
      inspectParams(node["params"], innerInit);
      if (isRec(node["body"])) {
        if (node["body"]["type"] === "BlockStatement") {
          inspectStmt(node["body"], innerInit);
        } else {
          inspectExpr(node["body"], innerInit);
        }
      }
      return activeGuards;
    }
    if (t === "Identifier" && typeof node["name"] === "string") {
      const name = node["name"];
      if (name === resourceName) recordResourceTouch(activeGuards);
      if (name === scopeKey) hasScopeKey = true;
      return activeGuards;
    }
    const lit = staticString(node);
    if (lit !== undefined) {
      if (lit === resourceName || resourceWordRe.test(lit)) {
        recordResourceTouch(activeGuards);
      }
      if (ERASURE_SQL_RE.test(lit)) {
        hasErasureOp = true;
      }
      return activeGuards;
    }
    if (
      t === "AwaitExpression" ||
      t === "YieldExpression" ||
      t === "UnaryExpression"
    ) {
      return inspectExpr(node["argument"], activeGuards);
    }
    if (t === "SequenceExpression" && Arr.isArray(node["expressions"])) {
      return inspectList(node["expressions"], activeGuards, false);
    }
    if (t === "LogicalExpression") {
      const afterLeft = inspectExpr(node["left"], activeGuards);
      inspectExpr(node["right"], afterLeft);
      return afterLeft;
    }
    if (t === "ConditionalExpression") {
      const afterTest = inspectExpr(node["test"], activeGuards);
      const afterCons = inspectExpr(node["consequent"], afterTest);
      const afterAlt = inspectExpr(node["alternate"], afterTest);
      return intersectGuards(afterCons, afterAlt);
    }
    if (t === "AssignmentExpression") {
      if (isPatternNode(node["left"])) {
        const afterRight = inspectExpr(node["right"], activeGuards);
        inspectPattern(node["left"], afterRight, true);
        return afterRight;
      }
      const afterLeft = inspectExpr(node["left"], activeGuards);
      const afterRight = inspectExpr(node["right"], afterLeft);
      const op = node["operator"];
      return op === "&&=" || op === "||=" || op === "??="
        ? afterLeft
        : afterRight;
    }
    if (
      t === "OptionalMemberExpression" ||
      (t === "MemberExpression" && node["optional"] === true)
    ) {
      inspectExpr(node["object"], activeGuards);
      if (node["computed"] === true) {
        inspectExpr(node["property"], activeGuards);
      } else if (
        isRec(node["property"]) &&
        node["property"]["type"] === "Identifier" &&
        typeof node["property"]["name"] === "string"
      ) {
        const propName = node["property"]["name"];
        if (propName === resourceName) recordResourceTouch(activeGuards);
        if (propName === scopeKey) hasScopeKey = true;
      }
      return activeGuards;
    }
    if (t === "MemberExpression") {
      const afterObj = inspectExpr(node["object"], activeGuards);
      if (node["computed"] === true) {
        return inspectExpr(node["property"], afterObj);
      }
      if (
        isRec(node["property"]) &&
        node["property"]["type"] === "Identifier" &&
        typeof node["property"]["name"] === "string"
      ) {
        const propName = node["property"]["name"];
        if (propName === resourceName) recordResourceTouch(afterObj);
        if (propName === scopeKey) hasScopeKey = true;
      }
      return afterObj;
    }
    if (t === "ObjectProperty") {
      let cur = activeGuards;
      if (node["computed"] === true) cur = inspectExpr(node["key"], cur);
      return inspectExpr(node["value"], cur);
    }
    if (t === "ChainExpression") {
      inspectExpr(node["expression"], activeGuards);
      return activeGuards;
    }
    if (
      t === "OptionalCallExpression" ||
      (t === "CallExpression" && node["optional"] === true)
    ) {
      inspectExpr(node["callee"], activeGuards);
      const args: unknown = node["arguments"];
      if (Arr.isArray(args)) {
        for (const arg of args) {
          inspectExpr(arg, activeGuards);
        }
      }
      return activeGuards;
    }
    if (t === "CallExpression") {
      const callee = node["callee"];
      if (isRec(callee)) {
        if (
          callee["type"] === "Identifier" &&
          typeof callee["name"] === "string" &&
          ERASURE_CALL_RE.test(callee["name"])
        ) {
          hasErasureOp = true;
        } else if (
          callee["type"] === "MemberExpression" &&
          callee["computed"] !== true &&
          isRec(callee["property"]) &&
          typeof callee["property"]["name"] === "string" &&
          ERASURE_CALL_RE.test(callee["property"]["name"])
        ) {
          hasErasureOp = true;
        }
      }
      let cur = inspectExpr(callee, activeGuards);
      if (Arr.isArray(node["arguments"])) {
        cur = inspectList(node["arguments"], cur, false);
      }
      const guardSym = extractGuardCallSymbol(node, guardSet, scopeKey);
      if (guardSym !== undefined) {
        const next = new Set<string>(cur);
        next.add(guardSym);
        return next;
      }
      return cur;
    }
    let cur = activeGuards;
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      cur = inspectExpr(node[key], cur);
    }
    return cur;
  };

  const inspectStmt = (
    node: unknown,
    activeGuards: ReadonlySet<string>
  ): ReadonlySet<string> => {
    if (!isRec(node)) return activeGuards;
    const t = node["type"];
    if (typeof t === "string" && Str.startsWith("TS")(t)) return activeGuards;
    if (t === "BlockStatement" && Arr.isArray(node["body"])) {
      return inspectList(node["body"], activeGuards, true);
    }
    if (t === "ExpressionStatement") {
      return inspectExpr(node["expression"], activeGuards);
    }
    if (t === "VariableDeclaration" && Arr.isArray(node["declarations"])) {
      let cur = activeGuards;
      for (const decl of node["declarations"]) {
        if (!isRec(decl)) continue;
        if (decl["init"] !== undefined && decl["init"] !== null) {
          cur = inspectExpr(decl["init"], cur);
        }
        if (decl["id"] !== undefined && decl["id"] !== null) {
          inspectPattern(decl["id"], cur, false);
        }
      }
      return cur;
    }
    if (t === "ReturnStatement" || t === "ThrowStatement") {
      inspectExpr(node["argument"], activeGuards);
      return activeGuards;
    }
    if (t === "IfStatement") {
      const afterTest = inspectExpr(node["test"], activeGuards);
      const afterCons = inspectStmt(node["consequent"], afterTest);
      if (node["alternate"] !== undefined && node["alternate"] !== null) {
        const afterAlt = inspectStmt(node["alternate"], afterTest);
        return intersectGuards(afterCons, afterAlt);
      }
      return afterTest;
    }
    if (t === "TryStatement") {
      inspectStmt(node["block"], activeGuards);
      if (isRec(node["handler"])) {
        if (
          node["handler"]["param"] !== undefined &&
          node["handler"]["param"] !== null
        ) {
          inspectPattern(node["handler"]["param"], activeGuards, false);
        }
        inspectStmt(node["handler"]["body"], activeGuards);
      }
      if (node["finalizer"] !== undefined && node["finalizer"] !== null) {
        inspectStmt(node["finalizer"], activeGuards);
      }
      return activeGuards;
    }
    if (t === "SwitchStatement") {
      const afterDisc = inspectExpr(node["discriminant"], activeGuards);
      if (Arr.isArray(node["cases"])) {
        for (const c of node["cases"]) {
          if (!isRec(c)) continue;
          if (c["test"] !== undefined && c["test"] !== null) {
            inspectExpr(c["test"], afterDisc);
          }
          if (Arr.isArray(c["consequent"])) {
            inspectList(c["consequent"], afterDisc, true);
          }
        }
      }
      return afterDisc;
    }
    if (t === "ImportDeclaration" || t === "ExportAllDeclaration") {
      return activeGuards;
    }
    if (t === "DoWhileStatement") {
      inspectStmt(node["body"], activeGuards);
      if (node["test"] !== undefined && node["test"] !== null) {
        inspectExpr(node["test"], activeGuards);
      }
      return activeGuards;
    }
    if (
      t === "ForStatement" ||
      t === "WhileStatement" ||
      t === "ForInStatement" ||
      t === "ForOfStatement"
    ) {
      let cur = activeGuards;
      if (node["init"] !== undefined && node["init"] !== null) {
        cur =
          isRec(node["init"]) && node["init"]["type"] === "VariableDeclaration"
            ? inspectStmt(node["init"], cur)
            : inspectExpr(node["init"], cur);
      }
      if (node["right"] !== undefined && node["right"] !== null) {
        cur = inspectExpr(node["right"], cur);
      }
      if (node["left"] !== undefined && node["left"] !== null) {
        if (
          isRec(node["left"]) &&
          node["left"]["type"] === "VariableDeclaration"
        ) {
          inspectStmt(node["left"], cur);
        } else {
          inspectPattern(node["left"], cur, true);
        }
      }
      if (node["test"] !== undefined && node["test"] !== null) {
        cur = inspectExpr(node["test"], cur);
      }
      inspectStmt(node["body"], cur);
      if (node["update"] !== undefined && node["update"] !== null) {
        inspectExpr(node["update"], cur);
      }
      return cur;
    }
    if (t === "FunctionDeclaration") {
      inspectExpr(node, activeGuards);
      return activeGuards;
    }
    if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration") {
      return inspectStmt(node["declaration"], activeGuards);
    }
    inspectExpr(node, activeGuards);
    return activeGuards;
  };

  const emptyGuards = new Set<string>();
  if (root["type"] === "Program" && Arr.isArray(root["body"])) {
    inspectList(root["body"], emptyGuards, true);
  } else {
    inspectParams(root["params"], emptyGuards);
    if (isRec(root["body"])) {
      if (root["body"]["type"] === "BlockStatement") {
        inspectStmt(root["body"], emptyGuards);
      } else {
        inspectExpr(root["body"], emptyGuards);
      }
    }
  }
  const missingGuards = Arr.filter(guardSymbols, (sym) => missingSet.has(sym));
  return { touchesResource, hasScopeKey, missingGuards, hasErasureOp };
};

const evaluateResourceAccessFile = (input: {
  readonly file: string;
  readonly source: string;
  readonly resource: ScopedResourceDecl;
  readonly scopeKey: string;
  readonly mode: "read" | "write" | "erasure";
}): string | undefined => {
  const parsed = R.try({
    try: () => parse(input.source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed))
    return `Unable to parse ${input.file}: ${parsed.failure}`;
  const rawProgram: unknown = parsed.success.program;
  if (!isRec(rawProgram))
    return `Unable to inspect AST program for ${input.file}`;
  const units = collectFunctionUnits(rawProgram);
  const targets: ReadonlyArray<FunctionUnit> = [
    { label: "<module>", node: rawProgram },
    ...units,
  ];
  const guardSymbols = input.resource.guard_symbols ?? [];
  let touchedCount = 0;
  let guardedErasureFound = false;

  for (const unit of targets) {
    const facts = analyzeUnit(
      unit.node,
      input.resource.resource_name,
      input.scopeKey,
      guardSymbols
    );
    if (!facts.touchesResource) continue;
    touchedCount += 1;
    const missingGuards = facts.missingGuards;
    if (input.mode === "erasure") {
      if (
        facts.hasScopeKey &&
        missingGuards.length === 0 &&
        facts.hasErasureOp
      ) {
        guardedErasureFound = true;
      }
    } else {
      if (!facts.hasScopeKey) {
        return `${input.file} (${unit.label}) accesses ${input.resource.kind} '${input.resource.resource_name}' without scope key '${input.scopeKey}'`;
      }
      if (missingGuards.length > 0) {
        return `${input.file} (${unit.label}) accesses ${input.resource.kind} '${input.resource.resource_name}' without required guard(s): ${Arr.join(missingGuards, ", ")}`;
      }
    }
  }

  if (touchedCount === 0) {
    return `${input.file} does not reference ${input.resource.kind} '${input.resource.resource_name}'`;
  }
  if (input.mode === "erasure" && !guardedErasureFound) {
    return `${input.file} does not perform scoped erasure/deletion for ${input.resource.kind} '${input.resource.resource_name}' with '${input.scopeKey}'`;
  }
  return undefined;
};

const keyNameOf = (key: unknown): string | undefined => {
  if (!isRec(key)) return undefined;
  if (key["type"] === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  return staticString(key);
};

const extractUnionVariantsFromAst = (
  source: string,
  unionName: string,
  discriminant: string
): R.Result<ReadonlyArray<string>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const variants: Array<string> = [];
  let found = 0;

  const extractMemberLit = (member: unknown): string | undefined => {
    if (!isRec(member)) return undefined;
    if (
      member["type"] === "TSLiteralType" &&
      isRec(member["literal"]) &&
      member["literal"]["type"] === "StringLiteral" &&
      typeof member["literal"]["value"] === "string"
    ) {
      return member["literal"]["value"];
    }
    if (member["type"] === "TSTypeLiteral" && Arr.isArray(member["members"])) {
      for (const prop of member["members"]) {
        if (!isRec(prop) || prop["type"] !== "TSPropertySignature") continue;
        const propName = keyNameOf(prop["key"]);
        if (propName !== discriminant) continue;
        const ann = isRec(prop["typeAnnotation"])
          ? prop["typeAnnotation"]["typeAnnotation"]
          : undefined;
        if (
          isRec(ann) &&
          ann["type"] === "TSLiteralType" &&
          isRec(ann["literal"]) &&
          ann["literal"]["type"] === "StringLiteral" &&
          typeof ann["literal"]["value"] === "string"
        ) {
          return ann["literal"]["value"];
        }
      }
    }
    return undefined;
  };

  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "TSTypeAliasDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName
    ) {
      found += 1;
      const ann = decl["typeAnnotation"];
      if (
        isRec(ann) &&
        ann["type"] === "TSUnionType" &&
        Arr.isArray(ann["types"])
      ) {
        for (const branch of ann["types"]) {
          const lit = extractMemberLit(branch);
          if (lit === undefined)
            return R.fail(
              `Union '${unionName}' contains a branch without literal discriminant '${discriminant}'`
            );
          variants.push(lit);
        }
      } else {
        const single = extractMemberLit(ann);
        if (single === undefined)
          return R.fail(
            `Type '${unionName}' is not a discriminated or string-literal union`
          );
        variants.push(single);
      }
    } else if (
      decl["type"] === "TSEnumDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName &&
      isRec(decl["body"]) &&
      Arr.isArray(decl["body"]["members"])
    ) {
      found += 1;
      for (const m of decl["body"]["members"]) {
        if (!isRec(m)) continue;
        const init = m["initializer"];
        if (
          isRec(init) &&
          init["type"] === "StringLiteral" &&
          typeof init["value"] === "string"
        ) {
          variants.push(init["value"]);
        } else if (isRec(m["id"]) && typeof m["id"]["name"] === "string") {
          variants.push(m["id"]["name"]);
        }
      }
    } else if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (
          !isRec(d) ||
          !isRec(d["id"]) ||
          d["id"]["name"] !== unionName ||
          !isRec(d["init"]) ||
          d["init"]["type"] !== "CallExpression"
        )
          continue;
        const callee = d["init"]["callee"];
        const args = Arr.isArray(d["init"]["arguments"])
          ? d["init"]["arguments"]
          : [];
        if (
          isRec(callee) &&
          callee["type"] === "MemberExpression" &&
          isRec(callee["property"]) &&
          typeof callee["property"]["name"] === "string"
        ) {
          const method = callee["property"]["name"];
          if (
            method === "TaggedUnion" &&
            isRec(args[0]) &&
            args[0]["type"] === "ObjectExpression" &&
            Arr.isArray(args[0]["properties"])
          ) {
            found += 1;
            for (const prop of args[0]["properties"]) {
              if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
              const name = keyNameOf(prop["key"]);
              if (name !== undefined) variants.push(name);
            }
          } else if (
            method === "Literals" &&
            isRec(args[0]) &&
            args[0]["type"] === "ArrayExpression" &&
            Arr.isArray(args[0]["elements"])
          ) {
            found += 1;
            for (const elem of args[0]["elements"]) {
              const s = staticString(elem);
              if (s !== undefined) variants.push(s);
            }
          }
        }
      }
    }
  }

  if (found === 0) return R.fail(`Outcome union '${unionName}' not found`);
  if (found > 1) return R.fail(`Ambiguous outcome union '${unionName}'`);
  if (variants.length === 0)
    return R.fail(`Outcome union '${unionName}' has no variants`);
  return R.succeed(Arr.dedupe(variants));
};

const isDiscriminantAccess = (node: unknown, discriminant: string): boolean =>
  isRec(node) &&
  node["type"] === "MemberExpression" &&
  node["computed"] !== true &&
  isRec(node["property"]) &&
  node["property"]["type"] === "Identifier" &&
  node["property"]["name"] === discriminant;

const extractHandledVariantsFromAdapter = (
  source: string,
  discriminant: string,
  knownVariants: ReadonlySet<string>
): R.Result<
  {
    readonly handled: ReadonlySet<string>;
    readonly stale: ReadonlySet<string>;
  },
  string
> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const handled = new Set<string>();
  const stale = new Set<string>();

  const recordCase = (lit: string): void => {
    if (knownVariants.has(lit)) handled.add(lit);
    else stale.add(lit);
  };

  const walk = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    if (t === "SwitchStatement" && Arr.isArray(node["cases"])) {
      const disc = node["discriminant"];
      const matchesDisc =
        isDiscriminantAccess(disc, discriminant) ||
        (isRec(disc) &&
          disc["type"] === "Identifier" &&
          Arr.some(node["cases"], (c) => {
            const lit = isRec(c) ? staticString(c["test"]) : undefined;
            return lit !== undefined && knownVariants.has(lit);
          }));
      if (matchesDisc) {
        for (const c of node["cases"]) {
          if (!isRec(c) || c["test"] === null) continue;
          const lit = staticString(c["test"]);
          if (lit !== undefined) recordCase(lit);
        }
      }
    }
    if (
      t === "BinaryExpression" &&
      (node["operator"] === "===" || node["operator"] === "==")
    ) {
      if (isDiscriminantAccess(node["left"], discriminant)) {
        const lit = staticString(node["right"]);
        if (lit !== undefined) recordCase(lit);
      } else if (isDiscriminantAccess(node["right"], discriminant)) {
        const lit = staticString(node["left"]);
        if (lit !== undefined) recordCase(lit);
      }
    }
    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const isMatchTags =
        isRec(callee) &&
        callee["type"] === "MemberExpression" &&
        isRec(callee["property"]) &&
        (callee["property"]["name"] === "tags" ||
          callee["property"]["name"] === "tagsExhaustive");
      if (
        isMatchTags &&
        isRec(args[0]) &&
        args[0]["type"] === "ObjectExpression" &&
        Arr.isArray(args[0]["properties"])
      ) {
        for (const prop of args[0]["properties"]) {
          if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
          const name = keyNameOf(prop["key"]);
          if (name !== undefined) recordCase(name);
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key]);
    }
  };

  walk(parsed.success.program);
  return R.succeed({ handled, stale });
};

const evaluateOutcomeUnion = (input: {
  readonly seamName: string;
  readonly union: OutcomeUnionDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly findings: Array<ArchSeamFinding>;
}): void => {
  const { seamName, union, sourceMap, findings } = input;
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "resource-registry",
      seamName,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const defSrc = sourceMap.get(union.definition_file);
  if (defSrc === undefined || defSrc === null) {
    push(
      "missing-source",
      `Missing outcome union definition file: ${union.definition_file}`,
      union.definition_file
    );
    return;
  }
  const astVariantsRes = extractUnionVariantsFromAst(
    defSrc,
    union.name,
    union.discriminant
  );
  if (R.isFailure(astVariantsRes)) {
    push(
      "invalid-outcome-union",
      `${union.definition_file}: ${astVariantsRes.failure}`,
      union.definition_file
    );
    return;
  }
  const astVariants = sortStrings(astVariantsRes.success);
  if (union.variants !== undefined) {
    const declared = sortStrings(Arr.dedupe(union.variants));
    if (Arr.join(declared, "\0") !== Arr.join(astVariants, "\0")) {
      push(
        "outcome-union-drift",
        `Outcome union '${union.name}' declared variants [${Arr.join(declared, ", ")}] disagree with AST variants [${Arr.join(astVariants, ", ")}]`,
        union.definition_file
      );
    }
  }
  const variantSet = new Set(astVariants);
  for (const adapterFile of union.adapter_files) {
    const adapterSrc = sourceMap.get(adapterFile);
    if (adapterSrc === undefined || adapterSrc === null) {
      push(
        "missing-source",
        `Missing outcome adapter file: ${adapterFile}`,
        adapterFile
      );
      continue;
    }
    const inspected = extractHandledVariantsFromAdapter(
      adapterSrc,
      union.discriminant,
      variantSet
    );
    if (R.isFailure(inspected)) {
      push(
        "invalid-outcome-union",
        `Unable to parse adapter ${adapterFile}: ${inspected.failure}`,
        adapterFile
      );
      continue;
    }
    for (const variant of astVariants) {
      if (!inspected.success.handled.has(variant)) {
        push(
          "unhandled-outcome-variant",
          `Adapter ${adapterFile} does not explicitly handle outcome variant '${variant}' of '${union.name}'`,
          adapterFile
        );
      }
    }
    for (const stale of sortStrings([...inspected.success.stale])) {
      push(
        "stale-outcome-variant",
        `Adapter ${adapterFile} handles unknown/stale variant '${stale}' not in '${union.name}'`,
        adapterFile
      );
    }
  }
};

export const evaluateResourceRegistrySeam = (input: {
  readonly decl: ResourceRegistrySeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "resource-registry",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const seenIds = new Set<string>();
  const seenNames = new Set<string>();
  for (const res of decl.resources ?? []) {
    if (seenIds.has(res.id) || seenNames.has(res.resource_name)) {
      push(
        "duplicate-resource",
        `Duplicate scoped resource id '${res.id}' or name '${res.resource_name}'`,
        res.id
      );
      continue;
    }
    seenIds.add(res.id);
    seenNames.add(res.resource_name);

    for (const file of res.read_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing read file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "read",
      });
      if (err !== undefined) push("unguarded-resource-read", err, file);
    }

    for (const file of res.write_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing write file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "write",
      });
      if (err !== undefined) push("unguarded-resource-write", err, file);
    }

    if (res.erasure_files.length === 0) {
      push(
        "missing-resource-erasure",
        `Scoped ${res.kind} '${res.resource_name}' declares no erasure_files`,
        res.id
      );
    } else {
      for (const file of res.erasure_files) {
        const src = sourceMap.get(file);
        if (src === undefined || src === null) {
          push("missing-source", `Missing erasure file: ${file}`, file);
          continue;
        }
        const err = evaluateResourceAccessFile({
          file,
          source: src,
          resource: res,
          scopeKey: decl.scope_key,
          mode: "erasure",
        });
        if (err !== undefined) push("uncovered-resource-erasure", err, file);
      }
    }
  }

  for (const union of decl.outcome_unions ?? []) {
    evaluateOutcomeUnion({
      seamName: decl.name,
      union,
      sourceMap,
      findings,
    });
  }

  return findings;
};
