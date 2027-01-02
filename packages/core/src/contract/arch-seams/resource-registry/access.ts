import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";
import type { ScopedResourceDecl } from "../schema.ts";
import {
  collectFunctionUnits,
  ERASURE_CALL_RE,
  ERASURE_SQL_RE,
  type FunctionUnit,
  isFunctionNode,
  isRec,
  resourceAstOps,
  staticString,
  TS_PARSE_OPTS,
  type UnitFacts,
} from "./ast.ts";

const { extractGuardCallSymbol, intersectGuards } = resourceAstOps;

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

export const evaluateResourceAccessFile = (input: {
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
