import type { ParserOptions, ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import { type ExtractionError, lexOps } from "./lex-common.ts";
import { MAX_FORBIDDEN_KEY_SCAN_NODES } from "./schema.ts";

const { extFail } = lexOps;

export const TS_PARSER_OPTIONS: ParserOptions = {
  sourceType: "module",
  plugins: ["typescript", "jsx"] as Array<ParserPlugin>,
  allowReturnOutsideFunction: false,
  errorRecovery: false,
};

export type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };
export type AstNode = Record<string, AstVal>;

export const isRecordNode = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const patternBindsIdentifier = (
  pattern: unknown,
  target: string
): boolean => {
  if (!isRecordNode(pattern)) return false;
  const t = pattern["type"];
  if (t === "Identifier") return pattern["name"] === target;
  if (t === "AssignmentPattern")
    return patternBindsIdentifier(pattern["left"], target);
  if (t === "RestElement")
    return patternBindsIdentifier(pattern["argument"], target);
  if (t === "ArrayPattern" && Arr.isArray(pattern["elements"])) {
    for (const el of pattern["elements"]) {
      if (patternBindsIdentifier(el, target)) return true;
    }
    return false;
  }
  if (t === "ObjectPattern" && Arr.isArray(pattern["properties"])) {
    for (const prop of pattern["properties"]) {
      if (!isRecordNode(prop)) continue;
      if (prop["type"] === "RestElement") {
        if (patternBindsIdentifier(prop["argument"], target)) return true;
      } else if (prop["type"] === "ObjectProperty") {
        if (patternBindsIdentifier(prop["value"], target)) return true;
      }
    }
    return false;
  }
  return false;
};

export const hasTopLevelObjectBinding = (
  body: ReadonlyArray<unknown>
): boolean => {
  const checkDecl = (decl: unknown, atRoot: boolean): boolean => {
    if (!isRecordNode(decl)) return false;
    const t = decl["type"];
    if (t === "VariableDeclaration" && Arr.isArray(decl["declarations"])) {
      if (!atRoot && decl["kind"] !== "var") return false;
      for (const d of decl["declarations"]) {
        if (isRecordNode(d) && patternBindsIdentifier(d["id"], "Object"))
          return true;
      }
      return false;
    }
    if (
      t === "FunctionDeclaration" &&
      isRecordNode(decl["id"]) &&
      decl["id"]["type"] === "Identifier" &&
      decl["id"]["name"] === "Object"
    )
      return true;
    if (!atRoot) return false;
    if (
      (t === "ClassDeclaration" ||
        t === "TSEnumDeclaration" ||
        t === "TSModuleDeclaration" ||
        t === "TSImportEqualsDeclaration") &&
      isRecordNode(decl["id"]) &&
      decl["id"]["type"] === "Identifier" &&
      decl["id"]["name"] === "Object"
    )
      return true;
    return false;
  };
  const stack: Array<{ readonly node: unknown; readonly atRoot: boolean }> = [];
  for (const stmt of body) {
    stack.push({ node: stmt, atRoot: true });
  }
  let visited = 0;
  while (stack.length > 0) {
    const item = stack.pop();
    if (item === undefined || !isRecordNode(item.node)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const stmt = item.node;
    const t = stmt["type"];
    if (item.atRoot) {
      if (t === "ImportDeclaration" && Arr.isArray(stmt["specifiers"])) {
        for (const spec of stmt["specifiers"]) {
          if (
            isRecordNode(spec) &&
            isRecordNode(spec["local"]) &&
            spec["local"]["type"] === "Identifier" &&
            spec["local"]["name"] === "Object"
          )
            return true;
        }
        continue;
      }
      if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration") {
        if (checkDecl(stmt["declaration"], true)) return true;
        continue;
      }
    }
    if (checkDecl(stmt, item.atRoot)) return true;
    if (t === "BlockStatement" && Arr.isArray(stmt["body"])) {
      for (const child of stmt["body"]) {
        stack.push({ node: child, atRoot: false });
      }
      continue;
    }
    if (t === "IfStatement") {
      stack.push({ node: stmt["consequent"], atRoot: false });
      stack.push({ node: stmt["alternate"], atRoot: false });
      continue;
    }
    if (t === "LabeledStatement" || t === "WithStatement") {
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "WhileStatement" || t === "DoWhileStatement") {
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "ForStatement") {
      stack.push({ node: stmt["init"], atRoot: false });
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "ForInStatement" || t === "ForOfStatement") {
      stack.push({ node: stmt["left"], atRoot: false });
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "SwitchStatement" && Arr.isArray(stmt["cases"])) {
      for (const sc of stmt["cases"]) {
        if (isRecordNode(sc) && Arr.isArray(sc["consequent"])) {
          for (const child of sc["consequent"]) {
            stack.push({ node: child, atRoot: false });
          }
        }
      }
      continue;
    }
    if (t === "TryStatement") {
      stack.push({ node: stmt["block"], atRoot: false });
      if (isRecordNode(stmt["handler"])) {
        stack.push({ node: stmt["handler"]["body"], atRoot: false });
      }
      stack.push({ node: stmt["finalizer"], atRoot: false });
      continue;
    }
  }
  return false;
};

export const isObjectFreezeCall = (node: AstNode): boolean =>
  node["type"] === "CallExpression" &&
  isRecordNode(node["callee"]) &&
  node["callee"]["type"] === "MemberExpression" &&
  node["callee"]["computed"] === false &&
  isRecordNode(node["callee"]["object"]) &&
  node["callee"]["object"]["type"] === "Identifier" &&
  node["callee"]["object"]["name"] === "Object" &&
  isRecordNode(node["callee"]["property"]) &&
  node["callee"]["property"]["type"] === "Identifier" &&
  node["callee"]["property"]["name"] === "freeze" &&
  Arr.isArray(node["arguments"]) &&
  node["arguments"].length === 1;

const isDeeplyFrozenTsTableExpr = (
  node: unknown,
  allowObjectFreeze: boolean
): boolean => {
  if (!allowObjectFreeze) return false;
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32) return false;
    const t = cur["type"];
    if (t === "ParenthesizedExpression" || t === "TSSatisfiesExpression") {
      cur = cur["expression"];
      continue;
    }
    if (t === "TSAsExpression") {
      const ta = cur["typeAnnotation"];
      if (
        isRecordNode(ta) &&
        ta["type"] === "TSTypeReference" &&
        isRecordNode(ta["typeName"]) &&
        ta["typeName"]["type"] === "Identifier" &&
        ta["typeName"]["name"] === "const"
      ) {
        cur = cur["expression"];
        continue;
      }
      return false;
    }
    if (isObjectFreezeCall(cur)) return true;
    break;
  }
  return false;
};

export const TS_AST_SKIP_KEYS: ReadonlySet<string> = new Set([
  "loc",
  "start",
  "end",
  "extra",
  "leadingComments",
  "trailingComments",
  "innerComments",
  "typeAnnotation",
  "typeParameters",
  "returnType",
  "superTypeParameters",
  "implements",
  "typeArguments",
]);

export const TS_TYPE_ONLY_NODE_TYPES: ReadonlySet<string> = new Set([
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypeReference",
  "TSTypeQuery",
  "TSTypeAnnotation",
  "TSTypeLiteral",
  "TSFunctionType",
  "TSConstructorType",
  "TSPropertySignature",
  "TSMethodSignature",
  "TSIndexSignature",
  "ImportSpecifier",
  "ExportSpecifier",
  "ImportDefaultSpecifier",
  "ImportNamespaceSpecifier",
]);

export const getStaticMemberPropertyName = (
  node: AstNode
): string | undefined => {
  const prop = node["property"];
  if (!isRecordNode(prop)) return undefined;
  if (node["computed"] !== true) {
    return prop["type"] === "Identifier" && typeof prop["name"] === "string"
      ? prop["name"]
      : undefined;
  }
  if (prop["type"] === "StringLiteral" && typeof prop["value"] === "string")
    return prop["value"];
  if (
    prop["type"] === "TemplateLiteral" &&
    Arr.isArray(prop["expressions"]) &&
    prop["expressions"].length === 0 &&
    Arr.isArray(prop["quasis"]) &&
    prop["quasis"].length === 1 &&
    isRecordNode(prop["quasis"][0]) &&
    isRecordNode(prop["quasis"][0]["value"]) &&
    typeof prop["quasis"][0]["value"]["cooked"] === "string"
  )
    return prop["quasis"][0]["value"]["cooked"];
  return undefined;
};

export const unwrapDynamicCallee = (node: unknown): unknown => {
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32) return cur;
    const t = cur["type"];
    if (
      t === "ParenthesizedExpression" ||
      t === "TSAsExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "TSNonNullExpression"
    ) {
      cur = cur["expression"];
      continue;
    }
    if (
      t === "SequenceExpression" &&
      Arr.isArray(cur["expressions"]) &&
      cur["expressions"].length > 0
    ) {
      cur = cur["expressions"][cur["expressions"].length - 1];
      continue;
    }
    break;
  }
  return cur;
};

export const hasDynamicEvaluation = (program: AstNode): boolean => {
  const stack: Array<unknown> = [program];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!isRecordNode(cur)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const t = cur["type"];
    if (typeof t === "string" && TS_TYPE_ONLY_NODE_TYPES.has(t)) continue;
    if (t === "WithStatement") return true;
    if (
      t === "Identifier" &&
      (cur["name"] === "eval" || cur["name"] === "Function")
    )
      return true;
    if (t === "MemberExpression" || t === "OptionalMemberExpression") {
      const propName = getStaticMemberPropertyName(cur);
      if (propName === "eval" || propName === "Function") return true;
    }
    if (
      t === "CallExpression" ||
      t === "OptionalCallExpression" ||
      t === "NewExpression"
    ) {
      const callee = unwrapDynamicCallee(cur["callee"]);
      if (isRecordNode(callee)) {
        const ct = callee["type"];
        if (
          ct === "Identifier" &&
          (callee["name"] === "eval" || callee["name"] === "Function")
        )
          return true;
        if (ct === "MemberExpression" || ct === "OptionalMemberExpression") {
          const propName = getStaticMemberPropertyName(callee);
          if (propName === "eval" || propName === "Function") return true;
        }
      }
    }
    for (const key of Rec.keys(cur)) {
      if (TS_AST_SKIP_KEYS.has(key)) continue;
      if (
        (t === "ObjectProperty" ||
          t === "ObjectMethod" ||
          t === "ClassProperty" ||
          t === "ClassMethod") &&
        key === "key" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "MemberExpression" || t === "OptionalMemberExpression") &&
        key === "property" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "LabeledStatement" ||
          t === "BreakStatement" ||
          t === "ContinueStatement") &&
        key === "label"
      )
        continue;
      const val = cur[key];
      if (Arr.isArray(val)) {
        for (const item of val) stack.push(item);
      } else if (isRecordNode(val)) {
        stack.push(val);
      }
    }
  }
  return false;
};

const hasUnsafeIdentifierReference = (
  program: AstNode,
  targetName: string,
  declarationNode: AstNode
): boolean => {
  const stack: Array<unknown> = [program];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!isRecordNode(cur)) continue;
    if (cur === declarationNode) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const t = cur["type"];
    if (
      t === "TSTypeAliasDeclaration" ||
      t === "TSInterfaceDeclaration" ||
      t === "TSTypeParameterDeclaration" ||
      t === "TSTypeParameterInstantiation" ||
      t === "ImportSpecifier" ||
      t === "ExportSpecifier" ||
      t === "ImportDefaultSpecifier" ||
      t === "ImportNamespaceSpecifier"
    )
      continue;
    if (t === "Identifier" && cur["name"] === targetName) return true;
    for (const key of Rec.keys(cur)) {
      if (TS_AST_SKIP_KEYS.has(key)) continue;
      if (
        (t === "ObjectProperty" ||
          t === "ObjectMethod" ||
          t === "ClassProperty" ||
          t === "ClassMethod") &&
        key === "key" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "MemberExpression" || t === "OptionalMemberExpression") &&
        key === "property" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "LabeledStatement" ||
          t === "BreakStatement" ||
          t === "ContinueStatement") &&
        key === "label"
      )
        continue;
      const val = cur[key];
      if (Arr.isArray(val)) {
        for (const item of val) stack.push(item);
      } else if (isRecordNode(val)) {
        stack.push(val);
      }
    }
  }
  return false;
};

const unwrapTsExpr = (
  node: unknown,
  allowObjectFreeze: boolean
): Result.Result<unknown, ExtractionError> => {
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32)
      return extFail("unparseable-expression", "Excessive expression nesting");
    const t = cur["type"];
    if (t === "ParenthesizedExpression" || t === "TSSatisfiesExpression") {
      cur = cur["expression"];
      continue;
    }
    if (t === "TSAsExpression") {
      const ta = cur["typeAnnotation"];
      if (
        isRecordNode(ta) &&
        ta["type"] === "TSTypeReference" &&
        isRecordNode(ta["typeName"]) &&
        ta["typeName"]["type"] === "Identifier" &&
        ta["typeName"]["name"] === "const"
      ) {
        cur = cur["expression"];
        continue;
      }
      return extFail(
        "unparseable-expression",
        "Unsafe TypeScript type assertion in parity constant"
      );
    }
    if (allowObjectFreeze && isObjectFreezeCall(cur)) {
      const args = cur["arguments"];
      if (Arr.isArray(args)) cur = args[0];
      continue;
    }
    break;
  }
  return Result.succeed(cur);
};

export const tsSafetyOps = {
  hasUnsafeIdentifierReference,
  isDeeplyFrozenTsTableExpr,
  patternBindsIdentifier,
  unwrapTsExpr,
};
