import * as A from "effect/Array";
import * as Str from "effect/String";

import type * as C from "../../contract/index.ts";
import { jsChildren } from "../ast-walker.ts";
import type { LoaderRole, ScopeStack } from "../zero-magic-provenance.ts";
import {
  type AstNode,
  enumMembers,
  type ExprClass,
  isRec,
  tsStaticString,
  zmcSharedOps,
} from "./shared.ts";

const { listProp, makeSpanFromOffsets, strProp, tsRootIdent } = zmcSharedOps;

interface ParseErrorFirst {
  readonly pos?: number | undefined;
  readonly message: string;
}

export interface TsInspectDeps {
  readonly file: string;
  readonly source: string;
  readonly language: "typescript" | "javascript";
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly starts: ReadonlyArray<number>;
  readonly settled: Set<unknown>;
  readonly scopes: ScopeStack;
  readonly classifyNumericRaw: (
    raw: string,
    lang: "ts" | "rust",
    allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
  ) => ExprClass;
  readonly classifyExpr: (node: unknown) => ExprClass;
  readonly emit: (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    contextName: string | undefined,
    message: string
  ) => void;
  readonly textOf: (node: AstNode) => string;
  readonly inspectExpr: (node: unknown, ctxName: string | undefined) => void;
  readonly inspectCallee: (
    callee: unknown,
    ctxName: string | undefined
  ) => void;
  readonly inspectKey: (owner: AstNode, ctxName: string | undefined) => void;
  readonly inspectPattern: (root: unknown, ctxName: string | undefined) => void;
  readonly inspectFunction: (fn: AstNode, fnName: string | undefined) => void;
  readonly inspectStatement: (
    stmt: unknown,
    ctxName: string | undefined
  ) => void;
  readonly inspectStatements: (
    stmts: ReadonlyArray<unknown>,
    ctxName: string | undefined
  ) => void;
  readonly leaveScope: (owner: AstNode) => void;
}

export const tsParseErrorFinding = (input: {
  readonly file: string;
  readonly source: string;
  readonly language: "typescript" | "javascript";
  readonly starts: ReadonlyArray<number>;
  readonly first: ParseErrorFirst | undefined;
}): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const pos = input.first?.pos ?? 0;
  const span = makeSpanFromOffsets(
    input.starts,
    pos,
    Math.min(input.source.length, pos + 1)
  );
  const msg = input.first !== undefined ? input.first.message : "syntax error";
  return [
    {
      code: "unparseable-source",
      file: input.file,
      span,
      line: span.line,
      column: span.column,
      expression: "<syntax-error>",
      category: "syntax-or-target",
      message: `Unparseable ${input.language} source: ${msg}`,
    },
  ];
};

const inspectTsNumericLiteral = (
  deps: TsInspectDeps,
  node: AstNode,
  rawNum: string,
  ctxName: string | undefined
): void => {
  deps.settled.add(node);
  const cls = deps.classifyNumericRaw(
    rawNum,
    "ts",
    deps.policy.allowedTrivialIdentities
  );
  if (cls.kind === "magic") {
    deps.emit(
      node,
      cls.code,
      ctxName,
      cls.code === "obfuscated-constant-expression"
        ? `Obfuscated numeric literal ${deps.textOf(node)} in declared money/risk math path`
        : `Hardcoded numeric constant ${deps.textOf(node)} in declared money/risk math path`
    );
  }
};

const inspectTsUnaryNegLiteral = (
  deps: TsInspectDeps,
  node: AstNode,
  ctxName: string | undefined
): void => {
  const cls = deps.classifyExpr(node);
  if (cls.kind === "magic") {
    deps.emit(
      node,
      cls.code,
      ctxName,
      cls.code === "obfuscated-constant-expression"
        ? `Obfuscated unary numeric constant ${deps.textOf(node)} in declared money/risk math path`
        : `Hardcoded negative constant ${deps.textOf(node)} in declared money/risk math path`
    );
  }
};

const inspectTsUnaryRest = (
  deps: TsInspectDeps,
  node: AstNode,
  op: string,
  arg: unknown,
  ctxName: string | undefined
): void => {
  if (op === "-" || op === "+" || op === "~") {
    const cls = deps.classifyExpr(node);
    if (cls.kind === "magic") {
      deps.emit(
        node,
        cls.code,
        ctxName,
        `Obfuscated unary constant expression ${deps.textOf(node)} in declared money/risk math path`
      );
      return;
    }
  }
  deps.inspectExpr(arg, ctxName);
};

const inspectTsBinaryRemainder = (
  deps: TsInspectDeps,
  node: AstNode,
  op: string,
  ctxName: string | undefined
): void => {
  deps.inspectExpr(node["left"], ctxName);
  if (op === "instanceof") deps.inspectCallee(node["right"], ctxName);
  else deps.inspectExpr(node["right"], ctxName);
};

const inspectTsFoldOperands = (
  deps: TsInspectDeps,
  node: AstNode,
  l: ExprClass,
  r: ExprClass,
  ctxName: string | undefined
): void => {
  if (
    l.kind === "magic" &&
    (l.code === "untrusted-config-source" ||
      l.code === "aliased-magic-constant")
  )
    deps.inspectExpr(node["left"], ctxName);
  if (
    r.kind === "magic" &&
    (r.code === "untrusted-config-source" ||
      r.code === "aliased-magic-constant")
  )
    deps.inspectExpr(node["right"], ctxName);
};

const inspectTsCoerceFirst = (
  deps: TsInspectDeps,
  node: AstNode,
  first: unknown,
  ctxName: string | undefined
): boolean => {
  const fc = deps.classifyExpr(first);
  if (fc.kind === "magic") {
    if (
      fc.code === "aliased-magic-constant" ||
      fc.code === "untrusted-config-source"
    ) {
      deps.inspectExpr(first, ctxName);
      return true;
    }
    deps.emit(
      node,
      "obfuscated-constant-expression",
      ctxName,
      `Obfuscated constant coercion ${deps.textOf(node)} in declared money/risk math path`
    );
    return true;
  }
  return false;
};

const inspectTsMathCall = (
  deps: TsInspectDeps,
  node: AstNode,
  calleeName: string,
  args: ReadonlyArray<unknown>,
  ctxName: string | undefined
): boolean => {
  if (Str.startsWith("Math.")(calleeName) && args.length > 0) {
    const allConst = A.every(args, (a) => {
      const c = deps.classifyExpr(a);
      return c.kind === "trivial" || c.kind === "magic";
    });
    if (allConst) {
      deps.emit(
        node,
        "obfuscated-constant-expression",
        ctxName,
        `Constant-folded math call ${deps.textOf(node)} in declared money/risk math path`
      );
      return true;
    }
  }
  return false;
};

export const tsMemberPropName = (node: AstNode): string | undefined => {
  if (node["computed"] === true) return tsStaticString(node["property"]);
  if (isRec(node["property"])) return strProp(node["property"], "name");
  return undefined;
};

const inspectTsMemberRest = (
  deps: TsInspectDeps,
  node: AstNode,
  ctxName: string | undefined
): void => {
  const root = tsRootIdent(node["object"]);
  if (root !== undefined) {
    const b = deps.scopes.kind(root);
    if (b === "shadowed-config") {
      deps.emit(
        node,
        "untrusted-config-source",
        ctxName ?? deps.textOf(node),
        `Property read ${deps.textOf(node)} from locally shadowed config/state object`
      );
      if (node["computed"] === true)
        deps.inspectExpr(node["property"], ctxName);
      return;
    }
    if (b === "magic") {
      deps.emit(
        node,
        "aliased-magic-constant",
        ctxName ?? deps.textOf(node),
        `Property read ${deps.textOf(node)} from local magic-constant binding`
      );
      if (node["computed"] === true)
        deps.inspectExpr(node["property"], ctxName);
      return;
    }
  }
  deps.inspectExpr(node["object"], ctxName);
  if (node["computed"] === true) deps.inspectExpr(node["property"], ctxName);
};

const inspectTsExprTail = (
  deps: TsInspectDeps,
  node: AstNode,
  t: string,
  ctxName: string | undefined
): void => {
  if (t === "ObjectPattern" || t === "ArrayPattern") {
    deps.inspectPattern(node, ctxName);
    return;
  }
  if (t === "ClassExpression") {
    deps.inspectStatement(node, ctxName);
    return;
  }
  if (t === "FunctionExpression" || t === "ArrowFunctionExpression") {
    const fnName = isRec(node["id"]) ? strProp(node["id"], "name") : ctxName;
    deps.inspectFunction(node, fnName);
    return;
  }
  if (t === "ObjectExpression") {
    for (const prop of listProp(node, "properties")) {
      if (!isRec(prop)) continue;
      if (prop["type"] === "SpreadElement") {
        deps.inspectExpr(prop["argument"], ctxName);
        continue;
      }
      const keyNode = prop["key"];
      const keyName =
        isRec(keyNode) && keyNode["type"] === "Identifier"
          ? strProp(keyNode, "name")
          : undefined;
      deps.inspectKey(prop, ctxName);
      deps.inspectExpr(prop["value"], keyName ?? ctxName);
    }
    return;
  }
  if (t === "ArrayExpression") {
    for (const el of listProp(node, "elements")) deps.inspectExpr(el, ctxName);
    return;
  }
  if (t === "NewExpression") {
    deps.inspectCallee(node["callee"], ctxName);
    for (const a of listProp(node, "arguments")) deps.inspectExpr(a, ctxName);
    return;
  }
  if (t === "TemplateLiteral") {
    for (const ex of listProp(node, "expressions"))
      deps.inspectExpr(ex, ctxName);
    return;
  }
  for (const child of jsChildren(node)) deps.inspectExpr(child, ctxName);
};

const inspectTsEnum = (
  deps: TsInspectDeps,
  stmt: AstNode,
  ctxName: string | undefined
): void => {
  const enumName = isRec(stmt["id"]) ? strProp(stmt["id"], "name") : ctxName;
  for (const member of enumMembers(stmt)) {
    if (!isRec(member)) continue;
    if (member["computed"] === true) deps.inspectExpr(member["id"], enumName);
    const mName = isRec(member["id"])
      ? (strProp(member["id"], "name") ?? enumName)
      : enumName;
    if (member["initializer"] !== null && member["initializer"] !== undefined)
      deps.inspectExpr(member["initializer"], mName);
  }
};

const inspectTsStmtTail = (
  deps: TsInspectDeps,
  stmt: AstNode,
  t: string,
  ctxName: string | undefined
): void => {
  if (t === "BlockStatement") {
    deps.scopes.push();
    deps.inspectStatements(listProp(stmt, "body"), ctxName);
    deps.leaveScope(stmt);
    return;
  }
  if (t === "ReturnStatement") {
    deps.inspectExpr(stmt["argument"], ctxName);
    return;
  }
  if (t === "IfStatement") {
    deps.inspectExpr(stmt["test"], ctxName);
    deps.inspectStatement(stmt["consequent"], ctxName);
    deps.inspectStatement(stmt["alternate"], ctxName);
    return;
  }
  if (t === "ForStatement") {
    deps.scopes.push();
    deps.inspectStatement(stmt["init"], ctxName);
    deps.inspectExpr(stmt["test"], ctxName);
    deps.inspectExpr(stmt["update"], ctxName);
    deps.inspectStatement(stmt["body"], ctxName);
    deps.leaveScope(stmt);
    return;
  }
  if (t === "WhileStatement" || t === "DoWhileStatement") {
    deps.inspectExpr(stmt["test"], ctxName);
    deps.inspectStatement(stmt["body"], ctxName);
    return;
  }
  if (t === "ThrowStatement") {
    deps.inspectExpr(stmt["argument"], ctxName);
    return;
  }
  if (t === "LabeledStatement") {
    deps.inspectStatement(stmt["body"], ctxName);
    return;
  }
  if (
    t === "BreakStatement" ||
    t === "ContinueStatement" ||
    t === "TSImportEqualsDeclaration"
  )
    return;
  deps.inspectExpr(stmt, ctxName);
};

const refuseProps = (
  pat: AstNode,
  role: LoaderRole | undefined,
  ctxName: string | undefined,
  refuseOpaqueKeys: (
    p: unknown,
    r: LoaderRole | undefined,
    c: string | undefined
  ) => void,
  onProp: (prop: AstNode) => void
): void => {
  for (const prop of listProp(pat, "properties")) {
    if (!isRec(prop)) continue;
    if (prop["type"] === "RestElement") {
      refuseOpaqueKeys(prop, role, ctxName);
      continue;
    }
    onProp(prop);
  }
};

const patRoleRest = (
  pat: AstNode,
  t: string | undefined,
  role: LoaderRole | undefined,
  pr: (
    p: unknown,
    r: LoaderRole | undefined
  ) => ReadonlyArray<readonly [string, LoaderRole | undefined]>,
  onProp: (
    prop: AstNode
  ) => ReadonlyArray<readonly [string, LoaderRole | undefined]>
): ReadonlyArray<readonly [string, LoaderRole | undefined]> => {
  if (t === "AssignmentPattern") return pr(pat["left"], role);
  if (t === "RestElement") return pr(pat["argument"], role);
  return A.flatMap(listProp(pat, "properties"), (prop) => {
    if (!isRec(prop)) return [];
    if (prop["type"] === "RestElement") return pr(prop, role);
    return onProp(prop);
  });
};

export const tsInspectOps = {
  inspectTsBinaryRemainder,
  inspectTsCoerceFirst,
  inspectTsEnum,
  inspectTsExprTail,
  inspectTsFoldOperands,
  inspectTsMathCall,
  inspectTsMemberRest,
  inspectTsNumericLiteral,
  inspectTsStmtTail,
  inspectTsUnaryNegLiteral,
  inspectTsUnaryRest,
  patRoleRest,
  refuseProps,
};
