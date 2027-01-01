import * as A from "effect/Array";

import {
  type AstWalkControl,
  classifyWithPreset,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "./ast-walker.ts";
import * as X from "./obligation-syntax.ts";
import type { AstNode } from "./obligation-values.ts";

export {
  applyEffectApi,
  applyImport,
  consoleLogRoot,
  type ConvertAction,
  convertAction,
  type EffectApiContext,
  evalYieldValue,
  hasAnyCoercionKey,
  hasCallableCoercionHook,
  hasTapeArgIn,
  isActiveForwardedTape,
  isPlainRoam,
  isRegexOverridePossible,
  joinEffects,
  runBlock,
  runHoist,
  runSwitch,
  spreadChoiceObject,
  tryRegexLiteralExec,
} from "./obligation-runtime-helpers.ts";

export const canTriggerObligation = (program: AstNode): boolean =>
  X.findUnhandledObligationNodes(program).length > 0 ||
  (X.hasObligationTrigger(program) &&
    (X.mentions({ program, names: X.TRIGGERS }) || X.statesTape(program)));

const isOwnArgumentsScope = (type: string): boolean =>
  type === "FunctionDeclaration" ||
  type === "FunctionExpression" ||
  type === "ObjectMethod" ||
  type === "ClassMethod";

const ARGUMENTS_WALKER_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    "BreakStatement",
    "ClassMethod",
    "ContinueStatement",
    "ExportSpecifier",
    "FunctionDeclaration",
    "FunctionExpression",
    "Identifier",
    "ImportDefaultSpecifier",
    "ImportNamespaceSpecifier",
    "ImportSpecifier",
    "LabeledStatement",
    "MemberExpression",
    "MethodDefinition",
    "ObjectMethod",
    "Property",
    "PropertyDefinition",
  ],
  preset: TS_JS_WALKER_PRESET,
});

const usesArguments = (root: AstNode): boolean => {
  let found = false;
  const scan = (node: unknown): boolean => {
    if (found || !X.isNode(node)) return found;
    const result = walkAst({
      adapter: X.OBLIGATION_RUNTIME_ADAPTER,
      classification: ARGUMENTS_WALKER_CLASSIFICATION,
      onHandled: (cur): AstWalkControl => {
        if (found) return "stop";
        const type = X.typeOf(cur);
        if (cur !== root && isOwnArgumentsScope(type)) {
          if (cur["computed"] === true && scan(cur["key"])) found = true;
          return "stop";
        }
        if (type === "Identifier") {
          if (X.textOf(cur, "name") === "arguments") found = true;
          return "stop";
        }
        if (type === "MemberExpression" && cur["computed"] !== true) {
          if (scan(cur["object"])) found = true;
          return "stop";
        }
        if (
          (type === "Property" ||
            type === "PropertyDefinition" ||
            type === "MethodDefinition") &&
          cur["computed"] !== true &&
          cur["shorthand"] !== true
        ) {
          if (scan(cur["value"])) found = true;
          return "stop";
        }
        if (type === "LabeledStatement") {
          if (scan(cur["body"])) found = true;
          return "stop";
        }
        if (
          type === "BreakStatement" ||
          type === "ContinueStatement" ||
          type === "ImportSpecifier" ||
          type === "ImportDefaultSpecifier" ||
          type === "ImportNamespaceSpecifier" ||
          type === "ExportSpecifier"
        )
          return "stop";
        return "continue";
      },
      root: node,
    });
    if (!result.ok) found = true;
    return found;
  };
  return scan(root);
};

const blockLexicalNames = (
  statements: ReadonlyArray<unknown>
): ReadonlyArray<string> => {
  const names: Array<string> = [];
  for (const raw of statements) {
    if (!X.isNode(raw)) continue;
    const type = X.typeOf(raw);
    if (type === "VariableDeclaration" && raw["kind"] !== "var") {
      for (const d of X.nodesOf(raw, "declarations"))
        if (X.isNode(d)) names.push(...X.patternNames(d["id"]));
    } else if (type === "ClassDeclaration" || type === "FunctionDeclaration") {
      names.push(...X.patternNames(raw["id"]));
    }
  }
  return names;
};

const collectReferencedNames = (
  program: AstNode
): { readonly refs: ReadonlySet<string>; readonly hasUnhandled: boolean } => {
  const refs = new Set<string>();
  let hasUnhandled = false;
  const extend = (
    shadowed: ReadonlySet<string>,
    names: ReadonlyArray<string>
  ): ReadonlySet<string> => {
    if (names.length === 0) return shadowed;
    const next = new Set(shadowed);
    for (const name of names) if (name !== "") next.add(name);
    return next;
  };
  const visitPattern = (raw: unknown, shadowed: ReadonlySet<string>): void => {
    if (!X.isNode(raw)) return;
    const node = X.unwrap(raw);
    if (!X.isNode(node)) return;
    if (!X.isClassifiedObligationNode(node)) {
      hasUnhandled = true;
      return;
    }
    const type = X.typeOf(node);
    if (type === "Identifier") return;
    if (type === "AssignmentPattern") {
      visitPattern(node["left"], shadowed);
      visit(node["right"], shadowed);
      return;
    }
    if (type === "RestElement") {
      visitPattern(node["argument"], shadowed);
      return;
    }
    if (type === "TSParameterProperty") {
      visitPattern(node["parameter"], shadowed);
      return;
    }
    if (type === "ArrayPattern") {
      for (const el of X.nodesOf(node, "elements")) visitPattern(el, shadowed);
      return;
    }
    if (type === "ObjectPattern") {
      for (const prop of X.nodesOf(node, "properties")) {
        if (!X.isNode(prop)) continue;
        if (!X.isClassifiedObligationNode(prop)) {
          hasUnhandled = true;
          continue;
        }
        if (prop["computed"] === true) visit(prop["key"], shadowed);
        visitPattern(prop["value"] ?? prop["argument"], shadowed);
      }
      return;
    }
    visit(node, shadowed);
  };
  const visit = (
    raw: unknown,
    shadowed: ReadonlySet<string>,
    shadowSelfId = true
  ): void => {
    if (A.isArray(raw)) {
      for (const item of raw) visit(item, shadowed);
      return;
    }
    if (!X.isNode(raw)) return;
    const node = raw;
    if (!X.isClassifiedObligationNode(node)) {
      hasUnhandled = true;
      return;
    }
    const type = X.typeOf(node);
    if (type === "Identifier") {
      const name = X.textOf(node, "name");
      if (!shadowed.has(name)) refs.add(name);
      return;
    }
    if (type === "MemberExpression" && node["computed"] !== true) {
      visit(node["object"], shadowed);
      return;
    }
    if (
      (type === "Property" ||
        type === "PropertyDefinition" ||
        type === "MethodDefinition") &&
      node["computed"] !== true &&
      node["shorthand"] !== true
    ) {
      visit(node["value"], shadowed);
      return;
    }
    if (
      type === "ImportSpecifier" ||
      type === "ImportDefaultSpecifier" ||
      type === "ImportNamespaceSpecifier"
    )
      return;
    if (type === "ExportSpecifier") {
      visit(node["local"], shadowed);
      return;
    }
    if (type === "ExportNamedDeclaration") {
      const decl = X.unwrap(node["declaration"]);
      if (X.isNode(decl) && X.typeOf(decl) === "FunctionDeclaration") {
        visit(decl, shadowed, false);
      } else if (X.isNode(decl) && X.typeOf(decl) === "VariableDeclaration") {
        for (const d of X.nodesOf(decl, "declarations")) {
          if (!X.isNode(d)) continue;
          visitPattern(d["id"], shadowed);
          const init = X.unwrap(d["init"]);
          visit(init, shadowed, !(X.isNode(init) && X.isFunction(init)));
        }
      } else {
        visit(decl, shadowed);
      }
      for (const spec of X.nodesOf(node, "specifiers")) visit(spec, shadowed);
      return;
    }
    if (type === "ExportDefaultDeclaration") {
      const decl = X.unwrap(node["declaration"]);
      visit(decl, shadowed, !(X.isNode(decl) && X.isFunction(decl)));
      return;
    }
    if (type === "VariableDeclarator") {
      visitPattern(node["id"], shadowed);
      visit(node["init"], shadowed);
      return;
    }
    if (X.isFunction(node)) {
      const selfNames =
        shadowSelfId && type === "FunctionExpression"
          ? X.patternNames(node["id"])
          : [];
      const inner = extend(shadowed, [
        ...selfNames,
        ...A.flatMap(X.nodesOf(node, "params"), X.patternNames),
        ...(X.isNode(node["body"]) ? X.hoistedVars(node["body"]) : []),
      ]);
      for (const p of X.nodesOf(node, "params")) visitPattern(p, inner);
      visit(node["body"], inner);
      return;
    }
    if (type === "ClassDeclaration" || type === "ClassExpression") {
      const inner =
        type === "ClassExpression"
          ? extend(shadowed, X.patternNames(node["id"]))
          : shadowed;
      visit(node["superClass"], inner);
      visit(node["body"], inner);
      return;
    }
    if (type === "BlockStatement") {
      const inner = extend(
        shadowed,
        blockLexicalNames(X.nodesOf(node, "body"))
      );
      for (const stmt of X.nodesOf(node, "body")) visit(stmt, inner);
      return;
    }
    if (type === "CatchClause") {
      const inner = extend(shadowed, X.patternNames(node["param"]));
      visitPattern(node["param"], inner);
      visit(node["body"], inner);
      return;
    }
    if (
      type === "ForStatement" ||
      type === "ForInStatement" ||
      type === "ForOfStatement"
    ) {
      const init = type === "ForStatement" ? node["init"] : node["left"];
      const names: Array<string> = [];
      if (
        X.isNode(init) &&
        X.typeOf(init) === "VariableDeclaration" &&
        init["kind"] !== "var"
      ) {
        for (const d of X.nodesOf(init, "declarations"))
          if (X.isNode(d)) names.push(...X.patternNames(d["id"]));
      }
      const inner = extend(shadowed, names);
      for (const child of X.childrenOf(node)) visit(child, inner);
      return;
    }
    if (type === "LabeledStatement") {
      visit(node["body"], shadowed);
      return;
    }
    if (type === "BreakStatement" || type === "ContinueStatement") return;
    for (const child of X.childrenOf(node)) visit(child, shadowed);
  };
  visit(program, new Set());
  return { refs, hasUnhandled };
};

export const collectExportedFunctions = (
  program: AstNode
): ReadonlySet<AstNode> => {
  const { refs, hasUnhandled } = collectReferencedNames(program);
  if (hasUnhandled) return new Set();
  const out = new Set<AstNode>();
  const addIfUnreferenced = (
    fn: AstNode,
    names: ReadonlyArray<string>
  ): void => {
    if (usesArguments(fn)) return;
    if (A.some(names, (n) => n !== "" && refs.has(n))) return;
    out.add(fn);
  };
  const recordDecl = (decl: unknown): void => {
    if (!X.isNode(decl)) return;
    const type = X.typeOf(decl);
    if (type === "FunctionDeclaration") {
      addIfUnreferenced(decl, X.patternNames(decl["id"]));
      return;
    }
    if (type !== "VariableDeclaration") return;
    for (const d of X.nodesOf(decl, "declarations")) {
      if (!X.isNode(d)) continue;
      const init = X.unwrap(d["init"]);
      if (!X.isFunction(init)) continue;
      addIfUnreferenced(init, [
        ...X.patternNames(d["id"]),
        ...X.patternNames(init["id"]),
      ]);
    }
  };
  for (const raw of X.nodesOf(program, "body")) {
    if (!X.isNode(raw)) continue;
    const type = X.typeOf(raw);
    if (type === "ExportNamedDeclaration") recordDecl(raw["declaration"]);
    else if (type === "ExportDefaultDeclaration") {
      const decl = X.unwrap(raw["declaration"]);
      if (X.isFunction(decl))
        addIfUnreferenced(decl, X.patternNames(decl["id"]));
    }
  }
  return out;
};
