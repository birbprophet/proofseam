import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

export const parseTypeScript = (src: string) =>
  parse(src, {
    sourceType: "module",
    plugins: ["typescript"],
    tokens: true,
  });

const AST_SKIP_KEYS: ReadonlySet<string> = new Set([
  "loc",
  "start",
  "end",
  "extra",
  "tokens",
  "comments",
]);

type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };
type AstNode = Record<string, AstVal>;

export const isAstNode = (value: unknown): value is AstNode =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const isStringRawTag = (tag: unknown): boolean =>
  isAstNode(tag) &&
  tag.type === "MemberExpression" &&
  tag.computed === false &&
  isAstNode(tag.object) &&
  tag.object.type === "Identifier" &&
  tag.object.name === "String" &&
  isAstNode(tag.property) &&
  tag.property.type === "Identifier" &&
  tag.property.name === "raw";

const unwrapExpression = (node: unknown): unknown => {
  let current = node;
  while (isAstNode(current)) {
    if (
      current.type === "ParenthesizedExpression" ||
      current.type === "TSAsExpression" ||
      current.type === "TSSatisfiesExpression" ||
      current.type === "TSTypeAssertion"
    ) {
      current = current.expression;
      continue;
    }
    break;
  }
  return current;
};

const readTemplateQuasi = (elem: unknown, useRaw: boolean): string => {
  if (
    !isAstNode(elem) ||
    elem.type !== "TemplateElement" ||
    !isAstNode(elem.value)
  ) {
    throw new Error("invalid template element AST node");
  }
  if (useRaw) {
    if (typeof elem.value.raw !== "string") {
      throw new Error("invalid raw value in tagged template literal");
    }
    return elem.value.raw;
  }
  if (typeof elem.value.cooked !== "string") {
    throw new Error("invalid or null cooked value in template literal");
  }
  return elem.value.cooked;
};

const readMemberPropertyName = (member: AstNode): string | undefined => {
  if (member.computed === true) {
    return isAstNode(member.property) &&
      member.property.type === "StringLiteral" &&
      typeof member.property.value === "string"
      ? member.property.value
      : undefined;
  }
  return isAstNode(member.property) &&
    member.property.type === "Identifier" &&
    typeof member.property.name === "string"
    ? member.property.name
    : undefined;
};

const DYNAMIC_STRING_METHODS: ReadonlySet<string> = new Set([
  "join",
  "concat",
  "replace",
  "replaceAll",
  "slice",
  "substring",
  "substr",
  "repeat",
  "split",
]);

const GLOBAL_OBJECT_NAMES: ReadonlySet<string> = new Set([
  "globalThis",
  "window",
  "self",
]);

const EFFECT_NS_ALLOWED_METHODS: ReadonlyMap<
  string,
  ReadonlySet<string>
> = new Map([
  ["effect/Array", new Set(["join"])],
  ["effect/String", new Set(["slice", "split"])],
]);

const collectEffectNamespaceImports = (
  program: unknown
): ReadonlyMap<string, string> => {
  const imports = new Map<string, string>();
  const shadowed = new Set<string>();
  if (!isAstNode(program) || !Arr.isArray(program.body)) {
    return imports;
  }
  for (const stmt of program.body) {
    if (!isAstNode(stmt)) {
      continue;
    }
    if (
      stmt.type === "ImportDeclaration" &&
      isAstNode(stmt.source) &&
      typeof stmt.source.value === "string" &&
      EFFECT_NS_ALLOWED_METHODS.has(stmt.source.value) &&
      Arr.isArray(stmt.specifiers)
    ) {
      for (const spec of stmt.specifiers) {
        if (
          isAstNode(spec) &&
          spec.type === "ImportNamespaceSpecifier" &&
          isAstNode(spec.local) &&
          spec.local.type === "Identifier" &&
          typeof spec.local.name === "string"
        ) {
          imports.set(spec.local.name, stmt.source.value);
        }
      }
    }
  }
  const checkPattern = (pattern: unknown): void => {
    if (!isAstNode(pattern)) {
      return;
    }
    if (pattern.type === "Identifier" && typeof pattern.name === "string") {
      shadowed.add(pattern.name);
      return;
    }
    if (pattern.type === "AssignmentPattern") {
      checkPattern(pattern.left);
      return;
    }
    if (pattern.type === "RestElement") {
      checkPattern(pattern.argument);
      return;
    }
    if (pattern.type === "ArrayPattern" && Arr.isArray(pattern.elements)) {
      for (const el of pattern.elements) {
        checkPattern(el);
      }
      return;
    }
    if (pattern.type === "ObjectPattern" && Arr.isArray(pattern.properties)) {
      for (const prop of pattern.properties) {
        if (!isAstNode(prop)) {
          continue;
        }
        if (prop.type === "RestElement") {
          checkPattern(prop.argument);
        } else if (prop.type === "ObjectProperty") {
          checkPattern(prop.value);
        }
      }
    }
  };
  const walkShadows = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) {
        walkShadows(item);
      }
      return;
    }
    if (!isAstNode(node)) {
      return;
    }
    if (node.type === "VariableDeclarator") {
      checkPattern(node.id);
    } else if (
      node.type === "FunctionDeclaration" ||
      node.type === "FunctionExpression" ||
      node.type === "ArrowFunctionExpression" ||
      node.type === "ClassMethod" ||
      node.type === "ObjectMethod"
    ) {
      if (isAstNode(node.id) && node.id.type === "Identifier") {
        checkPattern(node.id);
      }
      if (Arr.isArray(node.params)) {
        for (const param of node.params) {
          checkPattern(param);
        }
      }
    } else if (node.type === "ClassDeclaration") {
      if (isAstNode(node.id) && node.id.type === "Identifier") {
        checkPattern(node.id);
      }
    } else if (node.type === "CatchClause") {
      checkPattern(node.param);
    }
    for (const [key, value] of Rec.toEntries(node)) {
      if (AST_SKIP_KEYS.has(key)) {
        continue;
      }
      walkShadows(value);
    }
  };
  walkShadows(program);
  for (const name of shadowed) {
    imports.delete(name);
  }
  return imports;
};

const unwrapGlobalMember = (node: unknown): unknown => {
  const unwrapped = unwrapExpression(node);
  if (
    isAstNode(unwrapped) &&
    (unwrapped.type === "MemberExpression" ||
      unwrapped.type === "OptionalMemberExpression")
  ) {
    const obj = unwrapExpression(unwrapped.object);
    const prop = readMemberPropertyName(unwrapped);
    if (
      isAstNode(obj) &&
      obj.type === "Identifier" &&
      typeof obj.name === "string" &&
      GLOBAL_OBJECT_NAMES.has(obj.name) &&
      prop !== undefined
    ) {
      return { type: "Identifier", name: prop };
    }
  }
  return unwrapped;
};

const isUndefinedExpr = (rawNode: unknown): boolean => {
  const node = unwrapExpression(rawNode);
  if (!isAstNode(node)) {
    return false;
  }
  return (
    (node.type === "Identifier" && node.name === "undefined") ||
    (node.type === "UnaryExpression" && node.operator === "void")
  );
};

const isDynamicStringCall = (
  node: AstNode,
  effectNsImports: ReadonlyMap<string, string>
): string | undefined => {
  if (node.type === "NewExpression") {
    const callee = unwrapGlobalMember(node.callee);
    if (isAstNode(callee) && callee.type === "Identifier") {
      if (callee.name === "TextDecoder") {
        return "TextDecoder";
      }
    }
    return undefined;
  }
  if (
    node.type !== "CallExpression" &&
    node.type !== "OptionalCallExpression"
  ) {
    return undefined;
  }
  const callee = unwrapGlobalMember(node.callee);
  if (!isAstNode(callee)) {
    return undefined;
  }
  if (callee.type === "Identifier") {
    if (callee.name === "atob") {
      return "atob";
    }
    if (callee.name === "TextDecoder") {
      return "TextDecoder";
    }
    return undefined;
  }
  if (
    callee.type !== "MemberExpression" &&
    callee.type !== "OptionalMemberExpression"
  ) {
    return undefined;
  }
  const rawObj = unwrapExpression(callee.object);
  const obj = unwrapGlobalMember(callee.object);
  const prop = readMemberPropertyName(callee);
  if (prop === undefined) {
    return undefined;
  }
  if (isAstNode(obj) && obj.type === "Identifier") {
    if (
      obj.name === "String" &&
      (prop === "fromCharCode" || prop === "fromCodePoint")
    ) {
      return `String.${prop}`;
    }
    if (obj.name === "Buffer" && prop === "from") {
      return "Buffer.from";
    }
    if (obj.name === "Array" && prop === "from") {
      return "Array.from";
    }
    if (
      isAstNode(rawObj) &&
      rawObj.type === "Identifier" &&
      typeof rawObj.name === "string"
    ) {
      const moduleName = effectNsImports.get(rawObj.name);
      if (moduleName !== undefined) {
        const allowed = EFFECT_NS_ALLOWED_METHODS.get(moduleName);
        if (allowed !== undefined && allowed.has(prop)) {
          if (moduleName === "effect/Array" && prop === "join") {
            const args = Arr.isArray(node.arguments) ? node.arguments : [];
            const first =
              args[0] !== undefined ? unwrapExpression(args[0]) : undefined;
            if (isAstNode(first) && first.type === "ArrayExpression") {
              return "Arr.join";
            }
          }
          return undefined;
        }
      }
    }
  }
  if (
    (prop === "call" || prop === "apply") &&
    isAstNode(rawObj) &&
    (rawObj.type === "MemberExpression" ||
      rawObj.type === "OptionalMemberExpression")
  ) {
    const innerProp = readMemberPropertyName(rawObj);
    if (innerProp !== undefined && DYNAMIC_STRING_METHODS.has(innerProp)) {
      return `.${innerProp}.${prop}`;
    }
  }
  if (DYNAMIC_STRING_METHODS.has(prop)) {
    return `.${prop}`;
  }
  return undefined;
};

const evalStaticArrayJoin = (
  arrayNode: AstNode,
  sepNode: unknown,
  effectNsImports: ReadonlyMap<string, string>
): string | undefined => {
  if (!Arr.isArray(arrayNode.elements)) {
    return undefined;
  }
  let sep = ",";
  if (sepNode !== undefined && !isUndefinedExpr(sepNode)) {
    const evaluatedSep = evalStaticString(sepNode, effectNsImports);
    if (evaluatedSep === undefined) {
      return undefined;
    }
    sep = evaluatedSep;
  }
  const parts: Array<string> = [];
  for (const elem of arrayNode.elements) {
    if (elem === null || !isAstNode(elem) || elem.type === "SpreadElement") {
      return undefined;
    }
    const evaluated = evalStaticString(elem, effectNsImports);
    if (evaluated === undefined) {
      return undefined;
    }
    parts.push(evaluated);
  }
  return Arr.join(parts, sep);
};

const evalStaticString = (
  rawNode: unknown,
  effectNsImports: ReadonlyMap<string, string>
): string | undefined => {
  const node = unwrapExpression(rawNode);
  if (!isAstNode(node)) {
    return undefined;
  }
  if (node.type === "StringLiteral" && typeof node.value === "string") {
    return node.value;
  }
  if (node.type === "TemplateLiteral") {
    return evalTemplateStatic(node, false, effectNsImports);
  }
  if (node.type === "TaggedTemplateExpression") {
    if (!isStringRawTag(node.tag) || !isAstNode(node.quasi)) {
      return undefined;
    }
    return evalTemplateStatic(node.quasi, true, effectNsImports);
  }
  if (node.type === "BinaryExpression" && node.operator === "+") {
    const left = evalStaticString(node.left, effectNsImports);
    const right = evalStaticString(node.right, effectNsImports);
    return left !== undefined && right !== undefined ? left + right : undefined;
  }
  if (node.type === "CallExpression") {
    const callee = unwrapExpression(node.callee);
    if (
      isAstNode(callee) &&
      callee.type === "MemberExpression" &&
      callee.optional !== true
    ) {
      const prop = readMemberPropertyName(callee);
      const obj = unwrapExpression(callee.object);
      const args = Arr.isArray(node.arguments) ? node.arguments : [];
      if (
        prop === "join" &&
        isAstNode(obj) &&
        obj.type === "ArrayExpression" &&
        args.length <= 1
      ) {
        if (
          args.length === 1 &&
          isAstNode(args[0]) &&
          args[0].type === "SpreadElement"
        ) {
          return undefined;
        }
        return evalStaticArrayJoin(obj, args[0], effectNsImports);
      }
      if (
        prop === "join" &&
        isAstNode(obj) &&
        obj.type === "Identifier" &&
        typeof obj.name === "string" &&
        effectNsImports.get(obj.name) === "effect/Array" &&
        args.length === 2
      ) {
        const arrArg = unwrapExpression(args[0]);
        if (isAstNode(arrArg) && arrArg.type === "ArrayExpression") {
          const sepArg = args[1];
          if (isAstNode(sepArg) && sepArg.type === "SpreadElement") {
            return undefined;
          }
          const evaluatedSep = evalStaticString(sepArg, effectNsImports);
          if (evaluatedSep === undefined) {
            return undefined;
          }
          return evalStaticArrayJoin(arrArg, sepArg, effectNsImports);
        }
      }
      if (prop === "concat") {
        const base = evalStaticString(obj, effectNsImports);
        if (base === undefined) {
          return undefined;
        }
        let acc = base;
        for (const arg of args) {
          if (isAstNode(arg) && arg.type === "SpreadElement") {
            return undefined;
          }
          const part = evalStaticString(arg, effectNsImports);
          if (part === undefined) {
            return undefined;
          }
          acc += part;
        }
        return acc;
      }
    }
  }
  return undefined;
};

const evalTemplateStatic = (
  node: AstNode,
  useRaw: boolean,
  effectNsImports: ReadonlyMap<string, string>
): string | undefined => {
  const quasis = Arr.isArray(node.quasis) ? node.quasis : [];
  const expressions = Arr.isArray(node.expressions) ? node.expressions : [];
  let out = "";
  for (let i = 0; i < quasis.length; i += 1) {
    out += readTemplateQuasi(quasis[i], useRaw);
    if (i < expressions.length) {
      const value = evalStaticString(expressions[i], effectNsImports);
      if (value === undefined) {
        return undefined;
      }
      out += value;
    }
  }
  return out;
};

const flattenPlus = (node: unknown, out: Array<unknown>): void => {
  const unwrapped = unwrapExpression(node);
  if (
    isAstNode(unwrapped) &&
    unwrapped.type === "BinaryExpression" &&
    unwrapped.operator === "+"
  ) {
    flattenPlus(unwrapped.left, out);
    flattenPlus(unwrapped.right, out);
    return;
  }
  out.push(node);
};

export const extractEmbeddedLeanChunks = (
  program: unknown
): ReadonlyArray<string> => {
  const chunks: Array<string> = [];
  const effectNsImports = collectEffectNamespaceImports(program);

  const emitTemplate = (node: AstNode, useRaw: boolean): void => {
    const quasis = Arr.isArray(node.quasis) ? node.quasis : [];
    const expressions = Arr.isArray(node.expressions) ? node.expressions : [];
    let buf = "";
    const dynamicExprs: Array<unknown> = [];
    for (let i = 0; i < quasis.length; i += 1) {
      buf += readTemplateQuasi(quasis[i], useRaw);
      if (i < expressions.length) {
        const expr = expressions[i];
        const evaluated = evalStaticString(expr, effectNsImports);
        if (evaluated !== undefined) {
          buf += evaluated;
        } else {
          buf += " __proofseam_interp__ ";
          dynamicExprs.push(expr);
        }
      }
    }
    if (buf.length > 0) {
      chunks.push(buf);
    }
    for (const expr of dynamicExprs) {
      visit(expr);
    }
  };

  const visit = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) {
        visit(item);
      }
      return;
    }
    if (!isAstNode(node)) {
      return;
    }
    if (node.type === "CallExpression") {
      const folded = evalStaticString(node, effectNsImports);
      if (folded !== undefined) {
        if (folded.length > 0) {
          chunks.push(folded);
        }
        return;
      }
    }
    const dynCall = isDynamicStringCall(node, effectNsImports);
    if (dynCall !== undefined) {
      throw new Error(
        `dynamic embedded Lean code construction '${dynCall}' is forbidden`
      );
    }
    if (node.type === "BinaryExpression" && node.operator === "+") {
      const operands: Array<unknown> = [];
      flattenPlus(node, operands);
      let acc = "";
      let hasAcc = false;
      for (const operand of operands) {
        const evaluated = evalStaticString(operand, effectNsImports);
        if (evaluated !== undefined) {
          acc += evaluated;
          hasAcc = true;
        } else {
          if (hasAcc && acc.length > 0) {
            chunks.push(acc);
          }
          acc = "";
          hasAcc = false;
          visit(operand);
        }
      }
      if (hasAcc && acc.length > 0) {
        chunks.push(acc);
      }
      return;
    }
    if (node.type === "TaggedTemplateExpression") {
      const rawTag = isStringRawTag(node.tag);
      if (isAstNode(node.quasi) && node.quasi.type === "TemplateLiteral") {
        emitTemplate(node.quasi, rawTag);
      }
      visit(node.tag);
      return;
    }
    if (node.type === "TemplateLiteral") {
      emitTemplate(node, false);
      return;
    }
    if (node.type === "StringLiteral" && typeof node.value === "string") {
      if (node.value.length > 0) {
        chunks.push(node.value);
      }
      return;
    }
    for (const [key, value] of Rec.toEntries(node)) {
      if (AST_SKIP_KEYS.has(key)) {
        continue;
      }
      visit(value);
    }
  };

  visit(program);
  return chunks;
};
