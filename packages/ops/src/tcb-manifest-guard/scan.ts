import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { MARKERS, type TcbLanguage, type TcbMarker } from "./schema.ts";

const IDENT_CHAR = /[A-Za-z0-9_]/u;
const IDENT_START = /[A-Za-z_]/u;
const LEAN_IDENT_OR_PRIME = /[A-Za-z0-9_']/u;

const WORD_MARKER_KEYS = [
  "unsafe",
  "partial",
  "axiom",
  "opaque",
  "enableInitializersExecution",
  "trustCompiler",
  "native_decide",
  "sorry",
  "admit",
] as const;

const WORD_MARKER_SET: ReadonlySet<string> = new Set(WORD_MARKER_KEYS);

const isLineTerminator = (ch: string | undefined): boolean =>
  ch === "\n" || ch === "\r" || ch === "\u2028" || ch === "\u2029";

const maskRange = (chars: Array<string>, from: number, to: number): void => {
  for (let i = from; i < to && i < chars.length; i += 1) {
    if (!isLineTerminator(chars[i])) {
      chars[i] = " ";
    }
  }
};

const skipLineComment = (src: string, start: number): number => {
  let i = start + 2;
  while (i < src.length && src[i] !== "\n") {
    i += 1;
  }
  return i;
};

const skipNestedBlockComment = (
  src: string,
  start: number,
  openFirst: string,
  openSecond: string,
  closeFirst: string,
  closeSecond: string
): number => {
  let i = start + 2;
  let depth = 1;
  while (i < src.length && depth > 0) {
    if (src[i] === openFirst && src[i + 1] === openSecond) {
      depth += 1;
      i += 2;
      continue;
    }
    if (src[i] === closeFirst && src[i + 1] === closeSecond) {
      depth -= 1;
      i += 2;
      continue;
    }
    i += 1;
  }
  return i;
};

const skipQuotedString = (
  src: string,
  start: number,
  quote: string
): number => {
  let i = start + 1;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === quote) {
      return i + 1;
    }
    i += 1;
  }
  return src.length;
};

const skipCharLiteral = (src: string, start: number): number | undefined => {
  const next = src[start + 1];
  if (next === undefined || next === "\n" || next === "\r") {
    return undefined;
  }
  if (next === "\\") {
    let i = start + 2;
    const esc = src[i];
    if (esc === undefined || esc === "\n" || esc === "\r") {
      return undefined;
    }
    if (esc === "x" && src[i + 3] === "'") {
      return i + 4;
    }
    if (esc === "u" && src[i + 1] === "{") {
      i += 2;
      while (
        i < src.length &&
        src[i] !== "}" &&
        src[i] !== "\n" &&
        src[i] !== "\r"
      ) {
        i += 1;
      }
      return src[i] === "}" && src[i + 1] === "'" ? i + 2 : undefined;
    }
    return src[i + 1] === "'" ? i + 2 : undefined;
  }
  return src[start + 2] === "'" ? start + 3 : undefined;
};

const skipRustRawIdent = (src: string, start: number): number | undefined => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && IDENT_CHAR.test(prev)) {
    return undefined;
  }
  if (src[start] !== "r" || src[start + 1] !== "#") {
    return undefined;
  }
  const first = src[start + 2];
  if (first === undefined || first === '"' || first === "#") {
    return undefined;
  }
  if (!IDENT_START.test(first)) {
    return undefined;
  }
  let i = start + 3;
  while (i < src.length && IDENT_CHAR.test(src[i] ?? "")) {
    i += 1;
  }
  return i;
};

const rustRawStringPrefixLen = (
  src: string,
  start: number
): number | undefined => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && IDENT_CHAR.test(prev)) {
    return undefined;
  }
  if (src[start] === "r") {
    return 1;
  }
  if ((src[start] === "b" || src[start] === "c") && src[start + 1] === "r") {
    return 2;
  }
  return undefined;
};

const skipRustRawString = (src: string, start: number): number | undefined => {
  const prefixLen = rustRawStringPrefixLen(src, start);
  if (prefixLen === undefined) {
    return undefined;
  }
  let i = start + prefixLen;
  let hashes = 0;
  while (src[i] === "#") {
    hashes += 1;
    i += 1;
  }
  if (src[i] !== '"') {
    return undefined;
  }
  const close = `"${Str.repeat("#", hashes)}`;
  const end = Str.indexOf(Str.slice(src, i + 1), close);
  return Option.isNone(end) ? src.length : i + 1 + end.value + close.length;
};

const isLeanInterpolatedStart = (src: string, start: number): boolean => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && LEAN_IDENT_OR_PRIME.test(prev)) {
    return false;
  }
  const ch = src[start];
  return (
    (ch === "s" || ch === "f" || ch === "m") &&
    src[start + 1] === "!" &&
    src[start + 2] === '"'
  );
};

const isLeanRawStringStart = (
  src: string,
  start: number
): number | undefined => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && LEAN_IDENT_OR_PRIME.test(prev)) {
    return undefined;
  }
  if (src[start] !== "r") {
    return undefined;
  }
  let i = start + 1;
  let hashes = 0;
  while (src[i] === "#") {
    hashes += 1;
    i += 1;
  }
  if (src[i] !== '"') {
    return undefined;
  }
  const close = `"${Str.repeat("#", hashes)}`;
  const end = Str.indexOf(Str.slice(src, i + 1), close);
  return Option.isNone(end) ? src.length : i + 1 + end.value + close.length;
};

const skipLeanGuillemetIdent = (src: string, start: number): number => {
  const closeIdx = Str.indexOf(Str.slice(src, start + 1), "»");
  if (Option.isNone(closeIdx)) {
    throw new Error("unterminated Lean guillemet identifier");
  }
  return start + 1 + closeIdx.value + 1;
};

const maskLean = (src: string): string => {
  const chars = Str.split("")(src);

  const scan = (
    start: number,
    stopAtBrace: boolean,
    initialDepth: number
  ): number => {
    let i = start;
    let braceDepth = initialDepth;

    const scanInterpolated = (openQuote: number): number => {
      maskRange(chars, openQuote, openQuote + 1);
      let j = openQuote + 1;
      while (j < src.length) {
        const ch = src[j];
        if (ch === "\\") {
          const end = Math.min(j + 2, src.length);
          maskRange(chars, j, end);
          j = end;
          continue;
        }
        if (ch === '"') {
          maskRange(chars, j, j + 1);
          return j + 1;
        }
        if (ch === "{") {
          maskRange(chars, j, j + 1);
          j = scan(j + 1, true, 1);
          continue;
        }
        if (!isLineTerminator(chars[j])) {
          chars[j] = " ";
        }
        j += 1;
      }
      return src.length;
    };

    while (i < src.length) {
      const ch = src[i];
      if (stopAtBrace) {
        if (ch === "{") {
          braceDepth += 1;
          i += 1;
          continue;
        }
        if (ch === "}") {
          braceDepth -= 1;
          if (braceDepth === 0) {
            maskRange(chars, i, i + 1);
            return i + 1;
          }
          i += 1;
          continue;
        }
      }
      if (ch === "«") {
        const end = skipLeanGuillemetIdent(src, i);
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "-" && src[i + 1] === "-") {
        const end = skipLineComment(src, i);
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "/" && src[i + 1] === "-") {
        const end = skipNestedBlockComment(src, i, "/", "-", "-", "/");
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (isLeanInterpolatedStart(src, i)) {
        maskRange(chars, i, i + 2);
        i = scanInterpolated(i + 2);
        continue;
      }
      const rawEnd = isLeanRawStringStart(src, i);
      if (rawEnd !== undefined) {
        maskRange(chars, i, rawEnd);
        i = rawEnd;
        continue;
      }
      if (ch === '"') {
        const end = skipQuotedString(src, i, '"');
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "'") {
        const prev = i > 0 ? src[i - 1] : undefined;
        if (prev === undefined || !LEAN_IDENT_OR_PRIME.test(prev)) {
          const end = skipCharLiteral(src, i);
          if (end !== undefined) {
            maskRange(chars, i, end);
            i = end;
            continue;
          }
        }
      }
      i += 1;
    }
    return i;
  };

  scan(0, false, 0);
  return Arr.join(chars, "");
};

const maskRust = (src: string): string => {
  const chars = Str.split("")(src);
  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "/" && src[i + 1] === "/") {
      const end = skipLineComment(src, i);
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (ch === "/" && src[i + 1] === "*") {
      const end = skipNestedBlockComment(src, i, "/", "*", "*", "/");
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    const rawIdentEnd = skipRustRawIdent(src, i);
    if (rawIdentEnd !== undefined) {
      maskRange(chars, i, rawIdentEnd);
      i = rawIdentEnd;
      continue;
    }
    const rawEnd = skipRustRawString(src, i);
    if (rawEnd !== undefined) {
      maskRange(chars, i, rawEnd);
      i = rawEnd;
      continue;
    }
    if (
      (ch === "b" || ch === "c") &&
      src[i + 1] === '"' &&
      (i === 0 || !IDENT_CHAR.test(src[i - 1] ?? ""))
    ) {
      const end = skipQuotedString(src, i + 1, '"');
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (ch === '"') {
      const end = skipQuotedString(src, i, '"');
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (
      ch === "b" &&
      src[i + 1] === "'" &&
      (i === 0 || !IDENT_CHAR.test(src[i - 1] ?? ""))
    ) {
      const end = skipCharLiteral(src, i + 1);
      if (end !== undefined) {
        maskRange(chars, i, end);
        i = end;
        continue;
      }
    }
    if (ch === "'") {
      const end = skipCharLiteral(src, i);
      if (end !== undefined) {
        maskRange(chars, i, end);
        i = end;
        continue;
      }
    }
    i += 1;
  }
  return Arr.join(chars, "");
};

const parseTypeScript = (src: string) =>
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

const isAstNode = (value: unknown): value is AstNode =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const isWordMarker = (
  name: string
): name is (typeof WORD_MARKER_KEYS)[number] => WORD_MARKER_SET.has(name);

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

const extractEmbeddedLeanChunks = (program: unknown): ReadonlyArray<string> => {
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

export const countLines = ({
  src,
  language,
}: {
  readonly src: string;
  readonly language?: TcbLanguage | undefined;
}): number => {
  if (src.length === 0) {
    return 0;
  }
  let normalized = Str.replaceAll(
    "\r",
    "\n"
  )(Str.replaceAll("\r\n", "\n")(src));
  if (language === "ts") {
    normalized = Str.replaceAll(
      "\u2029",
      "\n"
    )(Str.replaceAll("\u2028", "\n")(normalized));
  }
  let count = 0;
  for (let i = 0; i < normalized.length; i += 1) {
    if (normalized[i] === "\n") {
      count += 1;
    }
  }
  return Str.endsWith(normalized, "\n") ? count : count + 1;
};

const WORD_PATTERNS = {
  unsafe: /(?<![A-Za-z0-9_])unsafe(?![A-Za-z0-9_])/gu,
  partial: /(?<![A-Za-z0-9_])partial(?![A-Za-z0-9_])/gu,
  axiom: /(?<![A-Za-z0-9_])axiom(?![A-Za-z0-9_])/gu,
  opaque: /(?<![A-Za-z0-9_])opaque(?![A-Za-z0-9_])/gu,
  enableInitializersExecution:
    /(?<![A-Za-z0-9_])enableInitializersExecution(?![A-Za-z0-9_])/gu,
  trustCompiler: /(?<![A-Za-z0-9_])trustCompiler(?![A-Za-z0-9_])/gu,
  native_decide: /(?<![A-Za-z0-9_])native_decide(?![A-Za-z0-9_])/gu,
  sorry: /(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])/gu,
  admit: /(?<![A-Za-z0-9_])admit(?![A-Za-z0-9_])/gu,
} as const;

const ATTR_EXTERN = /(?<![A-Za-z0-9_])extern(?![A-Za-z0-9_])/gu;
const ATTR_IMPLEMENTED_BY = /(?<![A-Za-z0-9_])implemented_by(?![A-Za-z0-9_])/gu;

const countMatches = (text: string, pattern: RegExp): number => {
  pattern.lastIndex = 0;
  let total = 0;
  while (pattern.exec(text) !== null) {
    total += 1;
  }
  return total;
};

const extractAttributeBodies = (
  masked: string,
  language: TcbLanguage
): ReadonlyArray<string> => {
  const bodies: Array<string> = [];
  let i = 0;
  while (i < masked.length) {
    if (masked[i] === "@") {
      let j = i + 1;
      while (j < masked.length && /\s/u.test(masked[j] ?? "")) {
        j += 1;
      }
      if (masked[j] === "[") {
        let depth = 1;
        const bodyStart = j + 1;
        j += 1;
        while (j < masked.length && depth > 0) {
          if (masked[j] === "[") {
            depth += 1;
          } else if (masked[j] === "]") {
            depth -= 1;
          }
          j += 1;
        }
        bodies.push(Str.slice(masked, bodyStart, depth === 0 ? j - 1 : j));
        i = j;
        continue;
      }
    }
    if (
      language === "lean" &&
      Str.startsWith(masked, "attribute", i) &&
      (i === 0 || !IDENT_CHAR.test(masked[i - 1] ?? "")) &&
      !IDENT_CHAR.test(masked[i + 9] ?? "")
    ) {
      let j = i + 9;
      while (j < masked.length && /\s/u.test(masked[j] ?? "")) {
        j += 1;
      }
      if (masked[j] === "[") {
        let depth = 1;
        const bodyStart = j + 1;
        j += 1;
        while (j < masked.length && depth > 0) {
          if (masked[j] === "[") {
            depth += 1;
          } else if (masked[j] === "]") {
            depth -= 1;
          }
          j += 1;
        }
        bodies.push(Str.slice(masked, bodyStart, depth === 0 ? j - 1 : j));
        i = j;
        continue;
      }
    }
    i += 1;
  }
  return bodies;
};

const emptyCounts = (): Record<TcbMarker, number> => ({
  unsafe: 0,
  partial: 0,
  axiom: 0,
  opaque: 0,
  "@[extern]": 0,
  "@[implemented_by]": 0,
  enableInitializersExecution: 0,
  trustCompiler: 0,
  native_decide: 0,
  sorry: 0,
  admit: 0,
});

const scanTsMarkers = (
  src: string,
  embeddedLanguage: "lean" | undefined
): Readonly<Record<TcbMarker, number>> => {
  const ast = parseTypeScript(src);
  const counts = emptyCounts();
  const rawTokens: ReadonlyArray<unknown> = Arr.isArray(ast.tokens)
    ? ast.tokens
    : [];
  for (const token of rawTokens) {
    if (!isAstNode(token) || !isAstNode(token.type)) {
      continue;
    }
    const label = token.type.label;
    const keyword = token.type.keyword;
    const value = token.value;
    if (
      (label === "name" || keyword !== undefined) &&
      typeof value === "string" &&
      isWordMarker(value)
    ) {
      counts[value] += 1;
    }
  }
  if (embeddedLanguage === "lean") {
    const chunks = extractEmbeddedLeanChunks(ast.program);
    for (const chunk of chunks) {
      const inner = scanMarkers({ src: chunk, language: "lean" });
      for (const marker of MARKERS) {
        counts[marker] += inner[marker];
      }
    }
  }
  return counts;
};

export const scanMarkers = (input: {
  readonly src: string;
  readonly language: TcbLanguage;
  readonly embeddedLanguage?: "lean" | undefined;
}): Readonly<Record<TcbMarker, number>> => {
  if (input.language === "ts") {
    return scanTsMarkers(input.src, input.embeddedLanguage);
  }
  const masked =
    input.language === "lean" ? maskLean(input.src) : maskRust(input.src);
  const attrs = extractAttributeBodies(masked, input.language);
  let externCount = 0;
  let implementedByCount = 0;
  for (const body of attrs) {
    externCount += countMatches(body, ATTR_EXTERN);
    implementedByCount += countMatches(body, ATTR_IMPLEMENTED_BY);
  }
  return {
    unsafe: countMatches(masked, WORD_PATTERNS.unsafe),
    partial: countMatches(masked, WORD_PATTERNS.partial),
    axiom: countMatches(masked, WORD_PATTERNS.axiom),
    opaque: countMatches(masked, WORD_PATTERNS.opaque),
    "@[extern]": externCount,
    "@[implemented_by]": implementedByCount,
    enableInitializersExecution: countMatches(
      masked,
      WORD_PATTERNS.enableInitializersExecution
    ),
    trustCompiler: countMatches(masked, WORD_PATTERNS.trustCompiler),
    native_decide: countMatches(masked, WORD_PATTERNS.native_decide),
    sorry: countMatches(masked, WORD_PATTERNS.sorry),
    admit: countMatches(masked, WORD_PATTERNS.admit),
  };
};
