import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

type AstField =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstField>
  | { readonly [key: string]: AstField };

export interface AstNode {
  readonly type: string;
  readonly [field: string]: AstField;
}

export interface Imported {
  readonly specifier: string;
  readonly path: ReadonlyArray<string>;
}

interface Value {
  readonly node: AstNode;
  readonly scope: Scope;
}

export interface Binding {
  readonly imported: Imported | undefined;
  readonly values: Array<Value>;
}

export interface Scope {
  readonly parent: Scope | undefined;
  readonly names: Map<string, Binding>;
}

type Export = { readonly local: string } | { readonly imported: Imported };

export interface SourceModule {
  readonly file: string;
  readonly program: AstNode;
  readonly scopes: ReadonlyMap<AstNode, Scope>;
  readonly exports: ReadonlyMap<string, Export>;
  readonly stars: ReadonlyArray<string>;
  readonly unreviewed: ReadonlyArray<AstNode>;
  readonly imports: ReadonlyArray<{
    readonly node: AstNode;
    readonly specifier: string;
    readonly bare: boolean;
  }>;
}

const isNode = (value: unknown): value is AstNode =>
  typeof value === "object" &&
  value !== null &&
  "type" in value &&
  typeof value.type === "string";

export const child =
  (field: string) =>
  (node: AstNode): AstNode | undefined => {
    const value = node[field];
    return isNode(value) ? value : undefined;
  };

export const list =
  (field: string) =>
  (node: AstNode): ReadonlyArray<AstNode> => {
    const value = node[field];
    return Arr.isArray(value) ? Arr.filter(value, isNode) : [];
  };

export const text =
  (field: string) =>
  (node: AstNode | undefined): string => {
    const value = node?.[field];
    return typeof value === "string" ? value : "";
  };

const LEAF_FIELDS = new Set([
  "end",
  "extra",
  "innerComments",
  "leadingComments",
  "loc",
  "start",
  "trailingComments",
  "type",
]);

export const childrenOf = (node: AstNode): ReadonlyArray<AstNode> => {
  const children: Array<AstNode> = [];
  const fields: Readonly<Record<string, AstField>> = node;
  for (const field of Rec.keys(fields)) {
    if (LEAF_FIELDS.has(field)) continue;
    const value = node[field];
    if (isNode(value)) children.push(value);
    else if (Arr.isArray(value))
      for (const item of value) if (isNode(item)) children.push(item);
  }
  return children;
};

export const offsetOf = (node: AstNode): number =>
  typeof node["start"] === "number" ? node["start"] : -1;

export const lineOf = (node: AstNode): number => {
  const loc = node["loc"];
  if (typeof loc !== "object" || loc === null || !("start" in loc)) return 0;
  const { start } = loc;
  return typeof start === "object" &&
    start !== null &&
    "line" in start &&
    typeof start.line === "number"
    ? start.line
    : 0;
};

const VALUE_WRAPPERS = new Set([
  "ParenthesizedExpression",
  "TSAsExpression",
  "TSInstantiationExpression",
  "TSNonNullExpression",
  "TSSatisfiesExpression",
  "TSTypeAssertion",
]);

export const unwrap = (node: AstNode): AstNode => {
  let current = node;
  while (VALUE_WRAPPERS.has(current.type)) {
    const inner = child("expression")(current);
    if (inner === undefined) return current;
    current = inner;
  }
  return current;
};

const ERASED: ReadonlySet<string> = new Set([
  "TSAnyKeyword",
  "TSArrayType",
  "TSBigIntKeyword",
  "TSBooleanKeyword",
  "TSCallSignatureDeclaration",
  "TSClassImplements",
  "TSConditionalType",
  "TSConstructSignatureDeclaration",
  "TSConstructorType",
  "TSDeclareFunction",
  "TSDeclareMethod",
  "TSFunctionType",
  "TSImportType",
  "TSIndexSignature",
  "TSIndexedAccessType",
  "TSInferType",
  "TSInterfaceBody",
  "TSInterfaceDeclaration",
  "TSInterfaceHeritage",
  "TSIntersectionType",
  "TSIntrinsicKeyword",
  "TSLiteralType",
  "TSMappedType",
  "TSMethodSignature",
  "TSNamedTupleMember",
  "TSNamespaceExportDeclaration",
  "TSNeverKeyword",
  "TSNullKeyword",
  "TSNumberKeyword",
  "TSObjectKeyword",
  "TSOptionalType",
  "TSParenthesizedType",
  "TSPropertySignature",
  "TSQualifiedName",
  "TSRestType",
  "TSStringKeyword",
  "TSSymbolKeyword",
  "TSTemplateLiteralType",
  "TSThisType",
  "TSTupleType",
  "TSTypeAliasDeclaration",
  "TSTypeAnnotation",
  "TSTypeLiteral",
  "TSTypeOperator",
  "TSTypeParameter",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypePredicate",
  "TSTypeQuery",
  "TSTypeReference",
  "TSUndefinedKeyword",
  "TSUnionType",
  "TSUnknownKeyword",
  "TSVoidKeyword",
]);

const EVALUATED: ReadonlySet<string> = new Set([
  "ArrayExpression",
  "ArrayPattern",
  "ArrowFunctionExpression",
  "AssignmentExpression",
  "AssignmentPattern",
  "AwaitExpression",
  "BigIntLiteral",
  "BinaryExpression",
  "BlockStatement",
  "BooleanLiteral",
  "BreakStatement",
  "CallExpression",
  "CatchClause",
  "ClassAccessorProperty",
  "ClassBody",
  "ClassDeclaration",
  "ClassExpression",
  "ClassMethod",
  "ClassPrivateMethod",
  "ClassPrivateProperty",
  "ClassProperty",
  "ConditionalExpression",
  "ContinueStatement",
  "DebuggerStatement",
  "Directive",
  "DirectiveLiteral",
  "DoWhileStatement",
  "EmptyStatement",
  "ExportAllDeclaration",
  "ExportDefaultDeclaration",
  "ExportNamedDeclaration",
  "ExportNamespaceSpecifier",
  "ExportSpecifier",
  "ExpressionStatement",
  "ForInStatement",
  "ForOfStatement",
  "ForStatement",
  "FunctionDeclaration",
  "FunctionExpression",
  "Identifier",
  "IfStatement",
  "ImportAttribute",
  "ImportDeclaration",
  "ImportDefaultSpecifier",
  "ImportExpression",
  "ImportNamespaceSpecifier",
  "ImportSpecifier",
  "InterpreterDirective",
  "LabeledStatement",
  "LogicalExpression",
  "MemberExpression",
  "MetaProperty",
  "NewExpression",
  "NullLiteral",
  "NumericLiteral",
  "ObjectExpression",
  "ObjectMethod",
  "ObjectPattern",
  "ObjectProperty",
  "OptionalCallExpression",
  "OptionalMemberExpression",
  "PrivateName",
  "Program",
  "RegExpLiteral",
  "RestElement",
  "ReturnStatement",
  "SequenceExpression",
  "SpreadElement",
  "StaticBlock",
  "StringLiteral",
  "Super",
  "SwitchCase",
  "SwitchStatement",
  "TSEnumBody",
  "TSEnumDeclaration",
  "TSEnumMember",
  "TSExportAssignment",
  "TSExternalModuleReference",
  "TSImportEqualsDeclaration",
  "TSModuleBlock",
  "TSModuleDeclaration",
  "TSParameterProperty",
  "TaggedTemplateExpression",
  "TemplateElement",
  "TemplateLiteral",
  "ThisExpression",
  "ThrowStatement",
  "TryStatement",
  "UnaryExpression",
  "UpdateExpression",
  "VariableDeclaration",
  "VariableDeclarator",
  "WhileStatement",
  "YieldExpression",
]);

const isReviewedKind = ({ type }: AstNode): boolean =>
  ERASED.has(type) || EVALUATED.has(type) || VALUE_WRAPPERS.has(type);

export const isErased = (node: AstNode): boolean =>
  node["declare"] === true ||
  node["importKind"] === "type" ||
  node["exportKind"] === "type" ||
  ERASED.has(node.type);

export const isFunction = (node: AstNode): boolean =>
  /^(?:Arrow)?Function|Method$/u.test(node.type) && !isErased(node);

export const isClassField = (node: AstNode): boolean =>
  /^Class(?:Private|Accessor)?Property$/u.test(node.type);

export const isMember = (node: AstNode): boolean =>
  node.type === "MemberExpression" || node.type === "OptionalMemberExpression";

const literalText = (node: AstNode | undefined): string | undefined => {
  const value = node === undefined ? undefined : unwrap(node);
  if (value?.type === "StringLiteral") return text("value")(value);
  const quasis = value?.type === "TemplateLiteral" ? list("quasis")(value) : [];
  const cooked = quasis.length === 1 ? quasis[0]?.["value"] : undefined;
  return typeof cooked === "object" &&
    cooked !== null &&
    "cooked" in cooked &&
    typeof cooked.cooked === "string"
    ? cooked.cooked
    : undefined;
};

export const keyText =
  (field: string) =>
  (node: AstNode): string | undefined => {
    const key = child(field)(node);
    if (node["computed"] === true) return literalText(key);
    return text("name")(key) || literalText(key);
  };

export const lookup =
  (name: string) =>
  (scope: Scope): Binding | undefined => {
    for (
      let current: Scope | undefined = scope;
      current !== undefined;
      current = current.parent
    ) {
      const found = current.names.get(name);
      if (found !== undefined) return found;
    }
    return undefined;
  };

const patternParts = (pattern: AstNode): ReadonlyArray<AstNode> => [
  ...list("elements")(pattern),
  ...list("properties")(pattern),
  ...Arr.filter(
    [
      child("left")(pattern),
      child("argument")(pattern),
      child("parameter")(pattern),
      pattern.type === "ObjectProperty" ? child("value")(pattern) : undefined,
    ],
    (node) => node !== undefined
  ),
];

const boundNames = (pattern: AstNode): ReadonlyArray<string> =>
  pattern.type === "Identifier"
    ? [text("name")(pattern)]
    : Arr.flatMap(patternParts(pattern), boundNames);

export const SELF = "*this*";

const SCOPED =
  /^(?:Program|BlockStatement|StaticBlock|TSModuleBlock|CatchClause|SwitchStatement|For(?:In|Of)?Statement|Class(?:Declaration|Expression))$/u;

const bind = (scope: Scope, name: string, value?: Value): void => {
  const known = scope.names.get(name);
  const binding = known ?? { imported: undefined, values: [] };
  if (value !== undefined) binding.values.push(value);
  scope.names.set(name, binding);
};

const functionScope = (scope: Scope, hoists: ReadonlySet<Scope>): Scope => {
  let current = scope;
  while (!hoists.has(current) && current.parent !== undefined)
    current = current.parent;
  return current;
};

const importedName = (specifier: AstNode): ReadonlyArray<string> => {
  if (specifier.type === "ImportNamespaceSpecifier") return [];
  if (specifier.type === "ImportDefaultSpecifier") return ["default"];
  return [keyText("imported")(specifier) ?? "*"];
};

const rootOf = (node: AstNode): AstNode => {
  let current = unwrap(node);
  while (isMember(current)) {
    const object = child("object")(current);
    if (object === undefined) break;
    current = unwrap(object);
  }
  return current;
};

const defaultsOf = (
  pattern: AstNode,
  outer: ReadonlyArray<AstNode> = []
): ReadonlyArray<readonly [string, AstNode]> => {
  const plain = rootOf(pattern);
  if (plain.type === "Identifier")
    return Arr.map(outer, (node) => [text("name")(plain), node] as const);
  const right =
    plain.type === "AssignmentPattern" ? child("right")(plain) : undefined;
  const values = right === undefined ? outer : [...outer, right];
  return Arr.flatMap(patternParts(plain), (part) => defaultsOf(part, values));
};

const assignedNames = (target: AstNode): ReadonlyArray<string> => {
  const plain = unwrap(target);
  if (isMember(plain)) return boundNames(rootOf(plain));
  if (plain.type === "AssignmentPattern")
    return assignedNames(child("left")(plain) ?? plain);
  return plain.type === "ObjectPattern" || plain.type === "ArrayPattern"
    ? Arr.flatMap(childrenOf(plain), (part) =>
        assignedNames(
          child("value")(part) ??
            child("argument")(part) ??
            child("left")(part) ??
            part
        )
      )
    : boundNames(plain);
};

export const storeTarget = (callee: AstNode): string | undefined => {
  const plain = unwrap(callee);
  const object = isMember(plain) ? child("object")(plain) : undefined;
  const receiver = object === undefined ? undefined : unwrap(object);
  const method = keyText("property")(plain);
  return receiver?.type === "Identifier" &&
    (method === "add" || method === "set")
    ? text("name")(receiver)
    : undefined;
};

const OWNERS =
  /^(?:Object(?:Expression|Property)|Class(?:Declaration|Expression|Body|(?:Private|Accessor)?Property))$/u;

const buildScopes = (program: AstNode): ReadonlyMap<AstNode, Scope> => {
  const scopes = new Map<AstNode, Scope>();
  const hoists = new Set<Scope>();
  const bodies = new Map<AstNode, Scope>();
  const parameters = new Map<Scope, Scope>();
  const assigned: Array<readonly [string, Value]> = [];
  const enter = (node: AstNode, parent: Scope | undefined): Scope => {
    const scope: Scope = { parent, names: new Map() };
    scopes.set(node, scope);
    return scope;
  };
  const declare = (node: AstNode, scope: Scope): void => {
    if (node.type === "ImportDeclaration") {
      for (const specifier of list("specifiers")(node))
        if (!isErased(specifier))
          scope.names.set(text("name")(child("local")(specifier)), {
            imported: {
              specifier: text("value")(child("source")(node)),
              path: importedName(specifier),
            },
            values: [],
          });
    } else if (
      /^(?:Function|Class|TSEnum|TSModule)Declaration$/u.test(node.type)
    ) {
      const id = child("id")(node);
      if (id !== undefined) bind(scope, text("name")(id), { node, scope });
    } else if (node.type === "VariableDeclaration") {
      const target =
        node["kind"] === "var" ? functionScope(scope, hoists) : scope;
      for (const declarator of list("declarations")(node))
        for (const name of boundNames(child("id")(declarator) ?? declarator)) {
          const outer = parameters.get(target);
          const owner = outer?.names.has(name) === true ? outer : target;
          bind(owner, name, { node: declarator, scope });
        }
    }
  };
  const bindParameter = (pattern: AstNode, scope: Scope): void => {
    for (const name of boundNames(pattern)) bind(scope, name);
    for (const [name, node] of defaultsOf(pattern))
      bind(scope, name, { node, scope });
  };
  const visit = (node: AstNode, outer: Scope, owner?: Binding): void => {
    if (isErased(node)) return;
    declare(node, outer);
    let scope = outer;
    if (isFunction(node)) {
      scope = enter(node, outer);
      hoists.add(scope);
      const body = child("body")(node);
      if (body !== undefined) bodies.set(body, scope);
      if (node.type !== "ArrowFunctionExpression")
        scope.names.set(SELF, owner ?? { imported: undefined, values: [] });
      const id = child("id")(node);
      if (node.type === "FunctionExpression" && id !== undefined)
        bind(scope, text("name")(id), { node, scope: outer });
      for (const param of list("params")(node)) bindParameter(param, scope);
    } else if (SCOPED.test(node.type)) {
      scope = enter(node, outer);
      const caller = bodies.get(node);
      if (caller !== undefined) parameters.set(scope, caller);
      if (
        caller !== undefined ||
        node.type === "StaticBlock" ||
        node.type === "TSModuleBlock"
      )
        hoists.add(scope);
      if (node.type === "StaticBlock" && owner !== undefined)
        scope.names.set(SELF, owner);
      const param = child("param")(node);
      if (param !== undefined) bindParameter(param, scope);
      const id = child("id")(node);
      if (node.type === "ClassExpression" && id !== undefined)
        bind(scope, text("name")(id), { node, scope: outer });
    } else if (isClassField(node) && owner !== undefined) {
      scope = enter(node, outer);
      scope.names.set(SELF, owner);
    }
    const left = child("left")(node);
    const right = child("right")(node);
    if (left !== undefined && right !== undefined) {
      const value = { node: right, scope };
      if (node.type === "AssignmentExpression")
        for (const name of assignedNames(left)) assigned.push([name, value]);
      if (
        left.type !== "VariableDeclaration" &&
        /^(?:Assignment|ForIn|ForOf)/u.test(node.type)
      )
        for (const [name, initial] of defaultsOf(left))
          assigned.push([name, { node: initial, scope }]);
      if (node.type === "ForOfStatement" || node.type === "ForInStatement")
        for (const name of left.type === "VariableDeclaration"
          ? Arr.flatMap(list("declarations")(left), (declarator) =>
              boundNames(child("id")(declarator) ?? declarator)
            )
          : assignedNames(left))
          assigned.push([name, value]);
    }
    const callee = child("callee")(node);
    const stored = callee === undefined ? undefined : storeTarget(callee);
    if (stored !== undefined)
      for (const arg of list("arguments")(node))
        assigned.push([stored, { node: arg, scope }]);
    const computed =
      node["computed"] === true && !isMember(node)
        ? child("key")(node)
        : undefined;
    const members =
      node.type === "ObjectExpression" || /^Class[DE]/u.test(node.type)
        ? { imported: undefined, values: [{ node, scope: outer }] }
        : owner;
    for (const part of childrenOf(node))
      if (part === computed) visit(part, outer);
      else visit(part, scope, OWNERS.test(node.type) ? members : undefined);
  };
  const root = enter(program, undefined);
  hoists.add(root);
  for (const statement of list("body")(program)) visit(statement, root);
  for (const [name, value] of assigned)
    lookup(name)(value.scope)?.values.push(value);
  return scopes;
};

const declaredNames = (declaration: AstNode): ReadonlyArray<string> => {
  const id = child("id")(declaration);
  return id === undefined
    ? Arr.flatMap(list("declarations")(declaration), (declarator) =>
        boundNames(child("id")(declarator) ?? declarator)
      )
    : boundNames(id);
};

const unreviewedWithin = (node: AstNode): ReadonlyArray<AstNode> => [
  ...(isReviewedKind(node) ? [] : [node]),
  ...Arr.flatMap(childrenOf(node), unreviewedWithin),
];

const DEFAULT_EXPORT = "*default*";

const readModule = (file: string, program: AstNode): SourceModule => {
  const scopes = buildScopes(program);
  const exports = new Map<string, Export>();
  const stars: Array<string> = [];
  const imports: Array<SourceModule["imports"][number]> = [];
  for (const node of list("body")(program)) {
    if (isErased(node)) continue;
    const specifier = text("value")(child("source")(node));
    const specifiers = list("specifiers")(node);
    if (child("source")(node) !== undefined)
      imports.push({
        node,
        specifier,
        bare: node.type === "ImportDeclaration" && specifiers.length === 0,
      });
    if (node.type === "ExportAllDeclaration") stars.push(specifier);
    if (node.type === "ExportDefaultDeclaration") {
      const value = child("declaration")(node);
      const scope = scopes.get(program);
      if (value !== undefined && scope !== undefined)
        bind(scope, DEFAULT_EXPORT, { node: value, scope });
      exports.set("default", { local: DEFAULT_EXPORT });
    }
    if (node.type !== "ExportNamedDeclaration") continue;
    const declaration = child("declaration")(node);
    if (declaration !== undefined)
      for (const name of declaredNames(declaration))
        exports.set(name, { local: name });
    for (const part of specifiers) {
      if (isErased(part)) continue;
      const name = keyText("exported")(part) ?? "*";
      const local = keyText("local")(part) ?? "*";
      exports.set(
        name,
        specifier === ""
          ? { local }
          : {
              imported: {
                specifier,
                path: part.type === "ExportNamespaceSpecifier" ? [] : [local],
              },
            }
      );
    }
  }
  const unreviewed = unreviewedWithin(program);
  return { file, program, scopes, exports, stars, unreviewed, imports };
};

export type ParseProgram = (input: {
  readonly file: string;
  readonly source: string;
}) => unknown;

export const parseProgram: ParseProgram = ({ file, source }) =>
  parse(source, {
    sourceType: "module",
    plugins: Str.endsWith("x")(file) ? ["typescript", "jsx"] : ["typescript"],
  }).program;

export const parseModule = ({
  file,
  source,
  parseSource,
}: {
  readonly file: string;
  readonly source: string;
  readonly parseSource: ParseProgram;
}): Result.Result<SourceModule, string> =>
  Result.try({
    try: () => {
      const program = parseSource({ file, source });
      if (!isNode(program)) throw new Error("the parser returned no program");
      return readModule(file, program);
    },
    catch: (error) =>
      `${file}: cannot parse the module: ${error instanceof Error ? error.message : String(error)}`,
  });
