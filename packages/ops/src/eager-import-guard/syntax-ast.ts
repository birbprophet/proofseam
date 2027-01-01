import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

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

export interface Value {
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

export type Export =
  | { readonly local: string }
  | { readonly imported: Imported };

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

export const isNode = (value: unknown): value is AstNode =>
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

export const VALUE_WRAPPERS = new Set([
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

export const ERASED: ReadonlySet<string> = new Set([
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

export const EVALUATED: ReadonlySet<string> = new Set([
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
