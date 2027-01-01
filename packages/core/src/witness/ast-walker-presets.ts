import * as A from "effect/Array";
import * as Rec from "effect/Record";

export type JsVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<JsVal>
  | { readonly [key: string]: JsVal };
export type JsNode = Record<string, JsVal>;
export type NodeRole = "inert" | "structural" | "unhandled" | "value";
export type RustGenericRole = "constant" | "inert" | "type" | "unhandled";

export interface Grammar<N> {
  readonly childrenOf: (node: N) => ReadonlyArray<N>;
  readonly idOf: (node: N) => unknown;
  readonly roleOf: (node: N) => NodeRole;
}

export interface SyntaxAudit<N> {
  readonly grammar: Grammar<N>;
  readonly root: N;
  readonly settled: ReadonlySet<unknown>;
  readonly unhandled: (node: N) => void;
  readonly unreached: (node: N) => void;
}

export interface JsPatternPart {
  readonly node: JsNode;
  readonly part: "expression" | "initializer" | "key";
}

export type AstNodeClassification =
  | "Handled"
  | "ProvenInert"
  | "TraverseChildren";

export type AstWalkControl = "continue" | "stop";

export interface AstNodeLocation {
  readonly column?: number | undefined;
  readonly end?: number | undefined;
  readonly line?: number | undefined;
  readonly start?: number | undefined;
}

export interface AstChildEntry<N> {
  readonly edge: string;
  readonly node: N;
}

export interface AstWalkContext<N> {
  readonly ancestors: ReadonlyArray<N>;
  readonly parent?: N | undefined;
  readonly depth: number;
  readonly kind: string;
  readonly path: ReadonlyArray<string>;
}

export interface AstNodeClassificationTable {
  readonly handled: ReadonlySet<string>;
  readonly provenInert: ReadonlySet<string>;
  readonly traverseChildren: ReadonlySet<string>;
}

export type ClassificationOutcome =
  | {
      readonly _tag: "Classified";
      readonly classification: AstNodeClassification;
    }
  | {
      readonly _tag: "Unclassified";
      readonly reason: "ambiguous-classification" | "unclassified";
    };

export interface UnhandledAstNode<N = unknown> extends AstNodeLocation {
  readonly _tag: "UnhandledAstNode";
  readonly kind: string;
  readonly node: N;
  readonly path: ReadonlyArray<string>;
  readonly reason: "ambiguous-classification" | "unclassified";
}

export interface AstWalkerAdapter<
  N,
  Children extends Iterable<AstChildEntry<N>> = ReadonlyArray<AstChildEntry<N>>,
> {
  readonly childrenOf: (node: N) => Children;
  readonly kindOf: (node: N) => string;
  readonly locationOf: (node: N) => AstNodeLocation;
}

export interface AstWalkerPreset<N> {
  readonly adapter: AstWalkerAdapter<N>;
  readonly name: string;
  readonly provenInert: ReadonlySet<string>;
  readonly traverseChildren: ReadonlySet<string>;
}

export interface AstWalkInput<N> {
  readonly adapter: AstWalkerAdapter<N, Iterable<AstChildEntry<N>>>;
  readonly classification: AstNodeClassificationTable;
  readonly handlers?:
    | Readonly<
        Record<
          string,
          (node: N, context: AstWalkContext<N>) => AstWalkControl | void
        >
      >
    | undefined;
  readonly onHandled?:
    | ((node: N, context: AstWalkContext<N>) => AstWalkControl | void)
    | undefined;
  readonly onVisit?:
    | ((
        node: N,
        classification: AstNodeClassification,
        context: AstWalkContext<N>
      ) => void)
    | undefined;
  readonly root: N;
}

export interface AstWalkResult<N> {
  readonly handledCount: number;
  readonly inertCount: number;
  readonly ok: boolean;
  readonly traversedCount: number;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<N>>;
  readonly visitedCount: number;
}

export interface RustTreeNode {
  readonly endIndex?: number | undefined;
  readonly namedChildren: ReadonlyArray<RustTreeNode | null>;
  readonly startIndex?: number | undefined;
  readonly startPosition?:
    | { readonly column: number; readonly row: number }
    | undefined;
  readonly type: string;
}

export interface Trail<N> {
  readonly parent: Trail<N> | undefined;
  readonly node: N;
  readonly edge: string;
  readonly depth: number;
}

export const JS_TYPE_ONLY: ReadonlySet<string> = new Set([
  "ExportAllDeclaration",
  "ImportDeclaration",
  "TSAnyKeyword",
  "TSArrayType",
  "TSBigIntKeyword",
  "TSBooleanKeyword",
  "TSClassImplements",
  "TSConditionalType",
  "TSConstructorType",
  "TSFunctionType",
  "TSImportType",
  "TSIndexSignature",
  "TSIndexedAccessType",
  "TSInferType",
  "TSInterfaceDeclaration",
  "TSIntersectionType",
  "TSIntrinsicKeyword",
  "TSLiteralType",
  "TSMappedType",
  "TSMethodSignature",
  "TSNeverKeyword",
  "TSNullKeyword",
  "TSNumberKeyword",
  "TSObjectKeyword",
  "TSParenthesizedType",
  "TSPropertySignature",
  "TSStringKeyword",
  "TSSymbolKeyword",
  "TSTemplateLiteralType",
  "TSThisType",
  "TSTupleType",
  "TSTypeAliasDeclaration",
  "TSTypeAnnotation",
  "TSTypeLiteral",
  "TSTypeOperator",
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

export const JS_LEAVES: ReadonlySet<string> = new Set([
  "BreakStatement",
  "ContinueStatement",
  "DebuggerStatement",
  "EmptyStatement",
  "ExportSpecifier",
  "ImportAttribute",
  "InterpreterDirective",
  "JSXClosingElement",
  "JSXClosingFragment",
  "JSXEmptyExpression",
  "JSXIdentifier",
  "JSXMemberExpression",
  "JSXNamespacedName",
  "JSXOpeningFragment",
  "JSXText",
  "MetaProperty",
  "PrivateIdentifier",
  "Super",
  "TSImportEqualsDeclaration",
  "TSNamespaceExportDeclaration",
  "TSQualifiedName",
  "TemplateElement",
  "ThisExpression",
]);

export const RUST_COMMENTS: ReadonlySet<string> = new Set([
  "block_comment",
  "line_comment",
]);

export const RUST_ATTRIBUTES: ReadonlySet<string> = new Set([
  "attribute_item",
  "inner_attribute_item",
]);

export const RUST_INERT: ReadonlySet<string> = new Set([
  ...RUST_COMMENTS,
  "attribute",
  "boolean_literal",
  "char_literal",
  "continue_expression",
  "crate",
  "doc_comment",
  "empty_statement",
  "escape_sequence",
  "extern_crate_declaration",
  "extern_modifier",
  "field_identifier",
  "for_lifetimes",
  "fragment_specifier",
  "function_modifiers",
  "identifier",
  "inner_doc_comment_marker",
  "label",
  "lifetime",
  "lifetime_parameter",
  "metavariable",
  "mutable_specifier",
  "never_type",
  "outer_doc_comment_marker",
  "primitive_type",
  "raw_string_literal",
  "remaining_field_pattern",
  "scoped_use_list",
  "self",
  "self_parameter",
  "shebang",
  "shorthand_field_identifier",
  "string_content",
  "string_literal",
  "super",
  "token_binding_pattern",
  "type_identifier",
  "unit_expression",
  "unit_type",
  "use_as_clause",
  "use_bounds",
  "use_declaration",
  "use_list",
  "use_wildcard",
  "visibility_modifier",
]);

export const RUST_INERT_ATTRIBUTES: ReadonlySet<string> = new Set([
  "allow",
  "cfg",
  "deny",
  "derive",
  "expect",
  "feature",
  "forbid",
  "proc_macro_derive",
  "repr",
  "warn",
]);

export const RUST_GENERIC_INERT: ReadonlySet<string> = new Set([
  ...RUST_COMMENTS,
  "boolean_literal",
  "crate",
  "identifier",
  "lifetime",
  "metavariable",
  "mutable_specifier",
  "never_type",
  "primitive_type",
  "self",
  "super",
]);

export const RUST_GENERIC_CONSTANTS: ReadonlySet<string> = new Set([
  "block",
  "float_literal",
  "integer_literal",
  "negative_literal",
  "unary_expression",
]);

export const RUST_NESTED_TYPES: ReadonlySet<string> = new Set([
  "abstract_type",
  "bounded_type",
  "bracketed_type",
  "dynamic_type",
  "for_lifetimes",
  "function_modifiers",
  "function_type",
  "generic_type",
  "generic_type_with_turbofish",
  "higher_ranked_trait_bound",
  "lifetime_parameter",
  "parameter",
  "parameters",
  "pointer_type",
  "qualified_type",
  "reference_type",
  "removed_trait_bound",
  "trait_bounds",
  "tuple_type",
  "type_arguments",
  "type_binding",
  "type_parameter",
  "type_parameters",
  "unit_type",
  "use_bounds",
  "where_clause",
  "where_predicate",
]);

export const RUST_NAMED_TYPES: ReadonlySet<string> = new Set([
  "array_type",
  "const_parameter",
  "scoped_type_identifier",
  "type_identifier",
]);

export const JS_AST_METADATA_KEYS: ReadonlySet<string> = new Set([
  "end",
  "extra",
  "innerComments",
  "leadingComments",
  "loc",
  "range",
  "start",
  "trailingComments",
  "type",
]);

const JS_FILE_METADATA_KEYS: ReadonlySet<string> = new Set([
  "comments",
  "errors",
  "tokens",
]);

export const isJsNode = (value: unknown): value is JsNode =>
  typeof value === "object" && value !== null && !A.isArray(value);

export const asJsNode = (value: unknown): JsNode =>
  isJsNode(value) ? value : {};

export const jsKind = (node: JsNode): string =>
  typeof node["type"] === "string" ? node["type"] : "<untyped>";

export const classifyAstNodeKind = (input: {
  readonly kind: string;
  readonly table: AstNodeClassificationTable;
}): ClassificationOutcome => {
  const { kind, table } = input;
  const inHandled = table.handled.has(kind);
  const inTraverse = table.traverseChildren.has(kind);
  const inInert = table.provenInert.has(kind);
  const count = (inHandled ? 1 : 0) + (inTraverse ? 1 : 0) + (inInert ? 1 : 0);
  if (count === 0) return { _tag: "Unclassified", reason: "unclassified" };
  if (count > 1)
    return { _tag: "Unclassified", reason: "ambiguous-classification" };
  if (inHandled) return { _tag: "Classified", classification: "Handled" };
  if (inTraverse)
    return { _tag: "Classified", classification: "TraverseChildren" };
  return { _tag: "Classified", classification: "ProvenInert" };
};

export const classifyWithPreset = <N>(input: {
  readonly excludeKinds?:
    | ReadonlyArray<string>
    | ReadonlySet<string>
    | undefined;
  readonly extraProvenInert?:
    | ReadonlyArray<string>
    | ReadonlySet<string>
    | undefined;
  readonly extraTraverseChildren?:
    | ReadonlyArray<string>
    | ReadonlySet<string>
    | undefined;
  readonly handled?: ReadonlyArray<string> | ReadonlySet<string> | undefined;
  readonly preset: AstWalkerPreset<N>;
}): AstNodeClassificationTable => {
  const { preset } = input;
  const handled = new Set(input.handled ?? []);
  const excluded = new Set(input.excludeKinds ?? []);
  const traverseChildren = new Set<string>();
  const provenInert = new Set<string>();
  for (const kind of preset.traverseChildren)
    if (!handled.has(kind) && !excluded.has(kind)) traverseChildren.add(kind);
  for (const kind of preset.provenInert)
    if (!handled.has(kind) && !excluded.has(kind)) provenInert.add(kind);
  for (const kind of input.extraTraverseChildren ?? [])
    if (!handled.has(kind) && !excluded.has(kind)) traverseChildren.add(kind);
  for (const kind of input.extraProvenInert ?? [])
    if (!handled.has(kind) && !excluded.has(kind)) provenInert.add(kind);
  return { handled, provenInert, traverseChildren };
};

const trace = <N, T>(
  trail: Trail<N> | undefined,
  pick: (entry: Trail<N>) => T
) => {
  const items: Array<T> = [];
  for (let entry = trail; entry !== undefined; entry = entry.parent)
    items[entry.depth - 1] = pick(entry);
  return items;
};

const isNonAstJsDescriptor = (
  parentKind: string,
  key: string,
  value: JsNode
): boolean => {
  if (value instanceof RegExp) return true;
  if (typeof value["type"] === "string") return false;
  if (
    parentKind === "TemplateElement" &&
    key === "value" &&
    (typeof value["raw"] === "string" || typeof value["cooked"] === "string")
  )
    return true;
  if (
    parentKind === "Literal" &&
    key === "regex" &&
    typeof value["pattern"] === "string"
  )
    return true;
  return false;
};

export const jsChildEntries = (
  node: JsNode
): ReadonlyArray<AstChildEntry<JsNode>> => {
  const parentKind = jsKind(node);
  const out: Array<AstChildEntry<JsNode>> = [];
  for (const prop of Rec.keys(node)) {
    if (JS_AST_METADATA_KEYS.has(prop)) continue;
    if (parentKind === "File" && JS_FILE_METADATA_KEYS.has(prop)) continue;
    const value = node[prop];
    if (A.isArray(value)) {
      for (const [index, child] of value.entries()) {
        if (isJsNode(child) && !isNonAstJsDescriptor(parentKind, prop, child))
          out.push({ edge: `${prop}[${String(index)}]`, node: child });
      }
    } else if (
      isJsNode(value) &&
      !isNonAstJsDescriptor(parentKind, prop, value)
    ) {
      out.push({ edge: prop, node: value });
    }
  }
  return out;
};

const jsLocationOf = (node: JsNode): AstNodeLocation => {
  const loc = node["loc"];
  const startPos = isJsNode(loc) ? loc["start"] : undefined;
  const line =
    isJsNode(startPos) && typeof startPos["line"] === "number"
      ? startPos["line"]
      : undefined;
  const column =
    isJsNode(startPos) && typeof startPos["column"] === "number"
      ? startPos["column"]
      : undefined;
  const start = typeof node["start"] === "number" ? node["start"] : undefined;
  const end = typeof node["end"] === "number" ? node["end"] : undefined;
  return {
    ...(line === undefined ? {} : { line }),
    ...(column === undefined ? {} : { column }),
    ...(start === undefined ? {} : { start }),
    ...(end === undefined ? {} : { end }),
  };
};

const TS_JS_PROVEN_INERT: ReadonlySet<string> = new Set([
  "BreakStatement",
  "ContinueStatement",
  "DebuggerStatement",
  "DirectiveLiteral",
  "EmptyStatement",
  "ExportDefaultSpecifier",
  "ExportNamespaceSpecifier",
  "ExportSpecifier",
  "ImportAttribute",
  "ImportDefaultSpecifier",
  "ImportNamespaceSpecifier",
  "ImportSpecifier",
  "InterpreterDirective",
  "JSXClosingElement",
  "JSXClosingFragment",
  "JSXEmptyExpression",
  "JSXIdentifier",
  "JSXMemberExpression",
  "JSXNamespacedName",
  "JSXOpeningFragment",
  "JSXText",
  "MetaProperty",
  "PrivateIdentifier",
  "PrivateName",
  "Super",
  "TSAnyKeyword",
  "TSBigIntKeyword",
  "TSBooleanKeyword",
  "TSExternalModuleReference",
  "TSImportEqualsDeclaration",
  "TSIntrinsicKeyword",
  "TSNamespaceExportDeclaration",
  "TSNeverKeyword",
  "TSNullKeyword",
  "TSNumberKeyword",
  "TSObjectKeyword",
  "TSQualifiedName",
  "TSStringKeyword",
  "TSSymbolKeyword",
  "TSThisType",
  "TSUndefinedKeyword",
  "TSUnknownKeyword",
  "TSVoidKeyword",
  "TemplateElement",
  "ThisExpression",
]);

const TS_JS_TRAVERSE_EXTRA: ReadonlyArray<string> = [
  "AccessorProperty",
  "BigIntLiteral",
  "BooleanLiteral",
  "ClassAccessorProperty",
  "ClassMethod",
  "ClassPrivateMethod",
  "ClassPrivateProperty",
  "ClassProperty",
  "Directive",
  "ExportAllDeclaration",
  "File",
  "ImportDeclaration",
  "Literal",
  "NullLiteral",
  "NumericLiteral",
  "ObjectMethod",
  "ObjectProperty",
  "OptionalCallExpression",
  "OptionalMemberExpression",
  "RegExpLiteral",
  "StringLiteral",
  "TSArrayType",
  "TSCallSignatureDeclaration",
  "TSClassImplements",
  "TSConditionalType",
  "TSConstructSignatureDeclaration",
  "TSConstructorType",
  "TSDeclareMethod",
  "TSExpressionWithTypeArguments",
  "TSFunctionType",
  "TSImportType",
  "TSIndexSignature",
  "TSIndexedAccessType",
  "TSInferType",
  "TSInterfaceBody",
  "TSInterfaceDeclaration",
  "TSInterfaceHeritage",
  "TSIntersectionType",
  "TSLiteralType",
  "TSMappedType",
  "TSMethodSignature",
  "TSNamedTupleMember",
  "TSOptionalType",
  "TSParenthesizedType",
  "TSPropertySignature",
  "TSRestType",
  "TSTemplateLiteralType",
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
  "TSUnionType",
];

const makeTsJsWalkerPreset = (
  jsStructural: ReadonlySet<string>
): AstWalkerPreset<JsNode> => ({
  adapter: {
    childrenOf: jsChildEntries,
    kindOf: jsKind,
    locationOf: jsLocationOf,
  },
  name: "ts-js",
  provenInert: TS_JS_PROVEN_INERT,
  traverseChildren: new Set([...jsStructural, ...TS_JS_TRAVERSE_EXTRA]),
});

const rustChildEntries = (
  node: RustTreeNode
): ReadonlyArray<AstChildEntry<RustTreeNode>> => {
  const out: Array<AstChildEntry<RustTreeNode>> = [];
  for (const [index, child] of node.namedChildren.entries()) {
    if (child === null || RUST_COMMENTS.has(child.type)) continue;
    out.push({ edge: `namedChildren[${String(index)}]`, node: child });
  }
  return out;
};

const rustLocationOf = (node: RustTreeNode): AstNodeLocation => ({
  ...(node.startPosition === undefined
    ? {}
    : {
        column: node.startPosition.column,
        line: node.startPosition.row + 1,
      }),
  ...(node.startIndex === undefined ? {} : { start: node.startIndex }),
  ...(node.endIndex === undefined ? {} : { end: node.endIndex }),
});

const RUST_WALKER_PROVEN_INERT: ReadonlySet<string> = new Set(
  A.filter(A.fromIterable(RUST_INERT), (kind) => kind !== "attribute")
);

const makeRustWalkerPreset = (
  rustStructural: ReadonlySet<string>
): AstWalkerPreset<RustTreeNode> => ({
  adapter: {
    childrenOf: rustChildEntries,
    kindOf: (node) => node.type,
    locationOf: rustLocationOf,
  },
  name: "rust",
  provenInert: RUST_WALKER_PROVEN_INERT,
  traverseChildren: new Set([
    ...rustStructural,
    "attribute",
    "attribute_item",
    "float_literal",
    "inner_attribute_item",
    "integer_literal",
  ]),
});

export const astWalkerPresetOps = {
  makeRustWalkerPreset,
  makeTsJsWalkerPreset,
  trace,
};
