import { isProxy } from "node:util/types";

import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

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

export const auditSyntax = <N>(audit: SyntaxAudit<N>): void => {
  const { grammar, root, settled, unhandled, unreached } = audit;
  const visit = (node: N, covered: boolean): void => {
    const role = grammar.roleOf(node);
    if (role === "inert") return;
    if (role === "unhandled") {
      unhandled(node);
      return;
    }
    const reached = covered || settled.has(grammar.idOf(node));
    if (role === "value") {
      if (!reached) unreached(node);
      return;
    }
    for (const child of grammar.childrenOf(node)) visit(child, reached);
  };
  visit(root, false);
};

const isJsNode = (value: unknown): value is JsNode =>
  typeof value === "object" && value !== null && !A.isArray(value);

export const asJsNode = (value: unknown): JsNode =>
  isJsNode(value) ? value : {};

export const jsKind = (node: JsNode): string =>
  typeof node["type"] === "string" ? node["type"] : "<untyped>";

export const jsChildren = (node: JsNode): ReadonlyArray<JsNode> => {
  const out: Array<JsNode> = [];
  for (const key of Rec.keys(node)) {
    if (key === "loc" || key === "extra") continue;
    const value = node[key];
    if (A.isArray(value)) {
      for (const child of value) if (isJsNode(child)) out.push(child);
    } else if (isJsNode(value)) out.push(value);
  }
  return out;
};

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

const JS_LEAVES: ReadonlySet<string> = new Set([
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

const JS_STRUCTURAL: ReadonlySet<string> = new Set([
  "ArrayExpression",
  "ArrayPattern",
  "ArrowFunctionExpression",
  "AssignmentExpression",
  "AssignmentPattern",
  "AwaitExpression",
  "BinaryExpression",
  "BlockStatement",
  "CallExpression",
  "CatchClause",
  "ChainExpression",
  "ClassBody",
  "ClassDeclaration",
  "ClassExpression",
  "ConditionalExpression",
  "Decorator",
  "DoWhileStatement",
  "ExportDefaultDeclaration",
  "ExportNamedDeclaration",
  "ExpressionStatement",
  "ForInStatement",
  "ForOfStatement",
  "ForStatement",
  "FunctionDeclaration",
  "FunctionExpression",
  "Identifier",
  "IfStatement",
  "ImportExpression",
  "JSXAttribute",
  "JSXElement",
  "JSXExpressionContainer",
  "JSXFragment",
  "JSXOpeningElement",
  "JSXSpreadAttribute",
  "JSXSpreadChild",
  "LabeledStatement",
  "LogicalExpression",
  "MemberExpression",
  "MethodDefinition",
  "NewExpression",
  "ObjectExpression",
  "ObjectPattern",
  "ParenthesizedExpression",
  "Program",
  "Property",
  "PropertyDefinition",
  "RestElement",
  "ReturnStatement",
  "SequenceExpression",
  "SpreadElement",
  "StaticBlock",
  "SwitchCase",
  "SwitchStatement",
  "TSAbstractMethodDefinition",
  "TSAbstractPropertyDefinition",
  "TSAsExpression",
  "TSDeclareFunction",
  "TSEmptyBodyFunctionExpression",
  "TSEnumBody",
  "TSEnumDeclaration",
  "TSEnumMember",
  "TSExportAssignment",
  "TSInstantiationExpression",
  "TSModuleBlock",
  "TSModuleDeclaration",
  "TSNonNullExpression",
  "TSParameterProperty",
  "TSSatisfiesExpression",
  "TSTypeAssertion",
  "TaggedTemplateExpression",
  "TemplateLiteral",
  "ThrowStatement",
  "TryStatement",
  "UnaryExpression",
  "UpdateExpression",
  "VariableDeclaration",
  "VariableDeclarator",
  "WhileStatement",
  "YieldExpression",
]);

const JS_KEYED_IN_TYPES: ReadonlySet<string> = new Set([
  "Property",
  "TSMethodSignature",
  "TSPropertySignature",
]);

const jsTypeExpressions = (node: JsNode): ReadonlyArray<JsNode> => {
  const kind = jsKind(node);
  const keyed = JS_KEYED_IN_TYPES.has(kind) && node["computed"] === true;
  return A.flatMap(jsChildren(node), (child) =>
    (keyed && child === node["key"]) ||
    (kind === "AssignmentPattern" && child === node["right"])
      ? [child]
      : jsTypeExpressions(child)
  );
};

const jsAuditChildren = (node: JsNode): ReadonlyArray<JsNode> =>
  JS_TYPE_ONLY.has(jsKind(node)) ? jsTypeExpressions(node) : jsChildren(node);

export const jsTypeKeysWithin = (input: {
  readonly root: JsNode;
  readonly walked: Set<unknown>;
}): ReadonlyArray<JsNode> => {
  const { root, walked } = input;
  if (walked.has(root)) return [];
  walked.add(root);
  const children = jsAuditChildren(root);
  return JS_TYPE_ONLY.has(jsKind(root))
    ? children
    : A.flatMap(children, (child) => jsTypeKeysWithin({ root: child, walked }));
};

const jsRole = (node: JsNode): NodeRole => {
  const kind = jsKind(node);
  if (kind === "Literal")
    return typeof node["value"] === "number" ||
      typeof node["bigint"] === "string"
      ? "value"
      : "inert";
  if (JS_LEAVES.has(kind)) return "inert";
  if (JS_TYPE_ONLY.has(kind))
    return jsTypeExpressions(node).length > 0 ? "structural" : "inert";
  return JS_STRUCTURAL.has(kind) ? "structural" : "unhandled";
};

export const JS_GRAMMAR: Grammar<JsNode> = {
  childrenOf: jsAuditChildren,
  idOf: (node) => node,
  roleOf: jsRole,
};

export interface JsPatternPart {
  readonly node: JsNode;
  readonly part: "expression" | "initializer" | "key";
}

export const jsPatternParts = (
  pattern: unknown
): ReadonlyArray<JsPatternPart> => {
  if (!isJsNode(pattern)) return [];
  const listOf = (value: unknown): ReadonlyArray<unknown> =>
    A.isArray(value) ? value : [];
  const within = (): ReadonlyArray<JsPatternPart> => {
    switch (jsKind(pattern)) {
      case "Identifier":
        return [];
      case "AssignmentPattern":
        return [
          ...jsPatternParts(pattern["left"]),
          { node: pattern, part: "initializer" },
        ];
      case "RestElement":
        return jsPatternParts(pattern["argument"]);
      case "TSParameterProperty":
        return jsPatternParts(pattern["parameter"]);
      case "ArrayPattern":
        return A.flatMap(listOf(pattern["elements"]), jsPatternParts);
      case "ObjectPattern":
        return A.flatMap(listOf(pattern["properties"]), jsPatternParts);
      case "Property":
        return [
          { node: pattern, part: "key" },
          ...jsPatternParts(pattern["value"]),
        ];
      default:
        return [{ node: pattern, part: "expression" }];
    }
  };
  return [
    ...A.map(
      A.filter(listOf(pattern["decorators"]), isJsNode),
      (node): JsPatternPart => ({ node, part: "expression" })
    ),
    ...within(),
  ];
};

const RUST_COMMENTS: ReadonlySet<string> = new Set([
  "block_comment",
  "line_comment",
]);

export const rustChildren = (
  node: RustNode | null | undefined
): ReadonlyArray<RustNode> => {
  const children = node?.namedChildren ?? [];
  const isComment = (child: RustNode) => RUST_COMMENTS.has(child.type);
  return A.some(children, isComment)
    ? A.filter(children, (child) => !isComment(child))
    : children;
};

const RUST_ATTRIBUTES: ReadonlySet<string> = new Set([
  "attribute_item",
  "inner_attribute_item",
]);

export const isRustAttribute = (node: RustNode): boolean =>
  RUST_ATTRIBUTES.has(node.type);

const RUST_INERT: ReadonlySet<string> = new Set([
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

const RUST_STRUCTURAL: ReadonlySet<string> = new Set([
  "abstract_type",
  "arguments",
  "array_expression",
  "array_type",
  "assignment_expression",
  "associated_type",
  "async_block",
  "await_expression",
  "base_field_initializer",
  "binary_expression",
  "block",
  "bounded_type",
  "bracketed_type",
  "break_expression",
  "call_expression",
  "captured_pattern",
  "closure_expression",
  "closure_parameters",
  "compound_assignment_expr",
  "const_block",
  "const_item",
  "const_parameter",
  "declaration_list",
  "dynamic_type",
  "else_clause",
  "enum_item",
  "enum_variant",
  "enum_variant_list",
  "expression_statement",
  "field_declaration",
  "field_declaration_list",
  "field_expression",
  "field_initializer",
  "field_initializer_list",
  "field_pattern",
  "for_expression",
  "foreign_mod_item",
  "function_item",
  "function_signature_item",
  "function_type",
  "gen_block",
  "generic_function",
  "generic_pattern",
  "generic_type",
  "generic_type_with_turbofish",
  "higher_ranked_trait_bound",
  "if_expression",
  "impl_item",
  "index_expression",
  "let_chain",
  "let_condition",
  "let_declaration",
  "loop_expression",
  "macro_definition",
  "macro_invocation",
  "macro_rule",
  "match_arm",
  "match_block",
  "match_expression",
  "match_pattern",
  "mod_item",
  "mut_pattern",
  "negative_literal",
  "or_pattern",
  "ordered_field_declaration_list",
  "parameter",
  "parameters",
  "parenthesized_expression",
  "pointer_type",
  "qualified_type",
  "range_expression",
  "range_pattern",
  "ref_pattern",
  "reference_expression",
  "reference_pattern",
  "reference_type",
  "removed_trait_bound",
  "return_expression",
  "scoped_identifier",
  "scoped_type_identifier",
  "shorthand_field_initializer",
  "slice_pattern",
  "source_file",
  "static_item",
  "struct_expression",
  "struct_item",
  "struct_pattern",
  "token_repetition",
  "token_repetition_pattern",
  "token_tree",
  "token_tree_pattern",
  "trait_bounds",
  "trait_item",
  "try_block",
  "try_expression",
  "tuple_expression",
  "tuple_pattern",
  "tuple_struct_pattern",
  "tuple_type",
  "type_arguments",
  "type_binding",
  "type_cast_expression",
  "type_item",
  "type_parameter",
  "type_parameters",
  "unary_expression",
  "union_item",
  "unsafe_block",
  "variadic_parameter",
  "where_clause",
  "where_predicate",
  "while_expression",
  "yield_expression",
]);

export const rustRole = (kind: string): NodeRole => {
  if (
    kind === "float_literal" ||
    kind === "integer_literal" ||
    RUST_ATTRIBUTES.has(kind)
  )
    return "value";
  if (RUST_INERT.has(kind)) return "inert";
  return RUST_STRUCTURAL.has(kind) ? "structural" : "unhandled";
};

export const RUST_GRAMMAR: Grammar<RustNode> = {
  childrenOf: rustChildren,
  idOf: (node) => node.id,
  roleOf: (node) =>
    isRustAttribute(node) && node.namedChildren[0]?.namedChildCount === 1
      ? "inert"
      : rustRole(node.type),
};

const RUST_INERT_ATTRIBUTES: ReadonlySet<string> = new Set([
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

const literalsIn = (node: RustNode): ReadonlyArray<RustNode> =>
  rustRole(node.type) === "value"
    ? [node]
    : A.flatMap(rustChildren(node), literalsIn);

export const rustAttributeValues = (input: {
  readonly isShadowed: (name: string) => boolean;
  readonly item: RustNode;
}): ReadonlyArray<RustNode> => {
  const nameOf = (path: RustNode | null | undefined): string =>
    path?.type === "identifier" ? Str.replace(/^r#/u, "")(path.text) : "";
  const isInert = (name: string): boolean =>
    RUST_INERT_ATTRIBUTES.has(name) && !input.isShadowed(name);
  const guarded = (tree: RustNode): ReadonlyArray<RustNode> => {
    const tokens = rustChildren(tree);
    const commas = A.filter(tree.children, (token) => token.text === ",");
    return A.flatMap(tokens, (token) => {
      if (token.startIndex < (commas[0]?.endIndex ?? 0))
        return literalsIn(token);
      const head = token.type === "token_tree" ? token.previousSibling : null;
      const name = head?.previousSibling?.text === "::" ? "" : nameOf(head);
      if (isInert(name)) return literalsIn(token);
      return name === "cfg_attr" ? guarded(token) : [token];
    });
  };
  return A.flatMap(rustChildren(input.item), (attribute) => {
    const [path, ...values] = rustChildren(attribute);
    const name = nameOf(path);
    if (isInert(name)) return A.flatMap(values, literalsIn);
    return name === "cfg_attr" ? A.flatMap(values, guarded) : values;
  });
};

const RUST_GENERIC_INERT: ReadonlySet<string> = new Set([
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

const RUST_GENERIC_CONSTANTS: ReadonlySet<string> = new Set([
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

const RUST_NAMED_TYPES: ReadonlySet<string> = new Set([
  "array_type",
  "const_parameter",
  "scoped_type_identifier",
  "type_identifier",
]);

export const rustGenericRole = (kind: string): RustGenericRole => {
  if (RUST_GENERIC_INERT.has(kind)) return "inert";
  if (RUST_GENERIC_CONSTANTS.has(kind)) return "constant";
  return RUST_NESTED_TYPES.has(kind) || RUST_NAMED_TYPES.has(kind)
    ? "type"
    : "unhandled";
};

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

interface Trail<N> {
  readonly parent: Trail<N> | undefined;
  readonly node: N;
  readonly edge: string;
  readonly depth: number;
}

const trace = <N, T>(
  trail: Trail<N> | undefined,
  pick: (entry: Trail<N>) => T
) => {
  const items: Array<T> = [];
  for (let entry = trail; entry !== undefined; entry = entry.parent)
    items[entry.depth - 1] = pick(entry);
  return items;
};

class WalkContext<N> implements AstWalkContext<N> {
  readonly kind: string;
  readonly depth: number;
  readonly parent: N | undefined;
  readonly #trail: Trail<N> | undefined;
  #ancestors?: ReadonlyArray<N>;
  #path?: ReadonlyArray<string>;

  constructor(kind: string, trail: Trail<N> | undefined) {
    this.kind = kind;
    this.depth = trail?.depth ?? 0;
    this.parent = trail?.node;
    this.#trail = trail;
  }

  get ancestors() {
    return (this.#ancestors ??= trace(this.#trail, (entry) => entry.node));
  }

  get path() {
    return (this.#path ??= trace(this.#trail, (entry) => entry.edge));
  }
}

function* iterate<T>(items: Iterable<T>) {
  for (const item of items) yield item;
}

const arrayValues: unknown = Object.getOwnPropertyDescriptor(
  Array.prototype,
  "values"
)?.value;
const plainArray = <T>(items: Iterable<T>): items is Array<T> =>
  A.isArray(items) &&
  !isProxy(items) &&
  Object.getPrototypeOf(items) === Array.prototype &&
  Object.getOwnPropertyDescriptor(items, Symbol.iterator) === undefined &&
  Object.getOwnPropertyDescriptor(Array.prototype, Symbol.iterator)?.value ===
    arrayValues;
const each = <T>(items: Iterable<T>) =>
  plainArray(items) ? items : iterate(items);

export const walkAst = <N>(input: AstWalkInput<N>): AstWalkResult<N> => {
  const { adapter, classification, handlers, onHandled, onVisit, root } = input;
  const unhandled: Array<UnhandledAstNode<N>> = [];
  const active = new Set<unknown>();
  let visitedCount = 0;
  let handledCount = 0;
  let traversedCount = 0;
  let inertCount = 0;

  interface Frame {
    readonly node: N;
    readonly trail: Trail<N> | undefined;
    readonly children:
      | Array<AstChildEntry<N>>
      | Generator<AstChildEntry<N>, void>;
    index: number;
  }
  const pending: Array<Frame> = [];
  const visit = (node: N, trail: Trail<N> | undefined) => {
    const kind = adapter.kindOf(node);
    const outcome = classifyAstNodeKind({ kind, table: classification });
    if (outcome._tag === "Unclassified") {
      const loc = adapter.locationOf(node);
      unhandled.push({
        _tag: "UnhandledAstNode",
        kind,
        node,
        path: trace(trail, (entry) => entry.edge),
        reason: outcome.reason,
        ...(loc.line === undefined ? {} : { line: loc.line }),
        ...(loc.column === undefined ? {} : { column: loc.column }),
        ...(loc.start === undefined ? {} : { start: loc.start }),
        ...(loc.end === undefined ? {} : { end: loc.end }),
      });
      return;
    }
    visitedCount += 1;
    const role = outcome.classification;
    let context: WalkContext<N> | undefined;
    if (onVisit) {
      context = new WalkContext(kind, trail);
      onVisit(node, role, context);
    }
    if (role === "Handled") {
      handledCount += 1;
      const control = handlers?.[kind]?.(
        node,
        (context ??= new WalkContext(kind, trail))
      );
      const general = onHandled?.(
        node,
        context ?? new WalkContext(kind, trail)
      );
      if (control === "stop" || general === "stop") return;
    }
    if (role === "ProvenInert") {
      inertCount += 1;
      return;
    }
    if (role === "TraverseChildren") traversedCount += 1;
    if (active.has(node)) return;
    const children = each(adapter.childrenOf(node));
    if (A.isArray(children) && children.length === 0) return;
    active.add(node);
    pending.push({ node, trail, index: 0, children });
  };
  visit(root, undefined);
  try {
    while (pending.length > 0) {
      const frame = pending.pop();
      if (frame === undefined) break;
      const { children } = frame;
      let child: AstChildEntry<N>;
      if (A.isArray(children)) {
        if (frame.index >= children.length) {
          active.delete(frame.node);
          continue;
        }
        const entry = children[frame.index++];
        if (entry === undefined) throw new TypeError("Missing AST child");
        child = entry;
      } else {
        const next = children.next();
        if (next.done) {
          active.delete(frame.node);
          continue;
        }
        child = next.value;
      }
      pending.push(frame);
      visit(child.node, {
        parent: frame.trail,
        node: frame.node,
        edge: child.edge,
        depth: (frame.trail?.depth ?? 0) + 1,
      });
    }
  } catch (error) {
    for (const frame of pending.reverse()) {
      try {
        if (!A.isArray(frame.children)) frame.children.return(undefined);
      } catch {
        continue;
      }
    }
    throw error;
  }
  return {
    handledCount,
    inertCount,
    ok: unhandled.length === 0,
    traversedCount,
    unhandled,
    visitedCount,
  };
};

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

const TS_JS_TRAVERSE_CHILDREN: ReadonlySet<string> = new Set([
  ...JS_STRUCTURAL,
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
]);

export const TS_JS_WALKER_PRESET: AstWalkerPreset<JsNode> = {
  adapter: {
    childrenOf: jsChildEntries,
    kindOf: jsKind,
    locationOf: jsLocationOf,
  },
  name: "ts-js",
  provenInert: TS_JS_PROVEN_INERT,
  traverseChildren: TS_JS_TRAVERSE_CHILDREN,
};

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

const RUST_WALKER_TRAVERSE_CHILDREN: ReadonlySet<string> = new Set([
  ...RUST_STRUCTURAL,
  "attribute",
  "attribute_item",
  "float_literal",
  "inner_attribute_item",
  "integer_literal",
]);

export const RUST_WALKER_PRESET: AstWalkerPreset<RustTreeNode> = {
  adapter: {
    childrenOf: rustChildEntries,
    kindOf: (node) => node.type,
    locationOf: rustLocationOf,
  },
  name: "rust",
  provenInert: RUST_WALKER_PROVEN_INERT,
  traverseChildren: RUST_WALKER_TRAVERSE_CHILDREN,
};
