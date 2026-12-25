import * as A from "effect/Array";
import * as Rec from "effect/Record";
import type { Node as RustNode } from "web-tree-sitter";

export type JsNode = Record<string, unknown>;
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

export const jsTypeExpressions = (node: JsNode): ReadonlyArray<JsNode> => {
  const kind = jsKind(node);
  const keyed = JS_KEYED_IN_TYPES.has(kind) && node["computed"] === true;
  return A.flatMap(jsChildren(node), (child) =>
    (keyed && child === node["key"]) ||
    (kind === "AssignmentPattern" && child === node["right"])
      ? [child]
      : jsTypeExpressions(child)
  );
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
    return jsTypeExpressions(node).length > 0 ? "value" : "inert";
  return JS_STRUCTURAL.has(kind) ? "structural" : "unhandled";
};

export const JS_GRAMMAR: Grammar<JsNode> = {
  childrenOf: jsChildren,
  idOf: (node) => node,
  roleOf: jsRole,
};

export interface JsPatternVisitor {
  readonly decorator: (node: unknown) => void;
  readonly initializer: (pattern: JsNode) => void;
  readonly key: (property: JsNode) => void;
  readonly target: (node: JsNode) => void;
}

export const visitJsPattern = (input: {
  readonly pattern: unknown;
  readonly visitor: JsPatternVisitor;
}): void => {
  const { pattern, visitor } = input;
  if (!isJsNode(pattern)) return;
  const each = (nodes: unknown, visit: (node: unknown) => void): void => {
    if (A.isArray(nodes)) for (const node of nodes) visit(node);
  };
  const descend = (node: unknown): void =>
    visitJsPattern({ pattern: node, visitor });
  each(pattern["decorators"], visitor.decorator);
  switch (jsKind(pattern)) {
    case "Identifier":
      return;
    case "AssignmentPattern":
      descend(pattern["left"]);
      visitor.initializer(pattern);
      return;
    case "RestElement":
      descend(pattern["argument"]);
      return;
    case "TSParameterProperty":
      descend(pattern["parameter"]);
      return;
    case "ArrayPattern":
      each(pattern["elements"], descend);
      return;
    case "ObjectPattern":
      each(pattern["properties"], descend);
      return;
    case "Property":
      visitor.key(pattern);
      descend(pattern["value"]);
      return;
    default:
      visitor.target(pattern);
  }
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
