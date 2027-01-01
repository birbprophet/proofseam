import { isProxy } from "node:util/types";

import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type {
  AstChildEntry,
  AstWalkContext,
  AstWalkInput,
  AstWalkResult,
  Grammar,
  JsNode,
  JsPatternPart,
  NodeRole,
  RustGenericRole,
  SyntaxAudit,
  Trail,
  UnhandledAstNode,
} from "./ast-walker-presets.ts";
import {
  astWalkerPresetOps,
  classifyAstNodeKind,
  isJsNode,
  JS_LEAVES,
  JS_TYPE_ONLY,
  jsKind,
  RUST_ATTRIBUTES,
  RUST_COMMENTS,
  RUST_GENERIC_CONSTANTS,
  RUST_GENERIC_INERT,
  RUST_INERT,
  RUST_INERT_ATTRIBUTES,
  RUST_NAMED_TYPES,
  RUST_NESTED_TYPES,
} from "./ast-walker-presets.ts";

export {
  asJsNode,
  classifyAstNodeKind,
  classifyWithPreset,
  JS_AST_METADATA_KEYS,
  JS_TYPE_ONLY,
  jsChildEntries,
  jsKind,
  RUST_NESTED_TYPES,
} from "./ast-walker-presets.ts";
export type {
  AstChildEntry,
  AstNodeClassification,
  AstNodeClassificationTable,
  AstNodeLocation,
  AstWalkContext,
  AstWalkControl,
  AstWalkerAdapter,
  AstWalkerPreset,
  AstWalkInput,
  AstWalkResult,
  ClassificationOutcome,
  Grammar,
  JsNode,
  JsPatternPart,
  JsVal,
  NodeRole,
  RustGenericRole,
  RustTreeNode,
  SyntaxAudit,
  UnhandledAstNode,
} from "./ast-walker-presets.ts";

const { makeRustWalkerPreset, makeTsJsWalkerPreset, trace } =
  astWalkerPresetOps;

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

export const rustChildren = (
  node: RustNode | null | undefined
): ReadonlyArray<RustNode> => {
  const children = node?.namedChildren ?? [];
  const isComment = (child: RustNode) => RUST_COMMENTS.has(child.type);
  return A.some(children, isComment)
    ? A.filter(children, (child) => !isComment(child))
    : children;
};

export const isRustAttribute = (node: RustNode): boolean =>
  RUST_ATTRIBUTES.has(node.type);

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

export const rustGenericRole = (kind: string): RustGenericRole => {
  if (RUST_GENERIC_INERT.has(kind)) return "inert";
  if (RUST_GENERIC_CONSTANTS.has(kind)) return "constant";
  return RUST_NESTED_TYPES.has(kind) || RUST_NAMED_TYPES.has(kind)
    ? "type"
    : "unhandled";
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

export const TS_JS_WALKER_PRESET = makeTsJsWalkerPreset(JS_STRUCTURAL);
export const RUST_WALKER_PRESET = makeRustWalkerPreset(RUST_STRUCTURAL);
