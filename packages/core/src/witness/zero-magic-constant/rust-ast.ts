import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../../contract/index.ts";
import { rustChildren } from "../ast-walker.ts";
import { unrawRust } from "../zero-magic-provenance.ts";
import { clipExpr } from "./shared.ts";

export const RUST_SKIP_TYPES = new Set([
  "line_comment",
  "block_comment",
  "use_declaration",
  "extern_crate_declaration",
  "lifetime",
  "label",
]);

export const RUST_LEXICAL_ITEMS = new Set([
  "block",
  "enum_item",
  "function_item",
  "function_signature_item",
  "impl_item",
  "mod_item",
  "struct_item",
  "trait_item",
  "type_item",
  "union_item",
]);

export const RUST_TYPE_CONTAINERS = new Set(["Box", "Option"]);
export const RUST_VALUE_WRAPPERS = new Set(["Err", "Ok", "Some"]);
export const RUST_UNWRAPPERS = new Set(["expect", "unwrap"]);

export const RUST_FOLD_OPS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "<<",
  ">>",
  "|",
  "&",
  "^",
]);

export const RUST_FOLD_METHODS = new Set([
  "pow",
  "powi",
  "powf",
  "checked_pow",
  "saturating_pow",
  "wrapping_pow",
  "overflowing_pow",
  "checked_add",
  "checked_sub",
  "checked_mul",
  "checked_div",
  "saturating_add",
  "saturating_sub",
  "saturating_mul",
  "wrapping_add",
  "wrapping_sub",
  "wrapping_mul",
  "wrapping_div",
]);

export const RUST_COERCE_ASSOC = new Set(["from_str", "from_str_radix"]);

export const rustSpan = (node: RustNode): C.ZeroMagicConstantSpan => ({
  start: node.startIndex,
  end: Math.max(node.startIndex, node.endIndex),
  line: node.startPosition.row + 1,
  column: node.startPosition.column + 1,
  endLine: node.endPosition.row + 1,
  endColumn: node.endPosition.column + 1,
});

const findFirstRustError = (node: RustNode): RustNode | undefined => {
  if (node.isError || node.isMissing) return node;
  for (const child of node.children) {
    const found = findFirstRustError(child);
    if (found !== undefined) return found;
  }
  return undefined;
};

export const unwrapRust = (node: RustNode | null): RustNode | null => {
  let cur = node;
  while (cur !== null) {
    if (cur.type === "parenthesized_expression") {
      cur = rustChildren(cur)[0] ?? null;
    } else if (cur.type === "type_cast_expression") {
      cur = cur.childForFieldName("value");
    } else if (cur.type === "try_expression") {
      cur = rustChildren(cur)[0] ?? null;
    } else if (cur.type === "reference_expression") {
      cur = cur.childForFieldName("value");
    } else {
      break;
    }
  }
  return cur;
};

export const rustRootIdent = (node: RustNode | null): string | undefined => {
  let cur = unwrapRust(node);
  while (cur !== null) {
    if (cur.type === "identifier") return unrawRust(cur.text);
    if (cur.type === "field_expression") {
      cur = unwrapRust(cur.childForFieldName("value"));
    } else if (cur.type === "call_expression") {
      const fn = cur.childForFieldName("function");
      const args = rustChildren(cur.childForFieldName("arguments"));
      if (fn !== null && fn.type === "scoped_identifier" && args.length === 1) {
        const fnName = fn.childForFieldName("name")?.text;
        if (fnName === "from" || fnName === "try_from") {
          cur = unwrapRust(args[0] ?? null);
          continue;
        }
      }
      if (fn !== null && fn.type === "field_expression" && args.length === 0) {
        const mName = fn.childForFieldName("field")?.text;
        if (mName === "into" || mName === "try_into") {
          cur = unwrapRust(fn.childForFieldName("value"));
          continue;
        }
      }
      return undefined;
    } else {
      return undefined;
    }
  }
  return undefined;
};

export const isRustConstantName = (name: string): boolean =>
  /^[A-Z]/u.test(name);

const rustPatternNames = (
  node: RustNode | null,
  out: Array<string>
): void => {
  if (node === null) return;
  if (
    node.type === "identifier" ||
    node.type === "shorthand_field_identifier"
  ) {
    const name = unrawRust(node.text);
    if (!isRustConstantName(name)) out.push(name);
    return;
  }
  if (node.type === "match_pattern") {
    rustPatternNames(rustChildren(node)[0] ?? null, out);
    return;
  }
  if (Str.endsWith("_pattern")(node.type)) {
    const type = node.childForFieldName("type");
    for (const c of rustChildren(node))
      if (type === null || c.id !== type.id) rustPatternNames(c, out);
  }
};

export const rustPlaceRoot = (node: RustNode | null): string | undefined => {
  let cur = unwrapRust(node);
  while (
    cur !== null &&
    (cur.type === "field_expression" ||
      cur.type === "index_expression" ||
      cur.type === "unary_expression")
  )
    cur = unwrapRust(rustChildren(cur)[0] ?? null);
  return cur !== null && cur.type === "identifier"
    ? unrawRust(cur.text)
    : undefined;
};

export const rustTokenPath = (node: RustNode): ReadonlyArray<string> => {
  const path = [unrawRust(node.text)];
  if (node.nextSibling?.text === "::") return [];
  let sep = node.previousSibling;
  if (sep?.text === ".") return [];
  while (sep?.text === "::") {
    const head = sep.previousSibling;
    if (head === null) break;
    path.unshift(unrawRust(head.text));
    sep = head.previousSibling;
  }
  return path;
};

const rustMutationTarget = (node: RustNode): RustNode | null => {
  if (
    node.type === "assignment_expression" ||
    node.type === "compound_assignment_expr"
  )
    return node.childForFieldName("left");
  return node.type === "reference_expression" &&
    A.some(rustChildren(node), (c) => c.type === "mutable_specifier")
    ? node.childForFieldName("value")
    : null;
};

const RUST_MUTATIONS = [
  "assignment_expression",
  "compound_assignment_expr",
  "reference_expression",
];

export const rustMutatedNames = (root: RustNode): ReadonlySet<string> => {
  const out = new Set<string>();
  for (const node of root.descendantsOfType(RUST_MUTATIONS)) {
    const name = rustPlaceRoot(rustMutationTarget(node));
    if (name !== undefined) out.add(name);
  }
  return out;
};

export const rustBinaryOp = (node: RustNode): string => {
  for (const child of node.children) {
    if (!child.isNamed && RUST_FOLD_OPS.has(child.text)) return child.text;
  }
  return "";
};

export const rustUnaryOp = (node: RustNode): string => {
  const first = node.children[0];
  return first !== undefined && !first.isNamed ? first.text : "";
};

export const isRustStringLit = (node: RustNode | null): boolean => {
  const cur = unwrapRust(node);
  return (
    cur !== null &&
    (cur.type === "string_literal" || cur.type === "raw_string_literal")
  );
};

const rustParseErrorFinding = (
  file: string,
  root: RustNode
): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const errNode = findFirstRustError(root) ?? root;
  const span = rustSpan(errNode);
  return [
    {
      code: "unparseable-source",
      file,
      span,
      line: span.line,
      column: span.column,
      expression: clipExpr(errNode.text || "<syntax-error>"),
      category: "syntax-or-target",
      message: `Unparseable Rust source near line ${String(span.line)}`,
    },
  ];
};

export const rustAstOps = { rustParseErrorFinding, rustPatternNames };
