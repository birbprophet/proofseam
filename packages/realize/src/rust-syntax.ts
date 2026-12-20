import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as O from "effect/Option";
import * as S from "effect/String";
import { Language, type Node, Parser, type Tree } from "web-tree-sitter";

export type RustNode = Node;
type Span = readonly [number, number];

const findWasmAsset = (pkg: string, file: string): string => {
  let cursor = dirname(fileURLToPath(import.meta.url));
  for (;;) {
    const candidate = join(cursor, "node_modules", pkg, file);
    if (existsSync(candidate)) return candidate;
    const parent = dirname(cursor);
    if (parent === cursor) throw new Error(`Missing WASM asset ${pkg}/${file}`);
    cursor = parent;
  }
};

await Parser.init({
  wasmBinary: readFileSync(
    findWasmAsset("web-tree-sitter", "web-tree-sitter.wasm")
  ),
});
const rustLanguage = await Language.load(
  readFileSync(findWasmAsset("tree-sitter-rust", "tree-sitter-rust.wasm"))
);
const rustParser = new Parser();
rustParser.setLanguage(rustLanguage);

export const withRustTree = <T>(i: {
  readonly src: string;
  readonly fn: (tree: Tree) => T;
}): T => {
  const tree = rustParser.parse(i.src);
  if (tree === null) throw new Error("Failed to parse Rust source");
  try {
    return i.fn(tree);
  } finally {
    tree.delete();
  }
};

const MASKED_NODES = new Set([
  "line_comment",
  "block_comment",
  "string_literal",
  "raw_string_literal",
  "char_literal",
]);

const blankSpans = (src: string, spans: ReadonlyArray<Span>): string => {
  if (spans.length === 0) return src;
  const out = S.split("")(src);
  for (const [start, end] of spans) {
    const hi = Math.min(end, out.length);
    for (let k = Math.max(0, start); k < hi; k += 1)
      if (out[k] !== "\n") out[k] = " ";
  }
  return A.join(out, "");
};

const collectMaskedSpans = (node: Node, out: Array<Span>): void => {
  if (MASKED_NODES.has(node.type)) {
    out.push([node.startIndex, node.endIndex]);
    return;
  }
  for (const child of node.children) collectMaskedSpans(child, out);
};

export const maskRustSource = (i: {
  readonly src: string;
  readonly allowErrors?: boolean;
  readonly keepQuotes?: boolean;
}): string | undefined =>
  withRustTree({
    src: i.src,
    fn: (tree) => {
      if (i.allowErrors !== true && tree.rootNode.hasError) return undefined;
      const spans: Array<Span> = [];
      if (i.keepQuotes === true) {
        collectMaskedSpans(tree.rootNode, spans);
        const out = S.split("")(i.src);
        for (const [start, end] of spans) {
          const hi = Math.min(end, out.length);
          const isChar = i.src[start] === "'" || i.src[start + 1] === "'";
          for (let k = Math.max(0, start); k < hi; k += 1)
            if (out[k] !== "\n") out[k] = " ";
          if (hi - start >= 2) {
            const ch = i.src[start] ?? "";
            if (isChar) {
              out[start] = "'";
              out[hi - 1] = "'";
            } else if (ch === '"' || ch === "r" || ch === "b" || ch === "c") {
              out[start] = '"';
              out[hi - 1] = '"';
            }
          }
        }
        return A.join(out, "");
      }
      collectMaskedSpans(tree.rootNode, spans);
      return blankSpans(i.src, spans);
    },
  });

export const unrawIdent = (raw: string): string => S.replace(/^r#/u, "")(raw);

const isCfgTestAttribute = (node: Node): boolean => {
  if (node.type !== "attribute_item") return false;
  const attr = O.getOrUndefined(
    A.findFirst(node.namedChildren, (c) => c.type === "attribute")
  );
  if (attr === undefined) return false;
  const name = O.getOrUndefined(
    A.findFirst(attr.namedChildren, (c) => !isTrivia(c))
  );
  if (name === undefined || name.type !== "identifier" || name.text !== "cfg")
    return false;
  const args = attr.childForFieldName("arguments");
  if (args === null) return false;
  const inner = A.filter(args.namedChildren, (c) => !isTrivia(c));
  return (
    inner.length === 1 &&
    inner[0]?.type === "identifier" &&
    inner[0].text === "test"
  );
};

export const isTestAttribute = (node: Node): boolean => {
  if (isCfgTestAttribute(node)) return true;
  if (node.type !== "attribute_item") return false;
  const attr = O.getOrUndefined(
    A.findFirst(node.namedChildren, (c) => c.type === "attribute")
  );
  if (attr === undefined) return false;
  const parts = A.filter(attr.namedChildren, (c) => !isTrivia(c));
  return (
    parts.length === 1 &&
    parts[0]?.type === "identifier" &&
    parts[0].text === "test"
  );
};

const RUST_ITEM_TYPES = new Set([
  "const_item",
  "enum_item",
  "extern_crate_declaration",
  "foreign_mod_item",
  "function_item",
  "function_signature_item",
  "impl_item",
  "macro_definition",
  "mod_item",
  "static_item",
  "struct_item",
  "trait_item",
  "type_item",
  "union_item",
  "use_declaration",
]);

const isTrivia = (node: Node): boolean =>
  node.type === "line_comment" || node.type === "block_comment";

const collectCfgTestSpansInNode = (
  node: Node,
  spans: Array<Span>,
  itemContainer: boolean
): boolean => {
  if (node.type === "macro_invocation" || node.type === "macro_definition")
    return true;
  if (!itemContainer) {
    if (isCfgTestAttribute(node)) return false;
    for (const child of node.namedChildren) {
      if (isTrivia(child)) continue;
      if (
        !collectCfgTestSpansInNode(
          child,
          spans,
          child.type === "declaration_list"
        )
      )
        return false;
    }
    return true;
  }
  const kids = A.filter(node.namedChildren, (c) => !isTrivia(c));
  let i = 0;
  while (i < kids.length) {
    const cur = kids[i];
    if (cur === undefined) break;
    if (cur.type === "attribute_item") {
      let j = i;
      let hasCfgTest = false;
      while (j < kids.length && kids[j]?.type === "attribute_item") {
        const attrNode = kids[j];
        if (attrNode !== undefined && isCfgTestAttribute(attrNode))
          hasCfgTest = true;
        j += 1;
      }
      if (!hasCfgTest) {
        i = j;
        continue;
      }
      const target = kids[j];
      if (target === undefined || !RUST_ITEM_TYPES.has(target.type))
        return false;
      spans.push([cur.startIndex, target.endIndex]);
      i = j + 1;
      continue;
    }
    if (!collectCfgTestSpansInNode(cur, spans, false)) return false;
    i += 1;
  }
  return true;
};

export const stripRustCfgTestAst = (src: string): string | undefined =>
  withRustTree({
    src,
    fn: (tree) => {
      if (tree.rootNode.hasError) return undefined;
      const spans: Array<Span> = [];
      if (!collectCfgTestSpansInNode(tree.rootNode, spans, true))
        return undefined;
      return blankSpans(src, spans);
    },
  });

const hasLexicalError = (node: Node): boolean => {
  if (node.isError) return true;
  if (
    (node.type === "block_comment" ||
      node.type === "string_literal" ||
      node.type === "raw_string_literal" ||
      node.type === "char_literal") &&
    node.hasError
  )
    return true;
  for (const child of node.children) if (hasLexicalError(child)) return true;
  return false;
};

export const analyzeRustAst = (i: {
  readonly src: string;
  readonly excludeCfgTest: boolean;
}):
  | {
      readonly mask: string;
      readonly strippedSrc: string | undefined;
      readonly strippedMask: string | undefined;
    }
  | undefined =>
  withRustTree({
    src: i.src,
    fn: (tree) => {
      if (hasLexicalError(tree.rootNode)) return undefined;
      const maskSpans: Array<Span> = [];
      collectMaskedSpans(tree.rootNode, maskSpans);
      const mask = blankSpans(i.src, maskSpans);
      if (!i.excludeCfgTest)
        return { mask, strippedSrc: i.src, strippedMask: mask };
      const testSpans: Array<Span> = [];
      if (
        tree.rootNode.hasError ||
        !collectCfgTestSpansInNode(tree.rootNode, testSpans, true)
      )
        return { mask, strippedSrc: undefined, strippedMask: undefined };
      return {
        mask,
        strippedSrc: blankSpans(i.src, testSpans),
        strippedMask: blankSpans(mask, testSpans),
      };
    },
  });

export const extractFunctionNamesAst = (i: {
  readonly code: string;
  readonly modulePath?: ReadonlyArray<string>;
}): ReadonlyArray<string> =>
  withRustTree({
    src: i.code,
    fn: (tree) => {
      const found: Array<string> = [];
      const visit = (
        node: Node,
        mods: ReadonlyArray<string>,
        ctx: "root" | "mod" | "impl" | "trait" | "nested"
      ): void => {
        if (
          node.type === "macro_invocation" ||
          node.type === "macro_definition"
        )
          return;
        if (
          node.type === "attribute_item" ||
          node.type === "inner_attribute_item"
        )
          return;
        if (node.type === "mod_item") {
          const nameNode = node.childForFieldName("name");
          const body = node.childForFieldName("body");
          if (nameNode !== null && body !== null) {
            const nextMods = [...mods, unrawIdent(nameNode.text)];
            for (const child of body.namedChildren)
              visit(child, nextMods, "mod");
          }
          return;
        }
        if (node.type === "impl_item" || node.type === "trait_item") {
          const nextCtx = node.type === "impl_item" ? "impl" : "trait";
          const body = node.childForFieldName("body");
          if (body !== null)
            for (const child of body.namedChildren) visit(child, mods, nextCtx);
          return;
        }
        if (
          node.type === "function_item" ||
          node.type === "function_signature_item"
        ) {
          const nameNode = node.childForFieldName("name");
          if (nameNode !== null) {
            const nm = unrawIdent(nameNode.text);
            const pfx = ctx === "root" || ctx === "mod" ? "" : ctx;
            const base = i.modulePath === undefined ? [] : mods;
            found.push(
              pfx === ""
                ? A.join([...base, nm], "::")
                : A.join([...base, pfx, nm], "::")
            );
          }
          const body = node.childForFieldName("body");
          if (body !== null)
            for (const child of body.namedChildren)
              visit(child, mods, "nested");
          return;
        }
        const nextCtx = node.type === "source_file" ? ctx : "nested";
        for (const child of node.namedChildren) visit(child, mods, nextCtx);
      };
      visit(tree.rootNode, i.modulePath ?? [], "root");
      return found;
    },
  });
