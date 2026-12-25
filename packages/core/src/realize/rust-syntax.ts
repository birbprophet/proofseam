import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as O from "effect/Option";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as S from "effect/String";
import { Language, type Node, Parser, type Tree } from "web-tree-sitter";

import { OutsideProfileDiagnostic } from "../contract/index.ts";
import { startParserRuntime } from "../contract/parser-runtime.ts";

export type RustNode = Node;
type Span = readonly [number, number];

interface EmbeddedFile extends Blob {
  readonly name?: string;
}

declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;

const embeddedAsset = (file: string): EmbeddedFile | undefined => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === file ||
      (f.name !== undefined && S.endsWith(`/${file}`)(f.name))
    )
      return f;
  }
  return undefined;
};

type LoadWasmAsset = (pkg: string, file: string) => Promise<Uint8Array>;

const loadWasm: LoadWasmAsset = async (pkg, file) => {
  const embedded = embeddedAsset(file);
  if (embedded !== undefined)
    return new Uint8Array(await embedded.arrayBuffer());
  for (let cur = dirname(fileURLToPath(import.meta.url)); ;) {
    const p = join(cur, "node_modules", pkg, file);
    if (existsSync(p)) return readFileSync(p);
    const par = dirname(cur);
    if (par === cur) throw new Error(`Missing WASM asset ${pkg}/${file}`);
    cur = par;
  }
};

export class RustSyntaxUnavailable extends Schema.TaggedError<
  RustSyntaxUnavailable,
  { readonly brand: unique symbol }
>()("RustSyntaxUnavailable", {
  code: Schema.Literals(["unprepared", "load-failed"]),
  message: Schema.String,
}) {}

const unavailable = (code: RustSyntaxUnavailable["code"], reason: string) =>
  RustSyntaxUnavailable.make({
    code,
    message: `Rust parser unavailable: ${reason}`,
  });

let parser: Parser | undefined;
let pending: Promise<void> | undefined;

const isRuntimeReady = (): boolean =>
  Result.isSuccess(
    Result.try(() => {
      new Parser().delete();
    })
  );

const startParser = async (load: LoadWasmAsset): Promise<void> => {
  const grammar = await load("tree-sitter-rust", "tree-sitter-rust.wasm");
  const runtime = await load("web-tree-sitter", "web-tree-sitter.wasm");
  await startParserRuntime(async () => {
    if (!isRuntimeReady()) await Parser.init({ wasmBinary: runtime });
  });
  const started = new Parser();
  started.setLanguage(await Language.load(grammar));
  parser = started;
};

export const prepareRustSyntax = (
  load: LoadWasmAsset = loadWasm
): E.Effect<void, RustSyntaxUnavailable> =>
  E.suspend(() =>
    parser === undefined
      ? E.tryPromise({
          try: () =>
            (pending ??= startParser(load).finally(() => {
              pending = undefined;
            })),
          catch: (error) =>
            unavailable(
              "load-failed",
              error instanceof Error ? error.message : String(error)
            ),
        })
      : E.void
  );

const parseRust = (src: string): Tree => {
  if (parser === undefined)
    throw unavailable("unprepared", "run prepareRustSyntax first");
  const tree = parser.parse(src);
  if (!tree) throw new Error("Failed to parse Rust source");
  return tree;
};
const isTriv = (n: Node) =>
  n.type === "line_comment" || n.type === "block_comment";
const leavesOf = (n: Node, out: Array<Node>): Array<Node> => {
  if (isTriv(n)) return out;
  if (n.childCount === 0) {
    if (!n.isMissing) out.push(n);
  } else for (const c of n.children) leavesOf(c, out);
  return out;
};
const rawIdentBorrows = (root: Node): ReadonlyArray<number> => {
  const ls = leavesOf(root, []);
  return A.flatMap(ls, (n, k) => {
    const [amp, next] = [ls[k - 1], ls[k + 1]?.text];
    return n.type === "raw" &&
      amp?.type === "&" &&
      next !== "const" &&
      next !== "mut"
      ? [amp.startIndex]
      : [];
  });
};
const parseRawIdents = (src: string): Tree => {
  const tree = parseRust(src);
  if (!tree.rootNode.hasError) return tree;
  let cur = src;
  let at = rawIdentBorrows(tree.rootNode);
  while (at.length > 0) {
    const out = S.split("")(cur);
    for (const k of at) out[k] = "*";
    cur = A.join(out, "");
    const next = parseRust(cur);
    if (!next.rootNode.hasError) {
      tree.delete();
      return next;
    }
    at = rawIdentBorrows(next.rootNode);
    next.delete();
  }
  return tree;
};

export const withRustTree = <T>(i: {
  readonly src: string;
  readonly fn: (tree: Tree) => T;
}): T => {
  const tree = parseRawIdents(i.src);
  const outcome = Result.try(() => i.fn(tree));
  tree.delete();
  return Result.match(outcome, {
    onFailure: (error) => {
      throw error;
    },
    onSuccess: (value) => value,
  });
};

const MASK = new Set([
  "line_comment",
  "block_comment",
  "string_literal",
  "raw_string_literal",
  "char_literal",
]);
const ITEMS = new Set([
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
const LEX = new Set([
  "block_comment",
  "string_literal",
  "raw_string_literal",
  "char_literal",
]);
const SKIP_FN = new Set([
  "macro_invocation",
  "macro_definition",
  "attribute_item",
  "inner_attribute_item",
]);
const kids = (n: Node) => A.filter(n.namedChildren, (c) => !isTriv(c));

const blank = (src: string, spans: ReadonlyArray<Span>, keep = false) => {
  if (spans.length === 0) return src;
  const out = S.split("")(src);
  for (const [st, en] of spans) {
    const hi = Math.min(en, out.length);
    for (let k = Math.max(0, st); k < hi; k += 1)
      if (out[k] !== "\n") out[k] = " ";
    if (!keep || hi - st < 2) continue;
    const ch = src[st] ?? "";
    if (ch === "'" || src[st + 1] === "'") [out[st], out[hi - 1]] = ["'", "'"];
    else if (ch === '"' || ch === "r" || ch === "b" || ch === "c")
      [out[st], out[hi - 1]] = ['"', '"'];
  }
  return A.join(out, "");
};
const masked = (n: Node, out: Array<Span>): void => {
  if (MASK.has(n.type)) return void out.push([n.startIndex, n.endIndex]);
  for (const c of n.children) masked(c, out);
};

export const maskRustSource = (i: {
  readonly src: string;
  readonly allowErrors?: boolean;
  readonly keepQuotes?: boolean;
}): string | undefined =>
  withRustTree({
    src: i.src,
    fn: (t) => {
      if (i.allowErrors !== true && t.rootNode.hasError) return undefined;
      const sp: Array<Span> = [];
      masked(t.rootNode, sp);
      return blank(i.src, sp, i.keepQuotes === true);
    },
  });

export const unrawIdent = (raw: string): string => S.replace(/^r#/u, "")(raw);
const attrOf = (n: Node) =>
  n.type === "attribute_item"
    ? O.getOrUndefined(
        A.findFirst(n.namedChildren, (c) => c.type === "attribute")
      )
    : undefined;
const isCfgTest = (n: Node): boolean => {
  const a = attrOf(n);
  const nm = a ? kids(a)[0] : undefined;
  const args = a?.childForFieldName("arguments") ?? null;
  if (nm?.type !== "identifier" || nm.text !== "cfg" || !args) return false;
  const ins = kids(args);
  return (
    ins.length === 1 && ins[0]?.type === "identifier" && ins[0].text === "test"
  );
};
export const isTestAttribute = (n: Node): boolean => {
  if (isCfgTest(n)) return true;
  const a = attrOf(n);
  const ps = a ? kids(a) : [];
  return (
    ps.length === 1 && ps[0]?.type === "identifier" && ps[0].text === "test"
  );
};

export interface RustModuleDecl {
  readonly name: string;
  readonly start: number;
  readonly inline: boolean;
  readonly topLevel: boolean;
  readonly cfgTest: boolean;
}
const hasCfgTest = (n: Node): boolean => {
  for (let p = n.previousNamedSibling; p; p = p.previousNamedSibling) {
    if (isCfgTest(p)) return true;
    if (p.type !== "attribute_item" && !isTriv(p)) return false;
  }
  return false;
};
const moduleDecls = (
  n: Node,
  out: Array<RustModuleDecl>
): ReadonlyArray<RustModuleDecl> => {
  const name = n.type === "mod_item" ? n.childForFieldName("name") : null;
  if (name)
    out.push({
      name: unrawIdent(name.text),
      start: n.startIndex,
      inline: n.childForFieldName("body") !== null,
      topLevel: n.parent?.type === "source_file",
      cfgTest: hasCfgTest(n),
    });
  for (const c of n.namedChildren) moduleDecls(c, out);
  return out;
};
const isAttribute = (n: Node): boolean =>
  n.type === "attribute_item" || n.type === "inner_attribute_item";
const isNameValue = (n: Node): boolean =>
  A.some(
    n.namedChildren,
    (c) => c.type === "attribute" && c.childForFieldName("value") !== null
  );
const isItemMacro = (n: Node): boolean =>
  (isAttribute(n) && !isNameValue(n)) ||
  ((n.parent?.type === "source_file" ||
    n.parent?.type === "declaration_list") &&
    (n.type === "macro_invocation" ||
      (n.type === "expression_statement" &&
        n.namedChildren[0]?.type === "macro_invocation")));
const macroModuleNames = (n: Node, out: Set<string>): ReadonlySet<string> => {
  if (isItemMacro(n)) {
    const ls = leavesOf(n, []);
    for (const [k, leaf] of ls.entries())
      if (ls[k - 1]?.text === "mod") out.add(unrawIdent(leaf.text));
  } else for (const c of n.namedChildren) macroModuleNames(c, out);
  return out;
};

const cfgSpans = (n: Node, sp: Array<Span>, cont: boolean): boolean => {
  if (n.type === "macro_invocation" || n.type === "macro_definition")
    return true;
  if (!cont) {
    if (isCfgTest(n)) return false;
    return A.every(kids(n), (c) =>
      cfgSpans(c, sp, c.type === "declaration_list")
    );
  }
  const ks = kids(n);
  for (let i = 0; i < ks.length;) {
    const cur = ks[i];
    if (!cur) break;
    if (cur.type !== "attribute_item") {
      if (!cfgSpans(cur, sp, false)) return false;
      i += 1;
      continue;
    }
    let [j, hit] = [i, false];
    while (j < ks.length) {
      const a = ks[j];
      if (a?.type !== "attribute_item") break;
      if (isCfgTest(a)) hit = true;
      j += 1;
    }
    if (!hit) {
      i = j;
      continue;
    }
    const tgt = ks[j];
    if (!tgt || !ITEMS.has(tgt.type)) return false;
    sp.push([cur.startIndex, tgt.endIndex]);
    i = j + 1;
  }
  return true;
};

export const stripRustCfgTestAst = (src: string): string | undefined =>
  withRustTree({
    src,
    fn: (t) => {
      if (t.rootNode.hasError) return undefined;
      const sp: Array<Span> = [];
      return cfgSpans(t.rootNode, sp, true) ? blank(src, sp) : undefined;
    },
  });

const lexErr = (n: Node): boolean =>
  n.isError || (LEX.has(n.type) && n.hasError) || A.some(n.children, lexErr);

export interface RustCrateRootAttrs {
  readonly parseOk: boolean;
  readonly hasNoStd: boolean;
  readonly hasForbidUnsafeCode: boolean;
  readonly headerAttributes: ReadonlyArray<string>;
}

const EMPTY_CRATE_ROOT_ATTRS: RustCrateRootAttrs = Object.freeze({
  parseOk: false,
  hasNoStd: false,
  hasForbidUnsafeCode: false,
  headerAttributes: Object.freeze([]),
});

const attrPathNode = (attr: Node): Node | undefined => {
  const ks = kids(attr);
  return ks[0]?.type === "identifier" ? ks[0] : undefined;
};

const isNoStdAttr = (attr: Node): boolean => {
  const nm = attrPathNode(attr);
  return (
    nm?.text === "no_std" &&
    kids(attr).length === 1 &&
    attr.childForFieldName("arguments") === null &&
    attr.childForFieldName("value") === null
  );
};

const isForbidUnsafeCodeAttr = (attr: Node): boolean => {
  const nm = attrPathNode(attr);
  const args = attr.childForFieldName("arguments");
  if (
    nm?.text !== "forbid" ||
    !args ||
    attr.childForFieldName("value") !== null ||
    kids(attr).length !== 2
  )
    return false;
  const nonTrivia = A.filter(args.children, (c) => !isTriv(c));
  return (
    nonTrivia.length === 3 &&
    nonTrivia[0]?.text === "(" &&
    nonTrivia[1]?.type === "identifier" &&
    nonTrivia[1].text === "unsafe_code" &&
    nonTrivia[2]?.text === ")"
  );
};

export const inspectCrateRootAttrsAst = (src: string): RustCrateRootAttrs =>
  withRustTree({
    src,
    fn: (t) => {
      const root = t.rootNode;
      if (root.type !== "source_file" || root.hasError)
        return EMPTY_CRATE_ROOT_ATTRS;
      const headerAttributes: Array<string> = [];
      let hasNoStd = false;
      let hasForbidUnsafeCode = false;
      let sawItem = false;
      for (const node of kids(root)) {
        if (node.type === "inner_attribute_item") {
          if (sawItem) return EMPTY_CRATE_ROOT_ATTRS;
          const attr = O.getOrUndefined(
            A.findFirst(kids(node), (c) => c.type === "attribute")
          );
          if (!attr) return EMPTY_CRATE_ROOT_ATTRS;
          headerAttributes.push(attr.text);
          if (isNoStdAttr(attr)) hasNoStd = true;
          else if (isForbidUnsafeCodeAttr(attr)) hasForbidUnsafeCode = true;
        } else {
          sawItem = true;
        }
      }
      return Object.freeze({
        parseOk: true,
        hasNoStd,
        hasForbidUnsafeCode,
        headerAttributes: Object.freeze(headerAttributes),
      });
    },
  });

export const analyzeRustAst = (i: {
  readonly src: string;
  readonly excludeCfgTest: boolean;
}) =>
  withRustTree({
    src: i.src,
    fn: (t) => {
      if (lexErr(t.rootNode)) return undefined;
      const mSp: Array<Span> = [];
      masked(t.rootNode, mSp);
      const mask = blank(i.src, mSp);
      const modules = moduleDecls(t.rootNode, []);
      const macroModules = macroModuleNames(t.rootNode, new Set());
      const localModules = (tests: ReadonlyArray<Span>) =>
        new Set(
          A.map(
            A.filter(
              modules,
              (m) => !A.some(tests, ([st, en]) => m.start >= st && m.start < en)
            ),
            (m) => m.name
          )
        );
      const base = { mask, modules, macroModules };
      if (!i.excludeCfgTest)
        return {
          ...base,
          strippedSrc: i.src,
          strippedMask: mask,
          localModules: localModules([]),
        };
      const tSp: Array<Span> = [];
      if (t.rootNode.hasError || !cfgSpans(t.rootNode, tSp, true))
        return {
          ...base,
          strippedSrc: undefined,
          strippedMask: undefined,
          localModules: new Set<string>(),
        };
      return {
        ...base,
        strippedSrc: blank(i.src, tSp),
        strippedMask: blank(mask, tSp),
        localModules: localModules(tSp),
      };
    },
  });

export const extractFunctionNamesAst = (i: {
  readonly code: string;
  readonly modulePath?: ReadonlyArray<string>;
}): ReadonlyArray<string> =>
  withRustTree({
    src: i.code,
    fn: (t) => {
      const out: Array<string> = [];
      const walk = (
        n: Node,
        mods: ReadonlyArray<string>,
        ctx: "root" | "mod" | "impl" | "trait" | "nested"
      ) => {
        if (SKIP_FN.has(n.type)) return;
        const body = n.childForFieldName("body");
        if (n.type === "mod_item") {
          const nm = n.childForFieldName("name");
          if (nm && body)
            for (const c of body.namedChildren)
              walk(c, [...mods, unrawIdent(nm.text)], "mod");
          return;
        }
        if (n.type === "impl_item" || n.type === "trait_item") {
          const nc = n.type === "impl_item" ? "impl" : "trait";
          if (body) for (const c of body.namedChildren) walk(c, mods, nc);
          return;
        }
        if (
          n.type === "function_item" ||
          n.type === "function_signature_item"
        ) {
          const nm = n.childForFieldName("name");
          if (nm) {
            const pfx = ctx === "root" || ctx === "mod" ? [] : [ctx];
            out.push(
              A.join(
                [...(i.modulePath ? mods : []), ...pfx, unrawIdent(nm.text)],
                "::"
              )
            );
          }
          if (body) for (const c of body.namedChildren) walk(c, mods, "nested");
          return;
        }
        const nc = n.type === "source_file" ? ctx : "nested";
        for (const c of n.namedChildren) walk(c, mods, nc);
      };
      walk(t.rootNode, i.modulePath ?? [], "root");
      return out;
    },
  });

const rustRows = new Map([
  ["unsafe", "rust.memory"],
  ["pointer_type", "rust.memory"],
  ["async", "rust.execution"],
  ["await", "rust.execution"],
  ["extern_modifier", "rust.abi"],
  ["dyn", "rust.types"],
  ["union", "rust.types"],
]);
const rustLabels = new Map([
  ["pointer_type", "raw pointer"],
  ["extern_modifier", "extern"],
]);
const assembly = new Set(["asm", "global_asm", "naked_asm"]);

export const classifyRustProfile: {
  (
    filePath: string
  ): (source: string) => ReadonlyArray<OutsideProfileDiagnostic>;
  (source: string, filePath: string): ReadonlyArray<OutsideProfileDiagnostic>;
} = dual(
  2,
  (source: string, filePath: string): ReadonlyArray<OutsideProfileDiagnostic> =>
    withRustTree({
      src: source,
      fn: ({ rootNode }) => {
        const diagnostics: Array<OutsideProfileDiagnostic> = [];
        const visit = (node: Node): void => {
          const report = (construct: string, profileRow: string) => {
            const { row, column } = node.startPosition;
            diagnostics.push(
              OutsideProfileDiagnostic.make({
                file: filePath,
                line: row + 1,
                column: column + 1,
                construct,
                profileRow,
              })
            );
          };
          if (node.isError || node.isMissing)
            report("syntax error", "rust.syntax");
          else if (
            node.type === "reference_expression" &&
            A.some(node.children, (c) => c.type === "raw")
          )
            report("raw pointer", "rust.memory");
          else if (node.type === "macro_invocation") {
            const macro = node.childForFieldName("macro");
            const name = unrawIdent(
              (macro?.childForFieldName("name") ?? macro)?.text ?? ""
            );
            if (assembly.has(name)) report(`${name}!`, "rust.abi");
          } else {
            const row = rustRows.get(node.type);
            if (row !== undefined)
              report(rustLabels.get(node.type) ?? node.type, row);
          }
          for (const child of node.children) visit(child);
        };
        visit(rootNode);
        return diagnostics;
      },
    })
);
