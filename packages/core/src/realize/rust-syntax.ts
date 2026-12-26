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
const replaceAt = (src: string, indices: ReadonlyArray<number>): string => {
  if (indices.length === 0) return src;
  const parts: Array<string> = [];
  let cursor = 0;
  for (const idx of indices) {
    if (idx < cursor || idx >= src.length) continue;
    if (idx > cursor) parts.push(S.slice(src, cursor, idx));
    parts.push("*");
    cursor = idx + 1;
  }
  if (cursor < src.length) parts.push(S.slice(src, cursor));
  return A.join(parts, "");
};
const parseRawIdents = (src: string): Tree => {
  const tree = parseRust(src);
  if (!tree.rootNode.hasError) return tree;
  let cur = src;
  let at = rawIdentBorrows(tree.rootNode);
  while (at.length > 0) {
    cur = replaceAt(cur, at);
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

interface FnEntry {
  readonly mods: ReadonlyArray<string>;
  readonly pfx: ReadonlyArray<string>;
  readonly name: string;
}

interface ProfileEntry {
  readonly line: number;
  readonly column: number;
  readonly construct: string;
  readonly profileRow: string;
}

interface CoreAstScan {
  readonly lexError: boolean;
  readonly maskSpans: ReadonlyArray<Span>;
  readonly modules: ReadonlyArray<RustModuleDecl>;
  readonly macroModules: ReadonlySet<string>;
}

interface CfgTestScan {
  readonly ok: boolean;
  readonly spans: ReadonlyArray<Span>;
}

interface RustAstBundle {
  readonly parser: Parser;
  readonly src: string;
  readonly tree: Tree;
  readonly size: number;
  readonly hasError: boolean;
  pinCount: number;
  core: CoreAstScan | undefined;
  maskSpans: ReadonlyArray<Span> | undefined;
  maskedPlain: string | undefined;
  maskedKeepQuotes: string | undefined;
  cfgTest: CfgTestScan | undefined;
  strippedSrc: string | undefined;
  hasStrippedSrc: boolean;
  rootAttrs: RustCrateRootAttrs | undefined;
  fnEntries: ReadonlyArray<FnEntry> | undefined;
  profileEntries: ReadonlyArray<ProfileEntry> | undefined;
}

const MAX_CACHE_ENTRIES = 64;
const MAX_CACHE_BYTES = 4 * 1024 * 1024;
const MAX_CACHEABLE_BYTES = 2 * 1024 * 1024;
const bundleCache = new Map<string, RustAstBundle>();
let cacheBytes = 0;

const clearBundleCache = (): void => {
  for (const entry of bundleCache.values()) {
    if (entry.pinCount === 0) entry.tree.delete();
  }
  bundleCache.clear();
  cacheBytes = 0;
};

const evictBundleCache = (): void => {
  if (bundleCache.size <= MAX_CACHE_ENTRIES && cacheBytes <= MAX_CACHE_BYTES)
    return;
  for (const [key, entry] of bundleCache) {
    if (bundleCache.size <= MAX_CACHE_ENTRIES && cacheBytes <= MAX_CACHE_BYTES)
      break;
    if (entry.pinCount > 0) continue;
    bundleCache.delete(key);
    cacheBytes -= entry.size;
    entry.tree.delete();
  }
};

const getBundle = (
  src: string
): { readonly bundle: RustAstBundle; readonly cached: boolean } => {
  if (parser === undefined)
    throw unavailable("unprepared", "run prepareRustSyntax first");
  const hit = bundleCache.get(src);
  if (hit !== undefined) {
    if (hit.parser === parser) {
      bundleCache.delete(src);
      bundleCache.set(src, hit);
      return { bundle: hit, cached: true };
    }
    clearBundleCache();
  }
  const tree = parseRawIdents(src);
  const bundle: RustAstBundle = {
    parser,
    src,
    tree,
    size: src.length,
    hasError: tree.rootNode.hasError,
    pinCount: 0,
    core: undefined,
    maskSpans: undefined,
    maskedPlain: undefined,
    maskedKeepQuotes: undefined,
    cfgTest: undefined,
    strippedSrc: undefined,
    hasStrippedSrc: false,
    rootAttrs: undefined,
    fnEntries: undefined,
    profileEntries: undefined,
  };
  if (src.length <= MAX_CACHEABLE_BYTES) {
    bundleCache.set(src, bundle);
    cacheBytes += bundle.size;
    evictBundleCache();
    return { bundle, cached: true };
  }
  return { bundle, cached: false };
};

const withBundle = <T>(src: string, fn: (bundle: RustAstBundle) => T): T => {
  const { bundle, cached } = getBundle(src);
  bundle.pinCount += 1;
  const outcome = Result.try(() => fn(bundle));
  bundle.pinCount -= 1;
  if (!cached) bundle.tree.delete();
  return Result.match(outcome, {
    onFailure: (error) => {
      throw error;
    },
    onSuccess: (value) => value,
  });
};

export const withRustTree = <T>(i: {
  readonly src: string;
  readonly fn: (tree: Tree) => T;
}): T => withBundle(i.src, (bundle) => i.fn(bundle.tree));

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

const appendBlanked = (
  out: Array<string>,
  src: string,
  from: number,
  to: number
): void => {
  let pos = from;
  while (pos < to) {
    let nl = pos;
    while (nl < to && src[nl] !== "\n") nl += 1;
    if (nl > pos) out.push(S.repeat(" ", nl - pos));
    if (nl < to) out.push("\n");
    pos = nl + 1;
  }
};

const quoteForSpan = (src: string, st: number): string => {
  const ch = src[st] ?? "";
  if (ch === "'" || src[st + 1] === "'") return "'";
  if (ch === '"' || ch === "r" || ch === "b" || ch === "c") return '"';
  return "";
};

const blankFallback = (
  src: string,
  spans: ReadonlyArray<Span>,
  keep: boolean
): string => {
  const out = S.split("")(src);
  for (const [st, en] of spans) {
    const hi = Math.min(en, out.length);
    for (let k = Math.max(0, st); k < hi; k += 1)
      if (out[k] !== "\n") out[k] = " ";
    if (!keep || hi - st < 2) continue;
    const quote = quoteForSpan(src, st);
    if (quote !== "") [out[st], out[hi - 1]] = [quote, quote];
  }
  return A.join(out, "");
};

const blank = (
  src: string,
  spans: ReadonlyArray<Span>,
  keep = false
): string => {
  if (spans.length === 0) return src;
  const len = src.length;
  const parts: Array<string> = [];
  let cursor = 0;
  for (const [st, en] of spans) {
    const lo = st < 0 ? 0 : st;
    const hi = en > len ? len : en;
    if (lo < cursor || lo !== st) return blankFallback(src, spans, keep);
    if (hi <= lo) continue;
    if (lo > cursor) parts.push(S.slice(src, cursor, lo));
    const quote = keep && hi - st >= 2 ? quoteForSpan(src, st) : "";
    if (quote !== "") {
      parts.push(quote);
      if (hi - 1 > lo + 1) appendBlanked(parts, src, lo + 1, hi - 1);
      parts.push(quote);
    } else {
      appendBlanked(parts, src, lo, hi);
    }
    cursor = hi;
  }
  if (cursor < len) parts.push(S.slice(src, cursor));
  return A.join(parts, "");
};

const masked = (n: Node, out: Array<Span>): void => {
  if (MASK.has(n.type)) return void out.push([n.startIndex, n.endIndex]);
  if (n.childCount === 0) return;
  for (const c of n.children) masked(c, out);
};

const getMaskSpans = (bundle: RustAstBundle): ReadonlyArray<Span> => {
  if (bundle.maskSpans !== undefined) return bundle.maskSpans;
  const sp: Array<Span> = [];
  masked(bundle.tree.rootNode, sp);
  bundle.maskSpans = sp;
  return sp;
};

const getMasked = (bundle: RustAstBundle, keep: boolean): string => {
  if (keep) {
    if (bundle.maskedKeepQuotes === undefined)
      bundle.maskedKeepQuotes = blank(bundle.src, getMaskSpans(bundle), true);
    return bundle.maskedKeepQuotes;
  }
  if (bundle.maskedPlain === undefined)
    bundle.maskedPlain = blank(bundle.src, getMaskSpans(bundle), false);
  return bundle.maskedPlain;
};

export const maskRustSource = (i: {
  readonly src: string;
  readonly allowErrors?: boolean;
  readonly keepQuotes?: boolean;
}): string | undefined =>
  withBundle(i.src, (bundle) => {
    if (i.allowErrors !== true && bundle.hasError) return undefined;
    return getMasked(bundle, i.keepQuotes === true);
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
const isNameValue = (n: Node): boolean =>
  A.some(
    n.namedChildren,
    (c) => c.type === "attribute" && c.childForFieldName("value") !== null
  );
const isItemMacroFast = (n: Node, parentType: string): boolean => {
  const ty = n.type;
  if (ty === "attribute_item" || ty === "inner_attribute_item")
    return !isNameValue(n);
  if (parentType !== "source_file" && parentType !== "declaration_list")
    return false;
  return (
    ty === "macro_invocation" ||
    (ty === "expression_statement" &&
      n.namedChildren[0]?.type === "macro_invocation")
  );
};

const cfgSpans = (n: Node, sp: Array<Span>, cont: boolean): boolean => {
  const ty = n.type;
  if (ty === "macro_invocation" || ty === "macro_definition") return true;
  if (!cont) {
    if (isCfgTest(n)) return false;
    if (n.namedChildCount === 0) return true;
    for (const c of n.namedChildren) {
      if (isTriv(c)) continue;
      if (!cfgSpans(c, sp, c.type === "declaration_list")) return false;
    }
    return true;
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

const getCfgTest = (bundle: RustAstBundle): CfgTestScan => {
  if (bundle.cfgTest !== undefined) return bundle.cfgTest;
  const sp: Array<Span> = [];
  const ok = !bundle.hasError && cfgSpans(bundle.tree.rootNode, sp, true);
  const scan: CfgTestScan = { ok, spans: sp };
  bundle.cfgTest = scan;
  return scan;
};

const getStrippedSrc = (bundle: RustAstBundle): string | undefined => {
  if (bundle.hasStrippedSrc) return bundle.strippedSrc;
  const cfg = getCfgTest(bundle);
  bundle.strippedSrc = cfg.ok ? blank(bundle.src, cfg.spans) : undefined;
  bundle.hasStrippedSrc = true;
  return bundle.strippedSrc;
};

export const stripRustCfgTestAst = (src: string): string | undefined =>
  withBundle(src, getStrippedSrc);

const lexErr = (n: Node): boolean => {
  if (!n.hasError && !n.isError) return false;
  if (n.isError || LEX.has(n.type)) return true;
  for (const c of n.children) if (lexErr(c)) return true;
  return false;
};

const collectMacroMods = (n: Node, out: Set<string>): void => {
  const ls = leavesOf(n, []);
  for (let k = 1; k < ls.length; k += 1)
    if (ls[k - 1]?.text === "mod") {
      const leaf = ls[k];
      if (leaf) out.add(unrawIdent(leaf.text));
    }
};

const getCoreScan = (bundle: RustAstBundle): CoreAstScan => {
  if (bundle.core !== undefined) return bundle.core;
  const root = bundle.tree.rootNode;
  const lexError = bundle.hasError ? lexErr(root) : false;
  const maskSpans: Array<Span> = [];
  const modules: Array<RustModuleDecl> = [];
  const macroModules = new Set<string>();
  let sawCfgTest = false;
  const cursor = bundle.tree.walk();
  const walk = (
    parentType: string,
    checkMacros: boolean,
    inMacro: boolean
  ): void => {
    const ty = cursor.nodeType;
    if (MASK.has(ty)) {
      maskSpans.push([cursor.startIndex, cursor.endIndex]);
      return;
    }
    let nextCheck = checkMacros;
    const nextInMacro =
      inMacro || ty === "macro_invocation" || ty === "macro_definition";
    if (cursor.nodeIsNamed) {
      if (ty === "mod_item") {
        const n = cursor.currentNode;
        const name = n.childForFieldName("name");
        if (name)
          modules.push({
            name: unrawIdent(name.text),
            start: cursor.startIndex,
            inline: n.childForFieldName("body") !== null,
            topLevel: parentType === "source_file",
            cfgTest: hasCfgTest(n),
          });
      } else if (ty === "attribute_item") {
        const needCfg = !inMacro && !sawCfgTest;
        if (needCfg || checkMacros) {
          const n = cursor.currentNode;
          if (needCfg && isCfgTest(n)) sawCfgTest = true;
          if (checkMacros && !isNameValue(n)) {
            collectMacroMods(n, macroModules);
            nextCheck = false;
          }
        }
      } else if (ty === "inner_attribute_item") {
        if (checkMacros) {
          const n = cursor.currentNode;
          if (!isNameValue(n)) {
            collectMacroMods(n, macroModules);
            nextCheck = false;
          }
        }
      } else if (
        checkMacros &&
        (parentType === "source_file" || parentType === "declaration_list") &&
        (ty === "macro_invocation" || ty === "expression_statement")
      ) {
        const n = cursor.currentNode;
        if (isItemMacroFast(n, parentType)) {
          collectMacroMods(n, macroModules);
          nextCheck = false;
        }
      }
    }
    if (!cursor.gotoFirstChild()) return;
    do {
      walk(ty, nextCheck, nextInMacro);
    } while (cursor.gotoNextSibling());
    cursor.gotoParent();
  };
  const outcome = Result.try(() => walk("", true, false));
  cursor.delete();
  if (Result.isFailure(outcome)) throw outcome.failure;
  bundle.maskSpans = maskSpans;
  if (!bundle.hasError && !sawCfgTest && bundle.cfgTest === undefined)
    bundle.cfgTest = { ok: true, spans: [] };
  const core: CoreAstScan = { lexError, maskSpans, modules, macroModules };
  bundle.core = core;
  return core;
};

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

const getRootAttrs = (bundle: RustAstBundle): RustCrateRootAttrs => {
  if (bundle.rootAttrs !== undefined) return bundle.rootAttrs;
  const root = bundle.tree.rootNode;
  if (root.type !== "source_file" || bundle.hasError) {
    bundle.rootAttrs = EMPTY_CRATE_ROOT_ATTRS;
    return EMPTY_CRATE_ROOT_ATTRS;
  }
  const headerAttributes: Array<string> = [];
  let hasNoStd = false;
  let hasForbidUnsafeCode = false;
  let sawItem = false;
  for (const node of kids(root)) {
    if (node.type === "inner_attribute_item") {
      if (sawItem) {
        bundle.rootAttrs = EMPTY_CRATE_ROOT_ATTRS;
        return EMPTY_CRATE_ROOT_ATTRS;
      }
      const attr = O.getOrUndefined(
        A.findFirst(kids(node), (c) => c.type === "attribute")
      );
      if (!attr) {
        bundle.rootAttrs = EMPTY_CRATE_ROOT_ATTRS;
        return EMPTY_CRATE_ROOT_ATTRS;
      }
      headerAttributes.push(attr.text);
      if (isNoStdAttr(attr)) hasNoStd = true;
      else if (isForbidUnsafeCodeAttr(attr)) hasForbidUnsafeCode = true;
    } else {
      sawItem = true;
    }
  }
  const attrs: RustCrateRootAttrs = Object.freeze({
    parseOk: true,
    hasNoStd,
    hasForbidUnsafeCode,
    headerAttributes: Object.freeze(headerAttributes),
  });
  bundle.rootAttrs = attrs;
  return attrs;
};

export const inspectCrateRootAttrsAst = (src: string): RustCrateRootAttrs =>
  withBundle(src, getRootAttrs);

export const analyzeRustAst = (i: {
  readonly src: string;
  readonly excludeCfgTest: boolean;
}) =>
  withBundle(i.src, (bundle) => {
    const core = getCoreScan(bundle);
    if (core.lexError) return undefined;
    const mask = getMasked(bundle, false);
    const modules = [...core.modules];
    const macroModules = new Set(core.macroModules);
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
    const cfg = getCfgTest(bundle);
    if (!cfg.ok)
      return {
        ...base,
        strippedSrc: undefined,
        strippedMask: undefined,
        localModules: new Set<string>(),
      };
    return {
      ...base,
      strippedSrc: getStrippedSrc(bundle),
      strippedMask: blank(mask, cfg.spans),
      localModules: localModules(cfg.spans),
    };
  });

const getFnEntries = (bundle: RustAstBundle): ReadonlyArray<FnEntry> => {
  if (bundle.fnEntries !== undefined) return bundle.fnEntries;
  const out: Array<FnEntry> = [];
  const walk = (
    n: Node,
    mods: ReadonlyArray<string>,
    ctx: "root" | "mod" | "impl" | "trait" | "nested"
  ) => {
    if (SKIP_FN.has(n.type)) return;
    const body = n.childForFieldName("body");
    if (n.type === "mod_item") {
      const nm = n.childForFieldName("name");
      if (nm && body) {
        const nextMods = [...mods, unrawIdent(nm.text)];
        for (const c of body.namedChildren) walk(c, nextMods, "mod");
      }
      return;
    }
    if (n.type === "impl_item" || n.type === "trait_item") {
      const nc = n.type === "impl_item" ? "impl" : "trait";
      if (body) for (const c of body.namedChildren) walk(c, mods, nc);
      return;
    }
    if (n.type === "function_item" || n.type === "function_signature_item") {
      const nm = n.childForFieldName("name");
      if (nm) {
        const pfx = ctx === "root" || ctx === "mod" ? [] : [ctx];
        out.push({ mods, pfx, name: unrawIdent(nm.text) });
      }
      if (body) for (const c of body.namedChildren) walk(c, mods, "nested");
      return;
    }
    const nc = n.type === "source_file" ? ctx : "nested";
    for (const c of n.namedChildren) walk(c, mods, nc);
  };
  walk(bundle.tree.rootNode, [], "root");
  bundle.fnEntries = out;
  return out;
};

export const extractFunctionNamesAst = (i: {
  readonly code: string;
  readonly modulePath?: ReadonlyArray<string>;
}): ReadonlyArray<string> =>
  withBundle(i.code, (bundle) => {
    const entries = getFnEntries(bundle);
    const mp = i.modulePath;
    if (mp === undefined)
      return A.map(entries, (e) => A.join([...e.pfx, e.name], "::"));
    return A.map(entries, (e) =>
      A.join([...mp, ...e.mods, ...e.pfx, e.name], "::")
    );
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

const getProfileEntries = (
  bundle: RustAstBundle
): ReadonlyArray<ProfileEntry> => {
  if (bundle.profileEntries !== undefined) return bundle.profileEntries;
  const entries: Array<ProfileEntry> = [];
  const visit = (node: Node): void => {
    const report = (construct: string, profileRow: string) => {
      const { row, column } = node.startPosition;
      entries.push({
        line: row + 1,
        column: column + 1,
        construct,
        profileRow,
      });
    };
    if (node.isError || node.isMissing) report("syntax error", "rust.syntax");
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
    if (node.childCount === 0) return;
    for (const child of node.children) visit(child);
  };
  visit(bundle.tree.rootNode);
  bundle.profileEntries = entries;
  return entries;
};

export const classifyRustProfile: {
  (
    filePath: string
  ): (source: string) => ReadonlyArray<OutsideProfileDiagnostic>;
  (source: string, filePath: string): ReadonlyArray<OutsideProfileDiagnostic>;
} = dual(
  2,
  (source: string, filePath: string): ReadonlyArray<OutsideProfileDiagnostic> =>
    withBundle(source, (bundle) =>
      A.map(getProfileEntries(bundle), (entry) =>
        OutsideProfileDiagnostic.make({
          file: filePath,
          line: entry.line,
          column: entry.column,
          construct: entry.construct,
          profileRow: entry.profileRow,
        })
      )
    )
);
