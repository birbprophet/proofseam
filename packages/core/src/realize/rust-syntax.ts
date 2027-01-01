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
import {
  isTestAttribute,
  MASK,
  rustSyntaxHelpersOps,
  unrawIdent,
} from "./rust-syntax-helpers.ts";
import type {
  CoreAstScan,
  LoadWasmAsset,
  RustAstBundle,
  RustCrateRootAttrs,
  RustModuleDecl,
  Span,
} from "./rust-syntax-helpers.ts";

export type RustNode = Node;
export { isTestAttribute, unrawIdent };
export type { RustCrateRootAttrs };

const {
  loadWasm,
  isTriv,
  kids,
  blank,
  getMasked,
  isCfgTest,
  hasCfgTest,
  getCfgTest,
  getStrippedSrc,
  lexErr,
  getFnEntries,
  getProfileEntries,
} = rustSyntaxHelpersOps;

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

const requireParser = (): Parser => {
  if (parser === undefined)
    throw unavailable("unprepared", "run prepareRustSyntax first");
  return parser;
};

const parseRust = (src: string): Tree => {
  const tree = requireParser().parse(src);
  if (!tree) throw new Error("Failed to parse Rust source");
  return tree;
};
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
  const activeParser = requireParser();
  const hit = bundleCache.get(src);
  if (hit !== undefined) {
    if (hit.parser === activeParser) {
      bundleCache.delete(src);
      bundleCache.set(src, hit);
      return { bundle: hit, cached: true };
    }
    clearBundleCache();
  }
  const tree = parseRawIdents(src);
  const bundle: RustAstBundle = {
    parser: activeParser,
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

export const maskRustSource = (i: {
  readonly src: string;
  readonly allowErrors?: boolean;
  readonly keepQuotes?: boolean;
}): string | undefined =>
  withBundle(i.src, (bundle) => {
    if (i.allowErrors !== true && bundle.hasError) return undefined;
    return getMasked(bundle, i.keepQuotes === true);
  });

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

export const stripRustCfgTestAst = (src: string): string | undefined =>
  withBundle(src, getStrippedSrc);

const collectMacroMods = (n: Node, out: Set<string>): boolean => {
  if (isItemMacro(n)) {
    const ls = leavesOf(n, []);
    for (let k = 1; k < ls.length; k += 1)
      if (ls[k - 1]?.text === "mod") {
        const leaf = ls[k];
        if (leaf) out.add(unrawIdent(leaf.text));
      }
    return true;
  }
  return false;
};

const getCoreScan = (bundle: RustAstBundle): CoreAstScan => {
  if (bundle.core !== undefined) return bundle.core;
  const root = bundle.tree.rootNode;
  const lexError = bundle.hasError ? lexErr(root) : false;
  const maskSpans: Array<Span> = [];
  const modules: Array<RustModuleDecl> = [];
  const macroModules = new Set<string>();
  const scanState = { sawCfgTest: false };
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
        const needCfg = !inMacro && !scanState.sawCfgTest;
        if (needCfg || checkMacros) {
          const n = cursor.currentNode;
          if (needCfg && isCfgTest(n)) scanState.sawCfgTest = true;
          if (checkMacros && collectMacroMods(n, macroModules))
            nextCheck = false;
        }
      } else if (ty === "inner_attribute_item") {
        if (checkMacros && collectMacroMods(cursor.currentNode, macroModules))
          nextCheck = false;
      } else if (
        checkMacros &&
        (ty === "macro_invocation" ||
          ((parentType === "source_file" ||
            parentType === "declaration_list") &&
            ty === "expression_statement"))
      ) {
        if (collectMacroMods(cursor.currentNode, macroModules))
          nextCheck = false;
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
  if (!bundle.hasError && !scanState.sawCfgTest && bundle.cfgTest === undefined)
    bundle.cfgTest = { ok: true, spans: [] };
  const core: CoreAstScan = { lexError, maskSpans, modules, macroModules };
  bundle.core = core;
  return core;
};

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

const computeRootAttrs = (root: Node): RustCrateRootAttrs => {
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
};

const getRootAttrs = (bundle: RustAstBundle): RustCrateRootAttrs => {
  bundle.rootAttrs ??= computeRootAttrs(bundle.tree.rootNode);
  return bundle.rootAttrs;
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
