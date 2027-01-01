import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as O from "effect/Option";
import * as S from "effect/String";
import type { Node, Parser, Tree } from "web-tree-sitter";

export type Span = readonly [number, number];

export interface RustCrateRootAttrs {
  readonly parseOk: boolean;
  readonly hasNoStd: boolean;
  readonly hasForbidUnsafeCode: boolean;
  readonly headerAttributes: ReadonlyArray<string>;
}

export interface RustModuleDecl {
  readonly name: string;
  readonly start: number;
  readonly inline: boolean;
  readonly topLevel: boolean;
  readonly cfgTest: boolean;
}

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

export interface CoreAstScan {
  readonly lexError: boolean;
  readonly maskSpans: ReadonlyArray<Span>;
  readonly modules: ReadonlyArray<RustModuleDecl>;
  readonly macroModules: ReadonlySet<string>;
}

interface CfgTestScan {
  readonly ok: boolean;
  readonly spans: ReadonlyArray<Span>;
}

export interface RustAstBundle {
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

export type LoadWasmAsset = (pkg: string, file: string) => Promise<Uint8Array>;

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

export const MASK = new Set([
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

const isTriv = (n: Node) =>
  n.type === "line_comment" || n.type === "block_comment";
const kids = (n: Node) => A.filter(n.namedChildren, (c) => !isTriv(c));

export const unrawIdent = (raw: string): string => S.replace(/^r#/u, "")(raw);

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
    bundle.maskedKeepQuotes ??= blank(bundle.src, getMaskSpans(bundle), true);
    return bundle.maskedKeepQuotes;
  }
  bundle.maskedPlain ??= blank(bundle.src, getMaskSpans(bundle), false);
  return bundle.maskedPlain;
};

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

const hasCfgTest = (n: Node): boolean => {
  for (let p = n.previousNamedSibling; p; p = p.previousNamedSibling) {
    if (isCfgTest(p)) return true;
    if (p.type !== "attribute_item" && !isTriv(p)) return false;
  }
  return false;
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

const lexErr = (n: Node): boolean => {
  if (!n.hasError && !n.isError) return false;
  if (n.isError || LEX.has(n.type)) return true;
  for (const c of n.children) if (lexErr(c)) return true;
  return false;
};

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

export const rustSyntaxHelpersOps = {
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
};
