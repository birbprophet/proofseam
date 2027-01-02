import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { type Sha256Digest, sha256Digest } from "../text.ts";
import type {
  LocalImportRef,
  ModuleParseError,
  ParsedModuleInfo,
  ReexportRef,
  SymbolDeclInfo,
} from "./graph-ts.ts";
import { sortStrings } from "./schema.ts";

interface Tok {
  readonly kind: "ident" | "punct" | "str" | "num";
  readonly text: string;
  readonly line: number;
}

const isIdentStart = (ch: string): boolean => /[A-Za-z_]/u.test(ch);
const isIdentCont = (ch: string): boolean => /[A-Za-z0-9_']/u.test(ch);

const tokenizeLean = (
  file: string,
  source: string
): Result.Result<ReadonlyArray<Tok>, ModuleParseError> => {
  const toks: Array<Tok> = [];
  let i = 0;
  let line = 1;
  const n = source.length;
  while (i < n) {
    const ch = source[i] ?? "";
    if (ch === "\n") {
      line += 1;
      i += 1;
      continue;
    }
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === "-" && source[i + 1] === "-") {
      while (i < n && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "-") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source[i] === "\n") line += 1;
        if (source[i] === "/" && source[i + 1] === "-") {
          depth += 1;
          i += 2;
        } else if (source[i] === "-" && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth > 0)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}: unterminated Lean block comment`,
        });
      continue;
    }
    if (ch === '"') {
      const start = i;
      i += 1;
      let closed = false;
      while (i < n) {
        const c = source[i] ?? "";
        if (c === "\\") {
          i += 2;
          continue;
        }
        if (c === "\n") line += 1;
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}: unterminated Lean string literal`,
        });
      toks.push({ kind: "str", text: Str.slice(start, i)(source), line });
      continue;
    }
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < n && (isIdentCont(source[i] ?? "") || source[i] === ".")) {
        if (source[i] === "." && !isIdentStart(source[i + 1] ?? "")) break;
        i += 1;
      }
      toks.push({ kind: "ident", text: Str.slice(start, i)(source), line });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      const start = i;
      i += 1;
      while (i < n && /[0-9A-Za-z_]/u.test(source[i] ?? "")) i += 1;
      toks.push({ kind: "num", text: Str.slice(start, i)(source), line });
      continue;
    }
    toks.push({ kind: "punct", text: ch, line });
    i += 1;
  }
  return Result.succeed(toks);
};

const LEAN_DECL_KW = new Set([
  "theorem",
  "lemma",
  "def",
  "abbrev",
  "structure",
  "inductive",
  "class",
  "instance",
  "axiom",
  "opaque",
]);

const LEAN_MODIFIERS = new Set([
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
  "public",
  "meta",
]);

const LEAN_TOP_STOP = new Set([
  ...LEAN_DECL_KW,
  ...LEAN_MODIFIERS,
  "namespace",
  "section",
  "end",
  "open",
  "import",
  "universe",
  "variable",
  "attribute",
  "set_option",
]);

const LEAN_IMPORT_PREFIX_KW = new Set(["public", "meta"]);
const LEAN_IMPORT_MODIFIER_KW = new Set(["all", "runtime"]);
const LEAN_IMPORT_FORBIDDEN_MODULE_KW = new Set([
  ...LEAN_TOP_STOP,
  "all",
  "runtime",
  "hiding",
  "renaming",
  "only",
  "export",
  "where",
  "with",
]);

const findLeanImportStart = (
  file: string,
  toks: ReadonlyArray<Tok>,
  startIdx: number
): Result.Result<number | null, ModuleParseError> => {
  const first = toks[startIdx];
  if (first === undefined || first.kind !== "ident")
    return Result.succeed(null);
  if (first.text === "import") return Result.succeed(startIdx);
  if (!LEAN_MODIFIERS.has(first.text)) return Result.succeed(null);
  const line = first.line;
  let k = startIdx;
  while (
    k < toks.length &&
    toks[k]?.line === line &&
    toks[k]?.kind === "ident" &&
    LEAN_MODIFIERS.has(toks[k]?.text ?? "")
  ) {
    k += 1;
  }
  const maybeImport = toks[k];
  if (
    maybeImport === undefined ||
    maybeImport.line !== line ||
    maybeImport.kind !== "ident" ||
    maybeImport.text !== "import"
  )
    return Result.succeed(null);
  const seenPrefix = new Set<string>();
  for (let p = startIdx; p < k; p += 1) {
    const modText = toks[p]?.text ?? "";
    if (!LEAN_IMPORT_PREFIX_KW.has(modText) || seenPrefix.has(modText))
      return Result.fail({
        code: "unparseable-source",
        message: `${file}:${String(line)}: unsupported Lean import modifier "${modText}"`,
      });
    seenPrefix.add(modText);
  }
  return Result.succeed(k);
};

const digestTokSlice = (toks: ReadonlyArray<Tok>): Sha256Digest =>
  sha256Digest(canonicalJson(Arr.map(toks, (t) => [t.kind, t.text])));

export const parseLeanModule = (input: {
  readonly file: string;
  readonly source: string;
}): Result.Result<ParsedModuleInfo, ModuleParseError> => {
  const { file, source } = input;
  const lexed = tokenizeLean(file, source);
  if (Result.isFailure(lexed)) return Result.fail(lexed.failure);
  const toks = lexed.success;
  const imports = new Set<string>();
  const exports = new Map<string, SymbolDeclInfo>();
  const localDecls = new Map<string, SymbolDeclInfo>();
  const nsStack: Array<string> = [];
  let i = 0;
  while (i < toks.length) {
    const tok = toks[i];
    if (tok === undefined) break;
    const importStart = findLeanImportStart(file, toks, i);
    if (Result.isFailure(importStart)) return Result.fail(importStart.failure);
    if (importStart.success !== null) {
      const importIdx = importStart.success;
      const importLine = toks[importIdx]?.line ?? tok.line;
      let k = importIdx + 1;
      const seenPostMod = new Set<string>();
      while (
        k < toks.length &&
        toks[k]?.line === importLine &&
        toks[k]?.kind === "ident" &&
        LEAN_IMPORT_MODIFIER_KW.has(toks[k]?.text ?? "")
      ) {
        const modText = toks[k]?.text ?? "";
        if (seenPostMod.has(modText))
          return Result.fail({
            code: "unparseable-source",
            message: `${file}:${String(importLine)}: duplicate Lean import modifier "${modText}"`,
          });
        seenPostMod.add(modText);
        k += 1;
      }
      let foundModules = 0;
      while (k < toks.length && toks[k]?.line === importLine) {
        const cur = toks[k];
        if (cur === undefined) break;
        if (foundModules > 0) {
          const nextImport = findLeanImportStart(file, toks, k);
          if (Result.isFailure(nextImport))
            return Result.fail(nextImport.failure);
          if (nextImport.success !== null) break;
        }
        if (cur.kind !== "ident")
          return Result.fail({
            code: "unparseable-source",
            message: `${file}:${String(importLine)}: unsupported Lean import syntax near "${cur.text}"`,
          });
        if (LEAN_IMPORT_FORBIDDEN_MODULE_KW.has(cur.text))
          return Result.fail({
            code: "unparseable-source",
            message: `${file}:${String(importLine)}: unsupported Lean import form near "${cur.text}"`,
          });
        imports.add(cur.text);
        foundModules += 1;
        k += 1;
      }
      if (foundModules === 0)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}:${String(importLine)}: expected module name after import`,
        });
      i = k;
      continue;
    }
    if (tok.kind === "ident" && tok.text === "namespace") {
      const ns = toks[i + 1];
      if (ns === undefined || ns.kind !== "ident")
        return Result.fail({
          code: "unparseable-source",
          message: `${file}:${String(tok.line)}: expected namespace name`,
        });
      nsStack.push(ns.text);
      i += 2;
      continue;
    }
    if (tok.kind === "ident" && tok.text === "end") {
      const target = toks[i + 1];
      if (
        target !== undefined &&
        target.kind === "ident" &&
        nsStack.length > 0
      ) {
        nsStack.pop();
        i += 2;
      } else {
        i += 1;
      }
      continue;
    }
    let j = i;
    let isPrivate = false;
    while (
      j < toks.length &&
      toks[j]?.kind === "ident" &&
      LEAN_MODIFIERS.has(toks[j]?.text ?? "")
    ) {
      if (toks[j]?.text === "private") isPrivate = true;
      j += 1;
    }
    const kw = toks[j];
    if (kw !== undefined && kw.kind === "ident" && LEAN_DECL_KW.has(kw.text)) {
      const nameTok = toks[j + 1];
      if (nameTok === undefined || nameTok.kind !== "ident")
        return Result.fail({
          code: "unparseable-source",
          message: `${file}:${String(kw.line)}: expected identifier after ${kw.text}`,
        });
      let endIdx = j + 2;
      while (endIdx < toks.length) {
        const cur = toks[endIdx];
        const prev = toks[endIdx - 1];
        if (
          cur !== undefined &&
          prev !== undefined &&
          cur.line > prev.line &&
          cur.kind === "ident" &&
          LEAN_TOP_STOP.has(cur.text)
        )
          break;
        endIdx += 1;
      }
      const slice = toks.slice(i, endIdx);
      const qualified =
        nsStack.length === 0
          ? nameTok.text
          : `${Arr.join(nsStack, ".")}.${nameTok.text}`;
      const refs = sortStrings(
        Arr.flatMap(toks.slice(j + 2, endIdx), (t) =>
          t.kind === "ident" && t.text !== nameTok.text && t.text !== qualified
            ? [t.text]
            : []
        )
      );
      const info: SymbolDeclInfo = {
        localName: qualified,
        astDigest: digestTokSlice(slice),
        referencedIdents: refs,
      };
      localDecls.set(qualified, info);
      localDecls.set(nameTok.text, info);
      if (!isPrivate) {
        exports.set(qualified, info);
        exports.set(nameTok.text, info);
      }
      i = endIdx;
      continue;
    }
    i += 1;
  }
  return Result.succeed({
    file,
    language: "lean",
    imports: sortStrings(imports),
    symbolImports: new Map<string, LocalImportRef>(),
    sideEffectImports: [],
    exports,
    localDecls,
    reexports: new Map<string, ReexportRef>(),
    starReexports: sortStrings(imports),
    moduleInitDigest: null,
  });
};

const LEAN_BUILTIN_ROOTS = new Set(["Init", "Std", "Lean", "Lake"]);

export const resolveLeanImport = (input: {
  readonly fromFile: string;
  readonly moduleName: string;
  readonly knownFiles: ReadonlySet<string>;
  readonly externalRoots: ReadonlySet<string>;
}): Result.Result<string | null, string> => {
  const { externalRoots, fromFile, knownFiles, moduleName } = input;
  const root = Str.split(".")(moduleName)[0];
  if (LEAN_BUILTIN_ROOTS.has(root) || externalRoots.has(root))
    return Result.succeed(null);
  const rel = `${Str.replaceAll(".", "/")(moduleName)}.lean`;
  const parts = Str.split("/")(fromFile);
  for (let prefixLen = parts.length - 1; prefixLen >= 0; prefixLen -= 1) {
    const prefix = Arr.join(parts.slice(0, prefixLen), "/");
    const cand = prefix === "" ? rel : `${prefix}/${rel}`;
    if (knownFiles.has(cand)) return Result.succeed(cand);
  }
  return Result.fail(
    `unresolved Lean import "${moduleName}" in ${fromFile} (expected ${rel})`
  );
};

const tokenizeRust = (
  file: string,
  source: string
): Result.Result<ReadonlyArray<Tok>, ModuleParseError> => {
  const toks: Array<Tok> = [];
  let i = 0;
  let line = 1;
  let braceDepth = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i] ?? "";
    if (ch === "\n") {
      line += 1;
      i += 1;
      continue;
    }
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "/") {
      while (i < n && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source[i] === "\n") line += 1;
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          i += 2;
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth > 0)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}: unterminated Rust block comment`,
        });
      continue;
    }
    if (ch === '"') {
      const start = i;
      i += 1;
      let closed = false;
      while (i < n) {
        const c = source[i] ?? "";
        if (c === "\\") {
          i += 2;
          continue;
        }
        if (c === "\n") line += 1;
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}: unterminated Rust string literal`,
        });
      toks.push({ kind: "str", text: Str.slice(start, i)(source), line });
      continue;
    }
    if (ch === ":" && source[i + 1] === ":") {
      toks.push({ kind: "punct", text: "::", line });
      i += 2;
      continue;
    }
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < n && /[A-Za-z0-9_]/u.test(source[i] ?? "")) i += 1;
      toks.push({ kind: "ident", text: Str.slice(start, i)(source), line });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      const start = i;
      i += 1;
      while (i < n && /[0-9A-Za-z_]/u.test(source[i] ?? "")) i += 1;
      toks.push({ kind: "num", text: Str.slice(start, i)(source), line });
      continue;
    }
    if (ch === "{") braceDepth += 1;
    if (ch === "}") {
      braceDepth -= 1;
      if (braceDepth < 0)
        return Result.fail({
          code: "unparseable-source",
          message: `${file}:${String(line)}: unmatched closing brace`,
        });
    }
    toks.push({ kind: "punct", text: ch, line });
    i += 1;
  }
  if (braceDepth !== 0)
    return Result.fail({
      code: "unparseable-source",
      message: `${file}: unbalanced Rust braces`,
    });
  return Result.succeed(toks);
};

const RUST_ITEM_KW = new Set([
  "fn",
  "struct",
  "enum",
  "const",
  "static",
  "type",
  "trait",
]);

const scanRustItemEnd = (toks: ReadonlyArray<Tok>, start: number): number => {
  let depth = 0;
  let sawBrace = false;
  for (let i = start; i < toks.length; i += 1) {
    const t = toks[i]?.text;
    if (t === "{") {
      depth += 1;
      sawBrace = true;
    } else if (t === "}") {
      depth -= 1;
      if (sawBrace && depth === 0) return i + 1;
    } else if (t === ";" && depth === 0) {
      return i + 1;
    }
  }
  return toks.length;
};

const parseRustUseTarget = (
  toks: ReadonlyArray<Tok>,
  start: number,
  isPub: boolean,
  imports: Set<string>,
  symbolImports: Map<string, LocalImportRef>,
  reexports: Map<string, ReexportRef>,
  starReexports: Set<string>
): number => {
  const segs: Array<string> = [];
  let i = start;
  while (i < toks.length && toks[i]?.text !== ";") {
    const t = toks[i];
    if (t === undefined) break;
    if (t.text === "{") {
      const modPrefix = Arr.join(segs, "::");
      const items: Array<string> = [];
      i += 1;
      while (i < toks.length && toks[i]?.text !== "}") {
        const cur = toks[i];
        if (cur?.kind === "ident") items.push(cur.text);
        i += 1;
      }
      if (modPrefix !== "") {
        imports.add(modPrefix);
        for (const item of items) {
          symbolImports.set(item, {
            specifier: modPrefix,
            importedName: item,
            localName: item,
          });
          if (isPub)
            reexports.set(item, {
              specifier: modPrefix,
              importedName: item,
              exportedName: item,
            });
        }
      }
      while (i < toks.length && toks[i]?.text !== ";") i += 1;
      return i + 1;
    }
    if (t.text === "*") {
      const modPrefix = Arr.join(segs, "::");
      if (modPrefix !== "") {
        imports.add(modPrefix);
        if (isPub) starReexports.add(modPrefix);
      }
      while (i < toks.length && toks[i]?.text !== ";") i += 1;
      return i + 1;
    }
    if (t.kind === "ident") segs.push(t.text);
    i += 1;
  }
  if (segs.length >= 2) {
    const sym = segs[segs.length - 1] ?? "";
    const modPrefix = Arr.join(segs.slice(0, -1), "::");
    imports.add(modPrefix);
    symbolImports.set(sym, {
      specifier: modPrefix,
      importedName: sym,
      localName: sym,
    });
    if (isPub)
      reexports.set(sym, {
        specifier: modPrefix,
        importedName: sym,
        exportedName: sym,
      });
  }
  return i + 1;
};

export const parseRustModule = (input: {
  readonly file: string;
  readonly source: string;
}): Result.Result<ParsedModuleInfo, ModuleParseError> => {
  const { file, source } = input;
  const lexed = tokenizeRust(file, source);
  if (Result.isFailure(lexed)) return Result.fail(lexed.failure);
  const toks = lexed.success;
  const imports = new Set<string>();
  const symbolImports = new Map<string, LocalImportRef>();
  const exports = new Map<string, SymbolDeclInfo>();
  const localDecls = new Map<string, SymbolDeclInfo>();
  const reexports = new Map<string, ReexportRef>();
  const starReexports = new Set<string>();
  let i = 0;
  while (i < toks.length) {
    let j = i;
    let isPub = false;
    if (toks[j]?.kind === "ident" && toks[j]?.text === "pub") {
      isPub = true;
      j += 1;
      if (toks[j]?.text === "(") {
        while (j < toks.length && toks[j]?.text !== ")") j += 1;
        j += 1;
      }
    }
    while (
      j < toks.length &&
      toks[j]?.kind === "ident" &&
      (toks[j]?.text === "async" ||
        toks[j]?.text === "unsafe" ||
        toks[j]?.text === "extern")
    ) {
      j += 1;
      if (toks[j]?.kind === "str") j += 1;
    }
    const kw = toks[j];
    if (kw === undefined) break;
    if (kw.kind === "ident" && kw.text === "mod") {
      const modName = toks[j + 1];
      if (
        modName !== undefined &&
        modName.kind === "ident" &&
        toks[j + 2]?.text === ";"
      ) {
        imports.add(`mod:${modName.text}`);
        i = j + 3;
        continue;
      }
    }
    if (kw.kind === "ident" && kw.text === "use") {
      i = parseRustUseTarget(
        toks,
        j + 1,
        isPub,
        imports,
        symbolImports,
        reexports,
        starReexports
      );
      continue;
    }
    if (kw.kind === "ident" && RUST_ITEM_KW.has(kw.text)) {
      const nameTok = toks[j + 1];
      if (nameTok !== undefined && nameTok.kind === "ident") {
        const endIdx = scanRustItemEnd(toks, j + 2);
        const slice = toks.slice(i, endIdx);
        const refs = sortStrings(
          Arr.flatMap(toks.slice(j + 2, endIdx), (t) =>
            t.kind === "ident" && t.text !== nameTok.text ? [t.text] : []
          )
        );
        const info: SymbolDeclInfo = {
          localName: nameTok.text,
          astDigest: digestTokSlice(slice),
          referencedIdents: refs,
        };
        localDecls.set(nameTok.text, info);
        if (isPub) exports.set(nameTok.text, info);
        i = endIdx;
        continue;
      }
    }
    i += 1;
  }
  return Result.succeed({
    file,
    language: "rust",
    imports: sortStrings(imports),
    symbolImports,
    sideEffectImports: [],
    exports,
    localDecls,
    reexports,
    starReexports: sortStrings(starReexports),
    moduleInitDigest: null,
  });
};

const RUST_EXTERNAL_ROOTS = new Set(["std", "core", "alloc"]);

export const resolveRustImport = (input: {
  readonly fromFile: string;
  readonly specifier: string;
  readonly knownFiles: ReadonlySet<string>;
  readonly externalRoots: ReadonlySet<string>;
}): Result.Result<string | null, string> => {
  const { externalRoots, fromFile, knownFiles, specifier } = input;
  const slashIdx = fromFile.lastIndexOf("/");
  const baseDir = slashIdx < 0 ? "" : Str.slice(0, slashIdx)(fromFile);
  if (Str.startsWith("mod:")(specifier)) {
    const name = Str.slice(4)(specifier);
    const cands =
      baseDir === ""
        ? [`${name}.rs`, `${name}/mod.rs`]
        : [`${baseDir}/${name}.rs`, `${baseDir}/${name}/mod.rs`];
    for (const cand of cands)
      if (knownFiles.has(cand)) return Result.succeed(cand);
    return Result.fail(`unresolved Rust module "mod ${name};" in ${fromFile}`);
  }
  const segs = Str.split("::")(specifier);
  const head = segs[0];
  if (RUST_EXTERNAL_ROOTS.has(head) || externalRoots.has(head))
    return Result.succeed(null);
  let targetDir = baseDir;
  let rest: ReadonlyArray<string> = segs;
  if (head === "crate") {
    const srcIdx = fromFile.indexOf("/src/");
    targetDir = srcIdx >= 0 ? Str.slice(0, srcIdx + 4)(fromFile) : "src";
    rest = segs.slice(1);
  } else if (head === "self") {
    rest = segs.slice(1);
  } else if (head === "super") {
    const pIdx = baseDir.lastIndexOf("/");
    targetDir = pIdx < 0 ? "" : Str.slice(0, pIdx)(baseDir);
    rest = segs.slice(1);
  } else {
    const relMod = Arr.join(segs, "/");
    const cands =
      baseDir === ""
        ? [`${relMod}.rs`, `${relMod}/mod.rs`]
        : [`${baseDir}/${relMod}.rs`, `${baseDir}/${relMod}/mod.rs`];
    for (const cand of cands)
      if (knownFiles.has(cand)) return Result.succeed(cand);
    return Result.succeed(null);
  }
  if (rest.length === 0) return Result.succeed(fromFile);
  const relMod = Arr.join(rest, "/");
  const cands =
    targetDir === ""
      ? [`${relMod}.rs`, `${relMod}/mod.rs`]
      : [`${targetDir}/${relMod}.rs`, `${targetDir}/${relMod}/mod.rs`];
  for (const cand of cands)
    if (knownFiles.has(cand)) return Result.succeed(cand);
  return Result.fail(`unresolved Rust import "${specifier}" in ${fromFile}`);
};
