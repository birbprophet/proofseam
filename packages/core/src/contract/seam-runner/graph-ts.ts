import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { type Sha256Digest, sha256Digest } from "../text.ts";
import { type SeamAnchorLanguage, sortStrings } from "./schema.ts";

export interface LocalImportRef {
  readonly specifier: string;
  readonly importedName: string;
  readonly localName: string;
}

export interface ReexportRef {
  readonly specifier: string;
  readonly importedName: string;
  readonly exportedName: string;
}

export interface SymbolDeclInfo {
  readonly localName: string;
  readonly astDigest: Sha256Digest;
  readonly referencedIdents: ReadonlyArray<string>;
}

export interface ParsedModuleInfo {
  readonly file: string;
  readonly language: SeamAnchorLanguage;
  readonly imports: ReadonlyArray<string>;
  readonly symbolImports: ReadonlyMap<string, LocalImportRef>;
  readonly sideEffectImports: ReadonlyArray<string>;
  readonly exports: ReadonlyMap<string, SymbolDeclInfo>;
  readonly localDecls: ReadonlyMap<string, SymbolDeclInfo>;
  readonly reexports: ReadonlyMap<string, ReexportRef>;
  readonly starReexports: ReadonlyArray<string>;
  readonly moduleInitDigest: Sha256Digest | null;
}

export interface ModuleParseError {
  readonly code: "unparseable-source" | "dynamic-import";
  readonly message: string;
}

type TsAstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<TsAstVal>
  | { readonly [key: string]: TsAstVal };

interface TsAstNode {
  readonly type: string;
  readonly [key: string]: TsAstVal;
}

const isAstNode = (value: unknown): value is TsAstNode =>
  typeof value === "object" &&
  value !== null &&
  !Arr.isArray(value) &&
  "type" in value &&
  typeof value.type === "string";

const IGNORED_AST_KEYS = new Set([
  "loc",
  "start",
  "end",
  "extra",
  "leadingComments",
  "trailingComments",
  "innerComments",
  "range",
  "tokens",
  "comments",
]);

const stripAstPositions = (value: unknown, depth = 0): S.Json => {
  if (depth > 256 || value === null || value === undefined) return null;
  if (
    typeof value === "string" ||
    typeof value === "number" ||
    typeof value === "boolean"
  )
    return value;
  if (typeof value === "bigint") return `bigint:${String(value)}`;
  if (Arr.isArray(value))
    return Arr.map(value, (item) => stripAstPositions(item, depth + 1));
  if (!isAstNode(value)) return null;
  const out: { [key: string]: S.Json } = {};
  for (const key of sortStrings(Object.keys(value))) {
    if (IGNORED_AST_KEYS.has(key)) continue;
    const child = value[key];
    if (child === undefined) continue;
    out[key] = stripAstPositions(child, depth + 1);
  }
  return out;
};

const digestAstNode = (node: unknown): Sha256Digest =>
  sha256Digest(canonicalJson(stripAstPositions(node)));

const collectIdents = (node: unknown): ReadonlyArray<string> => {
  const out = new Set<string>();
  const stack: Array<unknown> = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur === null || cur === undefined || typeof cur !== "object") continue;
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    if (!isAstNode(cur)) continue;
    const t = cur.type;
    const name = cur["name"];
    if (t === "Identifier" && typeof name === "string") {
      out.add(name);
      continue;
    }
    if (t === "MemberExpression" && cur["computed"] !== true) {
      stack.push(cur["object"]);
      continue;
    }
    if (t === "ObjectProperty" && cur["computed"] !== true) {
      stack.push(cur["value"]);
      continue;
    }
    if (t === "TSTypeReference") {
      stack.push(cur["typeName"]);
      stack.push(cur["typeParameters"]);
      continue;
    }
    for (const key of Object.keys(cur)) {
      if (IGNORED_AST_KEYS.has(key)) continue;
      stack.push(cur[key]);
    }
  }
  return sortStrings(out);
};

const collectPatternNames = (pattern: unknown, out: Array<string>): void => {
  if (!isAstNode(pattern)) return;
  const t = pattern.type;
  const name = pattern["name"];
  if (t === "Identifier" && typeof name === "string") {
    out.push(name);
    return;
  }
  if (t === "AssignmentPattern") {
    collectPatternNames(pattern["left"], out);
    return;
  }
  if (t === "RestElement") {
    collectPatternNames(pattern["argument"], out);
    return;
  }
  if (t === "ArrayPattern") {
    const elems = pattern["elements"];
    if (Arr.isArray(elems)) {
      for (const el of elems) collectPatternNames(el, out);
    }
    return;
  }
  if (t === "ObjectPattern") {
    const props = pattern["properties"];
    if (Arr.isArray(props)) {
      for (const prop of props) {
        if (!isAstNode(prop)) continue;
        if (prop.type === "RestElement")
          collectPatternNames(prop["argument"], out);
        else collectPatternNames(prop["value"], out);
      }
    }
  }
};

const detectDynamicImport = (root: unknown): string | undefined => {
  const stack: Array<unknown> = [root];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur === null || cur === undefined || typeof cur !== "object") continue;
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    if (!isAstNode(cur)) continue;
    const t = cur.type;
    if (t === "ImportExpression" || t === "Import")
      return "dynamic import() is not statically analyzable";
    if (t === "CallExpression") {
      const callee = cur["callee"];
      if (isAstNode(callee)) {
        if (callee.type === "Import")
          return "dynamic import() is not statically analyzable";
        if (callee.type === "Identifier" && callee["name"] === "require")
          return "dynamic require() is not statically analyzable";
      }
    }
    for (const key of Object.keys(cur)) {
      if (IGNORED_AST_KEYS.has(key)) continue;
      stack.push(cur[key]);
    }
  }
  return undefined;
};

const identName = (node: unknown): string | undefined => {
  if (!isAstNode(node)) return undefined;
  const name = node["name"];
  if (node.type === "Identifier" && typeof name === "string") return name;
  const val = node["value"];
  if (node.type === "StringLiteral" && typeof val === "string") return val;
  return undefined;
};

const sourceSpec = (stmt: TsAstNode): string | undefined => {
  const src = stmt["source"];
  if (!isAstNode(src)) return undefined;
  const val = src["value"];
  return typeof val === "string" && val !== "" ? val : undefined;
};

const registerDeclaration = (
  decl: TsAstNode,
  localDecls: Map<string, SymbolDeclInfo>,
  exported: boolean,
  exports: Map<string, SymbolDeclInfo>
): void => {
  if (decl.type === "VariableDeclaration") {
    const decls = decl["declarations"];
    if (!Arr.isArray(decls)) return;
    for (const item of decls) {
      if (!isAstNode(item)) continue;
      const names: Array<string> = [];
      collectPatternNames(item["id"], names);
      const digest = digestAstNode({
        type: "VariableDeclarator",
        kind: decl["kind"],
        id: item["id"],
        init: item["init"],
      });
      const refs = collectIdents(item["init"]);
      for (const name of names) {
        const info: SymbolDeclInfo = {
          localName: name,
          astDigest: digest,
          referencedIdents: Arr.filter(refs, (r) => r !== name),
        };
        localDecls.set(name, info);
        if (exported) exports.set(name, info);
      }
    }
    return;
  }
  const name = identName(decl["id"]);
  if (name === undefined) return;
  const info: SymbolDeclInfo = {
    localName: name,
    astDigest: digestAstNode(decl),
    referencedIdents: Arr.filter(collectIdents(decl), (r) => r !== name),
  };
  localDecls.set(name, info);
  if (exported) exports.set(name, info);
};

export const parseTsModule = (input: {
  readonly file: string;
  readonly source: string;
}): Result.Result<ParsedModuleInfo, ModuleParseError> => {
  const { file, source } = input;
  const parsed = Result.try({
    try: () =>
      parse(source, {
        sourceType: "module",
        plugins: ["typescript", "jsx", "decorators-legacy"],
        errorRecovery: false,
      }),
    catch: (e) => ({
      code: "unparseable-source" as const,
      message: `${file}: ${e instanceof Error ? e.message : String(e)}`,
    }),
  });
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const program = parsed.success.program;
  const dyn = detectDynamicImport(program);
  if (dyn !== undefined)
    return Result.fail({
      code: "dynamic-import",
      message: `${file}: ${dyn}`,
    });
  const imports = new Set<string>();
  const symbolImports = new Map<string, LocalImportRef>();
  const sideEffectImports = new Set<string>();
  const localDecls = new Map<string, SymbolDeclInfo>();
  const exports = new Map<string, SymbolDeclInfo>();
  const reexports = new Map<string, ReexportRef>();
  const starReexports = new Set<string>();
  const localExportAliases: Array<readonly [string, string]> = [];
  const initNodes: Array<unknown> = [];
  const rawBody = isAstNode(program) ? program["body"] : undefined;
  const body = Arr.isArray(rawBody) ? rawBody : [];
  for (const stmt of body) {
    if (!isAstNode(stmt)) continue;
    const t = stmt.type;
    if (t === "ImportDeclaration") {
      const spec = sourceSpec(stmt);
      if (spec === undefined) continue;
      imports.add(spec);
      const rawSpecs = stmt["specifiers"];
      const specs = Arr.isArray(rawSpecs) ? rawSpecs : [];
      if (specs.length === 0) {
        sideEffectImports.add(spec);
        continue;
      }
      for (const s of specs) {
        if (!isAstNode(s)) continue;
        const local = identName(s["local"]);
        if (local === undefined) continue;
        if (s.type === "ImportDefaultSpecifier") {
          symbolImports.set(local, {
            specifier: spec,
            importedName: "default",
            localName: local,
          });
        } else if (s.type === "ImportNamespaceSpecifier") {
          symbolImports.set(local, {
            specifier: spec,
            importedName: "*",
            localName: local,
          });
        } else {
          const imported = identName(s["imported"]) ?? local;
          symbolImports.set(local, {
            specifier: spec,
            importedName: imported,
            localName: local,
          });
        }
      }
      continue;
    }
    if (t === "ExportAllDeclaration") {
      const spec = sourceSpec(stmt);
      if (spec !== undefined) {
        imports.add(spec);
        starReexports.add(spec);
      }
      continue;
    }
    if (t === "ExportDefaultDeclaration") {
      const decl = stmt["declaration"];
      const refName = identName(decl);
      if (refName !== undefined) {
        localExportAliases.push(["default", refName]);
      } else if (isAstNode(decl)) {
        const info: SymbolDeclInfo = {
          localName: "default",
          astDigest: digestAstNode(decl),
          referencedIdents: collectIdents(decl),
        };
        exports.set("default", info);
        localDecls.set("default", info);
        const namedId = identName(decl["id"]);
        if (namedId !== undefined) localDecls.set(namedId, info);
      }
      continue;
    }
    if (t === "ExportNamedDeclaration") {
      const spec = sourceSpec(stmt);
      const rawSpecs = stmt["specifiers"];
      const specs = Arr.isArray(rawSpecs) ? rawSpecs : [];
      if (spec !== undefined) {
        imports.add(spec);
        for (const s of specs) {
          if (!isAstNode(s)) continue;
          const exportedName = identName(s["exported"]);
          if (exportedName === undefined) continue;
          if (s.type === "ExportNamespaceSpecifier") {
            reexports.set(exportedName, {
              specifier: spec,
              importedName: "*",
              exportedName,
            });
          } else {
            const local = identName(s["local"]) ?? exportedName;
            reexports.set(exportedName, {
              specifier: spec,
              importedName: local,
              exportedName,
            });
          }
        }
        continue;
      }
      const decl = stmt["declaration"];
      if (isAstNode(decl)) {
        registerDeclaration(decl, localDecls, true, exports);
      }
      for (const s of specs) {
        if (!isAstNode(s)) continue;
        const local = identName(s["local"]);
        const exportedName = identName(s["exported"]);
        if (local !== undefined && exportedName !== undefined)
          localExportAliases.push([exportedName, local]);
      }
      continue;
    }
    if (
      t === "FunctionDeclaration" ||
      t === "ClassDeclaration" ||
      t === "VariableDeclaration" ||
      t === "TSTypeAliasDeclaration" ||
      t === "TSInterfaceDeclaration" ||
      t === "TSEnumDeclaration" ||
      t === "TSModuleDeclaration"
    ) {
      registerDeclaration(stmt, localDecls, false, exports);
      continue;
    }
    initNodes.push(stmt);
  }
  for (const [exportedName, localName] of localExportAliases) {
    const decl = localDecls.get(localName);
    if (decl !== undefined) {
      exports.set(exportedName, decl);
      continue;
    }
    const imp = symbolImports.get(localName);
    if (imp !== undefined) {
      reexports.set(exportedName, {
        specifier: imp.specifier,
        importedName: imp.importedName,
        exportedName,
      });
    }
  }
  return Result.succeed({
    file,
    language: "ts",
    imports: sortStrings(imports),
    symbolImports,
    sideEffectImports: sortStrings(sideEffectImports),
    exports,
    localDecls,
    reexports,
    starReexports: sortStrings(starReexports),
    moduleInitDigest: initNodes.length === 0 ? null : digestAstNode(initNodes),
  });
};

const TS_EXTS = [
  ".ts",
  ".tsx",
  ".mts",
  ".cts",
  ".js",
  ".jsx",
  ".mjs",
  ".cjs",
] as const;

const EXTERNAL_PKG_RE =
  /^(?:(?:node|bun):)?(?:@[A-Za-z0-9._~-]+\/)?[A-Za-z0-9~-][A-Za-z0-9._~-]*(?:\/(?!\.{1,2}(?:\/|$))[A-Za-z0-9._+-]+)*$/u;

const normalizePosix = (raw: string): string | undefined => {
  const parts: Array<string> = [];
  for (const seg of Str.split("/")(raw)) {
    if (seg === "" || seg === ".") continue;
    if (seg === "..") {
      if (parts.length === 0) return undefined;
      parts.pop();
    } else {
      parts.push(seg);
    }
  }
  return Arr.join(parts, "/");
};

export const resolveTsImport = (input: {
  readonly fromFile: string;
  readonly specifier: string;
  readonly knownFiles: ReadonlySet<string>;
}): Result.Result<string | null, string> => {
  const { fromFile, knownFiles, specifier } = input;
  if (!Str.startsWith(".")(specifier)) {
    if (
      EXTERNAL_PKG_RE.test(specifier) &&
      !Str.startsWith("@proofseam/")(specifier)
    )
      return Result.succeed(null);
    return Result.fail(
      `unresolved non-relative import "${specifier}" in ${fromFile}`
    );
  }
  const slashIdx = fromFile.lastIndexOf("/");
  const baseDir = slashIdx < 0 ? "" : Str.slice(0, slashIdx)(fromFile);
  const joined = baseDir === "" ? specifier : `${baseDir}/${specifier}`;
  const base = normalizePosix(joined);
  if (base === undefined || base === "")
    return Result.fail(
      `import "${specifier}" in ${fromFile} escapes repo root`
    );
  const candidates: Array<string> = [base];
  const jsMatch = /^(.*)\.([cm]?)jsx?$/u.exec(base);
  if (jsMatch !== null) {
    const stem = jsMatch[1] ?? "";
    const flavor = jsMatch[2] ?? "";
    candidates.push(`${stem}.${flavor}ts`, `${stem}.${flavor}tsx`);
  }
  for (const ext of TS_EXTS)
    candidates.push(`${base}${ext}`, `${base}/index${ext}`);
  const unique = Arr.sort(Arr.dedupe(candidates), Order.String);
  for (const cand of candidates) {
    if (knownFiles.has(cand)) return Result.succeed(cand);
  }
  return Result.fail(
    `unresolved local import "${specifier}" in ${fromFile} (checked ${String(unique.length)} candidates)`
  );
};
