import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { isConfinedPath } from "./contract/source-glob.ts";
import { type Sha256Digest, sha256Digest } from "./contract/text.ts";
import {
  prepareRustSyntax,
  type RustNode,
  withRustTree,
} from "./realize/rust-syntax.ts";
import { decodeStrictUtf8, readUnlinkedBytes } from "./strict-utf8.ts";
import { JS_AST_METADATA_KEYS, type JsNode } from "./witness/ast-walker.ts";
import { parseImports } from "./witness/core.ts";
import { type LeanToken, scanLeanTokens } from "./witness/dx.ts";
import { parseSourceSync } from "./witness/js-parse.ts";

export type SourceLanguage = "typescript" | "rust" | "lean" | "other";

export type SymbolKind =
  | "value"
  | "type"
  | "const"
  | "macro"
  | "declaration"
  | "file";

export interface BuildEnvironment {
  readonly featureFlags?: Readonly<Record<string, string>>;
  readonly buildSettings?: Readonly<Record<string, string>>;
  readonly toolVersions?: Readonly<Record<string, string>>;
}

export interface SourceFileSnapshot {
  readonly path: string;
  readonly content: string;
  readonly language?: SourceLanguage;
}

export interface ImportEdge {
  readonly from: string;
  readonly specifier: string;
  readonly resolved: string | null;
}

export interface ImportGraphSnapshot {
  readonly edges: ReadonlyArray<ImportEdge>;
  readonly complete: boolean;
}

export interface SeamSymbolBinding {
  readonly id: string;
  readonly name: string;
  readonly kind?: SymbolKind;
  readonly language?: SourceLanguage;
  readonly hintFile?: string;
}

export interface SeamDefinition {
  readonly id: string;
  readonly symbols: ReadonlyArray<SeamSymbolBinding>;
  readonly files?: ReadonlyArray<string>;
  readonly buildDeps?: ReadonlyArray<string>;
}

export interface ChangedSeamsInput {
  readonly seams: ReadonlyArray<SeamDefinition>;
  readonly beforeFiles: ReadonlyArray<SourceFileSnapshot>;
  readonly afterFiles: ReadonlyArray<SourceFileSnapshot>;
  readonly beforeGraph: ImportGraphSnapshot;
  readonly afterGraph: ImportGraphSnapshot;
  readonly beforeEnv?: BuildEnvironment;
  readonly afterEnv?: BuildEnvironment;
}

export type SeamReasonCode =
  | "unchanged"
  | "moved-or-reformatted"
  | "symbol-changed"
  | "dependency-changed"
  | "env-changed"
  | "symbol-deleted"
  | "symbol-missing"
  | "symbol-ambiguous"
  | "graph-incomplete"
  | "unresolved-import"
  | "dynamic-construct"
  | "unsupported-language"
  | "parse-error"
  | "file-changed";

export interface SeamEvaluation {
  readonly seamId: string;
  readonly affected: boolean;
  readonly refusal: boolean;
  readonly reason: SeamReasonCode;
  readonly message: string;
  readonly path: ReadonlyArray<string>;
  readonly beforeDigest?: Sha256Digest;
  readonly afterDigest?: Sha256Digest;
}

export interface ChangedSeamsResult {
  readonly evaluations: ReadonlyArray<SeamEvaluation>;
  readonly affectedSeamIds: ReadonlyArray<string>;
  readonly refusedSeamIds: ReadonlyArray<string>;
}

interface ImportBinding {
  readonly local: string;
  readonly imported: string;
  readonly specifier: string;
  readonly isNamespace: boolean;
}

interface ReexportBinding {
  readonly exported: string;
  readonly local: string;
  readonly specifier: string;
}

interface ParsedSymbol {
  readonly name: string;
  readonly kind: SymbolKind;
  readonly language: SourceLanguage;
  readonly file: string;
  readonly ownDigest: Sha256Digest;
  readonly refs: ReadonlyArray<string>;
  readonly dynamicReasons: ReadonlyArray<string>;
  readonly exported: boolean;
  readonly extraDigestParts?: ReadonlyArray<string>;
}

interface ParsedFile {
  readonly path: string;
  readonly language: SourceLanguage;
  readonly fileDigest: Sha256Digest;
  readonly symbols: ReadonlyArray<ParsedSymbol>;
  readonly imports: ReadonlyArray<ImportBinding>;
  readonly reexports: ReadonlyArray<ReexportBinding>;
  readonly exportAllSpecifiers: ReadonlyArray<string>;
  readonly importSpecifiers: ReadonlyArray<string>;
  readonly dynamicReasons: ReadonlyArray<string>;
  readonly parseError: string | undefined;
  readonly extraModNames?: ReadonlyArray<string>;
}

interface FileIndex {
  readonly files: ReadonlyMap<string, ParsedFile>;
  readonly edgesByFrom: ReadonlyMap<string, ReadonlyArray<ImportEdge>>;
  readonly edgesByFromSpec: ReadonlyMap<string, ReadonlyArray<string | null>>;
  readonly allSymbolsByName: ReadonlyMap<string, ReadonlyArray<ParsedSymbol>>;
  readonly symbolsByFileName: ReadonlyMap<string, ReadonlyArray<ParsedSymbol>>;
  readonly leanModuleToFile: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly complete: boolean;
}

interface ClosureResult {
  readonly ok: boolean;
  readonly reason?: SeamReasonCode;
  readonly message?: string;
  readonly path: ReadonlyArray<string>;
  readonly digest?: Sha256Digest;
  readonly reachableFiles: ReadonlySet<string>;
  readonly symbolDigests: ReadonlyMap<string, Sha256Digest>;
  readonly symbolOrder: ReadonlyArray<{
    readonly key: string;
    readonly sym: ParsedSymbol;
    readonly deps: ReadonlyArray<string>;
  }>;
}

const TS_EXT_RE = /\.[cm]?[jt]sx?$/iu;
const RUST_EXT_RE = /\.rs$/iu;
const LEAN_EXT_RE = /\.lean$/iu;

const LEAN_MODIFIERS = new Set([
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
  "nonrec",
  "local",
  "scoped",
  "meta",
]);

const LEAN_DECL_KINDS = new Map<string, SymbolKind>([
  ["theorem", "declaration"],
  ["lemma", "declaration"],
  ["def", "declaration"],
  ["abbrev", "declaration"],
  ["opaque", "declaration"],
  ["axiom", "declaration"],
  ["inductive", "type"],
  ["structure", "type"],
  ["class", "type"],
  ["instance", "declaration"],
  ["constant", "const"],
]);

const LEAN_DYNAMIC_KEYWORDS = new Set([
  "macro",
  "syntax",
  "elab",
  "notation",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "macro_rules",
  "elab_rules",
  "run_cmd",
  "run_elab",
  "run_meta",
  "initialize",
  "builtin_initialize",
  "set_option",
  "by_elab",
  "attribute",
  "deriving",
]);

const LEAN_IGNORED_WORDS = new Set([
  "by",
  "where",
  "let",
  "have",
  "show",
  "from",
  "fun",
  "match",
  "with",
  "if",
  "then",
  "else",
  "do",
  "return",
  "in",
  "for",
  "calc",
  "suffices",
  "intro",
  "intros",
  "exact",
  "apply",
  "rw",
  "simp",
  "rfl",
  "cases",
  "induction",
  "obtain",
  "rcases",
  "refine",
  "unfold",
  "change",
  "sorry",
  "admit",
  "forall",
  "exists",
  "Type",
  "Prop",
  "Sort",
  "true",
  "false",
  "Nat",
  "Int",
  "Bool",
  "String",
  "Unit",
  "List",
  "Option",
  "Array",
  "Except",
  "IO",
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
  "nonrec",
  "local",
  "scoped",
  "meta",
  "public",
]);

const JS_DYNAMIC_CALLS = new Set(["eval", "Function", "require"]);
const JS_DYNAMIC_GLOBALS = new Set(["globalThis", "window", "self", "global"]);
const JS_DYNAMIC_IDENTS = new Set(["Proxy", "Reflect"]);
const JS_BUILTIN_TYPE_NAMES = new Set([
  "Array",
  "ReadonlyArray",
  "Record",
  "Readonly",
  "Partial",
  "Required",
  "Pick",
  "Omit",
  "Exclude",
  "Extract",
  "NonNullable",
  "ReturnType",
  "Parameters",
  "Promise",
  "Map",
  "Set",
  "ReadonlyMap",
  "ReadonlySet",
  "Error",
  "RegExp",
  "Date",
  "Uint8Array",
  "Buffer",
  "Iterable",
  "IterableIterator",
]);

const RUST_DYNAMIC_MACROS = new Set([
  "include",
  "include_str",
  "include_bytes",
  "env",
  "option_env",
  "concat_idents",
]);

const RUST_BUILTIN_TYPES = new Set([
  "bool",
  "char",
  "str",
  "u8",
  "u16",
  "u32",
  "u64",
  "u128",
  "usize",
  "i8",
  "i16",
  "i32",
  "i64",
  "i128",
  "isize",
  "f32",
  "f64",
  "Self",
  "Option",
  "Result",
  "Some",
  "None",
  "Ok",
  "Err",
  "Vec",
  "String",
  "Box",
  "Copy",
  "Clone",
  "Debug",
  "Default",
  "PartialEq",
  "Eq",
  "PartialOrd",
  "Ord",
  "Hash",
  "Send",
  "Sync",
  "Sized",
  "Drop",
  "From",
  "Into",
  "AsRef",
  "AsMut",
  "Iterator",
]);

const RUST_ITEM_KINDS = new Map<string, SymbolKind>([
  ["function_item", "value"],
  ["function_signature_item", "value"],
  ["const_item", "const"],
  ["static_item", "const"],
  ["type_item", "type"],
  ["struct_item", "type"],
  ["enum_item", "type"],
  ["trait_item", "type"],
  ["union_item", "type"],
  ["macro_definition", "macro"],
]);

const isRec = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const strOf = (node: JsNode, key: string): string | undefined => {
  const value = node[key];
  return typeof value === "string" ? value : undefined;
};

const arrOf = (node: JsNode, key: string): ReadonlyArray<unknown> => {
  const value = node[key];
  return Arr.isArray(value) ? value : [];
};

const sortStrings = (values: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(values), Order.String);

const hashList = (tag: string, parts: ReadonlyArray<string>): Sha256Digest => {
  let encoded = `${String(tag.length)}:${tag}|`;
  for (const part of parts) encoded += `${String(part.length)}:${part},`;
  return sha256Digest(encoded);
};

const encodeJsonString = S.encodeSync(S.fromJsonString(S.String));

export const detectSourceLanguage = (input: {
  readonly filePath: string;
  readonly override?: SourceLanguage;
}): SourceLanguage => {
  if (input.override !== undefined) return input.override;
  if (TS_EXT_RE.test(input.filePath)) return "typescript";
  if (RUST_EXT_RE.test(input.filePath)) return "rust";
  if (LEAN_EXT_RE.test(input.filePath)) return "lean";
  return "other";
};

const symFileKey = (file: string, name: string): string =>
  `${String(file.length)}:${file}#${name}`;

const edgeKey = (from: string, specifier: string): string =>
  `${String(from.length)}:${from}->${specifier}`;

const canonicalJsValue = (value: unknown): string => {
  if (value === null) return "null";
  if (value === undefined) return "undefined";
  if (typeof value === "string") return `s:${encodeJsonString(value)}`;
  if (typeof value === "number") {
    return Object.is(value, -0) ? "n:-0" : `n:${String(value)}`;
  }
  if (typeof value === "boolean") return value ? "b:1" : "b:0";
  if (typeof value === "bigint") return `bi:${value.toString()}`;
  if (value instanceof RegExp) return `re:${value.source}/${value.flags}`;
  if (Arr.isArray(value)) {
    const items: Array<string> = [];
    for (const item of value) items.push(canonicalJsValue(item));
    return `[${Arr.join(items, ",")}]`;
  }
  if (isRec(value)) {
    const type = strOf(value, "type");
    const keys = Arr.sort(
      Arr.filter(Rec.keys(value), (key) => {
        if (JS_AST_METADATA_KEYS.has(key)) return false;
        if (type === "StringLiteral" && key === "value") return true;
        if (type === "NumericLiteral" && key === "value") return true;
        if (type === "BigIntLiteral" && key === "value") return true;
        if (key === "comments" || key === "tokens" || key === "errors") {
          return false;
        }
        return true;
      }),
      Order.String
    );
    const parts: Array<string> = [];
    if (type !== undefined) parts.push(`"type":${encodeJsonString(type)}`);
    for (const key of keys) {
      const child = value[key];
      if (child === undefined) continue;
      parts.push(`${encodeJsonString(key)}:${canonicalJsValue(child)}`);
    }
    return `{${Arr.join(parts, ",")}}`;
  }
  return `o:${typeof value}`;
};

const collectPatternBindings = (node: unknown, out: Set<string>): void => {
  if (!isRec(node)) return;
  const type = strOf(node, "type");
  if (type === undefined) return;
  switch (type) {
    case "Identifier": {
      const name = strOf(node, "name");
      if (name !== undefined) out.add(name);
      return;
    }
    case "AssignmentPattern":
      collectPatternBindings(node["left"], out);
      return;
    case "RestElement":
      collectPatternBindings(node["argument"], out);
      return;
    case "ArrayPattern":
      for (const el of arrOf(node, "elements")) {
        collectPatternBindings(el, out);
      }
      return;
    case "ObjectPattern":
      for (const prop of arrOf(node, "properties")) {
        if (!isRec(prop)) continue;
        if (strOf(prop, "type") === "RestElement") {
          collectPatternBindings(prop["argument"], out);
        } else {
          collectPatternBindings(prop["value"], out);
        }
      }
      return;
    case "TSParameterProperty":
      collectPatternBindings(node["parameter"], out);
      return;
    default:
      return;
  }
};

const collectTypeParamNames = (node: JsNode, out: Set<string>): void => {
  const tp = node["typeParameters"];
  if (!isRec(tp)) return;
  for (const param of arrOf(tp, "params")) {
    if (!isRec(param)) continue;
    const name = param["name"];
    if (typeof name === "string") out.add(name);
    else if (isRec(name)) {
      const inner = strOf(name, "name");
      if (inner !== undefined) out.add(inner);
    }
  }
};

const collectStatementBindings = (stmt: unknown, out: Set<string>): void => {
  if (!isRec(stmt)) return;
  const type = strOf(stmt, "type");
  if (
    type === "FunctionDeclaration" ||
    type === "ClassDeclaration" ||
    type === "TSTypeAliasDeclaration" ||
    type === "TSInterfaceDeclaration" ||
    type === "TSEnumDeclaration"
  ) {
    const id = stmt["id"];
    if (isRec(id)) {
      const name = strOf(id, "name");
      if (name !== undefined) out.add(name);
    }
    return;
  }
  if (type === "VariableDeclaration") {
    for (const decl of arrOf(stmt, "declarations")) {
      if (isRec(decl)) collectPatternBindings(decl["id"], out);
    }
  }
};

const rootOfEntityName = (node: unknown): string | undefined => {
  if (!isRec(node)) return undefined;
  const type = strOf(node, "type");
  if (type === "Identifier") return strOf(node, "name");
  if (type === "TSQualifiedName") return rootOfEntityName(node["left"]);
  if (type === "MemberExpression") return rootOfEntityName(node["object"]);
  return undefined;
};

const isMemberOnDynamicGlobal = (node: JsNode): boolean => {
  const obj = node["object"];
  if (!isRec(obj) || strOf(obj, "type") !== "Identifier") return false;
  const name = strOf(obj, "name");
  return name !== undefined && JS_DYNAMIC_GLOBALS.has(name);
};

const analyzeJsRefs = (
  node: unknown,
  scope: ReadonlySet<string>,
  refs: Set<string>,
  dynamics: Set<string>,
  isTypeContext: boolean
): void => {
  if (node === null || node === undefined) return;
  if (Arr.isArray(node)) {
    for (const item of node) {
      analyzeJsRefs(item, scope, refs, dynamics, isTypeContext);
    }
    return;
  }
  if (!isRec(node)) return;
  const type = strOf(node, "type");
  if (type === undefined) return;

  if (type === "WithStatement") {
    dynamics.add("with statement");
  }
  if (type === "ImportExpression") {
    dynamics.add("dynamic import()");
  }
  if (type === "CallExpression" || type === "NewExpression") {
    const callee = node["callee"];
    if (isRec(callee)) {
      const calleeType = strOf(callee, "type");
      if (calleeType === "Identifier") {
        const name = strOf(callee, "name");
        if (name !== undefined && JS_DYNAMIC_CALLS.has(name)) {
          dynamics.add(`dynamic call ${name}`);
        }
      } else if (
        calleeType === "MemberExpression" &&
        isMemberOnDynamicGlobal(callee)
      ) {
        const prop = callee["property"];
        if (isRec(prop)) {
          const propName =
            callee["computed"] === true
              ? strOf(prop, "value")
              : strOf(prop, "name");
          if (propName !== undefined && JS_DYNAMIC_CALLS.has(propName)) {
            dynamics.add(`dynamic global call ${propName}`);
          }
        }
      }
    }
  }
  if (type === "MemberExpression" && node["computed"] === true) {
    if (isMemberOnDynamicGlobal(node)) {
      dynamics.add("computed global access");
    }
  }

  if (type === "Identifier") {
    const name = strOf(node, "name");
    if (name !== undefined && !scope.has(name)) {
      if (!isTypeContext && JS_DYNAMIC_IDENTS.has(name)) {
        dynamics.add(`dynamic identifier ${name}`);
      }
      if (!isTypeContext && JS_DYNAMIC_CALLS.has(name)) {
        dynamics.add(`dynamic reference ${name}`);
      }
      if (!isTypeContext || !JS_BUILTIN_TYPE_NAMES.has(name)) {
        refs.add(name);
      }
    }
    return;
  }

  if (type === "TSTypeReference") {
    const root = rootOfEntityName(node["typeName"]);
    if (
      root !== undefined &&
      !scope.has(root) &&
      !JS_BUILTIN_TYPE_NAMES.has(root)
    ) {
      refs.add(root);
    }
    analyzeJsRefs(node["typeArguments"], scope, refs, dynamics, true);
    analyzeJsRefs(node["typeParameters"], scope, refs, dynamics, true);
    return;
  }

  if (type === "TSImportType") {
    dynamics.add("TS import() type");
    return;
  }

  if (type === "TSTypeQuery") {
    const root = rootOfEntityName(node["exprName"]);
    if (root !== undefined && !scope.has(root)) {
      refs.add(root);
    }
    analyzeJsRefs(node["typeArguments"], scope, refs, dynamics, true);
    return;
  }

  if (
    type === "FunctionDeclaration" ||
    type === "FunctionExpression" ||
    type === "ArrowFunctionExpression"
  ) {
    const nextScope = new Set(scope);
    const id = node["id"];
    if (isRec(id)) {
      const name = strOf(id, "name");
      if (name !== undefined) nextScope.add(name);
    }
    collectTypeParamNames(node, nextScope);
    for (const param of arrOf(node, "params")) {
      analyzeJsRefs(param, nextScope, refs, dynamics, false);
      collectPatternBindings(param, nextScope);
    }
    analyzeJsRefs(node["returnType"], nextScope, refs, dynamics, true);
    analyzeJsRefs(node["body"], nextScope, refs, dynamics, false);
    return;
  }

  if (type === "BlockStatement") {
    const nextScope = new Set(scope);
    for (const stmt of arrOf(node, "body")) {
      collectStatementBindings(stmt, nextScope);
    }
    for (const stmt of arrOf(node, "body")) {
      analyzeJsRefs(stmt, nextScope, refs, dynamics, false);
    }
    return;
  }

  if (type === "CatchClause") {
    const nextScope = new Set(scope);
    collectPatternBindings(node["param"], nextScope);
    analyzeJsRefs(node["param"], nextScope, refs, dynamics, false);
    analyzeJsRefs(node["body"], nextScope, refs, dynamics, false);
    return;
  }

  if (type === "ClassDeclaration" || type === "ClassExpression") {
    const nextScope = new Set(scope);
    const id = node["id"];
    if (isRec(id)) {
      const name = strOf(id, "name");
      if (name !== undefined) nextScope.add(name);
    }
    collectTypeParamNames(node, nextScope);
    analyzeJsRefs(node["decorators"], scope, refs, dynamics, false);
    analyzeJsRefs(node["superClass"], scope, refs, dynamics, false);
    analyzeJsRefs(node["superTypeArguments"], scope, refs, dynamics, true);
    analyzeJsRefs(node["superTypeParameters"], scope, refs, dynamics, true);
    analyzeJsRefs(node["implements"], nextScope, refs, dynamics, true);
    analyzeJsRefs(node["body"], nextScope, refs, dynamics, false);
    return;
  }

  if (type === "TSTypeAliasDeclaration" || type === "TSInterfaceDeclaration") {
    const nextScope = new Set(scope);
    const id = node["id"];
    if (isRec(id)) {
      const name = strOf(id, "name");
      if (name !== undefined) nextScope.add(name);
    }
    collectTypeParamNames(node, nextScope);
    analyzeJsRefs(node["typeParameters"], nextScope, refs, dynamics, true);
    analyzeJsRefs(node["extends"], nextScope, refs, dynamics, true);
    analyzeJsRefs(node["typeAnnotation"], nextScope, refs, dynamics, true);
    analyzeJsRefs(node["body"], nextScope, refs, dynamics, true);
    return;
  }

  if (type === "MemberExpression" || type === "OptionalMemberExpression") {
    analyzeJsRefs(node["object"], scope, refs, dynamics, isTypeContext);
    if (node["computed"] === true) {
      analyzeJsRefs(node["property"], scope, refs, dynamics, isTypeContext);
    }
    return;
  }

  if (type === "ObjectProperty" || type === "ClassProperty") {
    if (node["computed"] === true) {
      analyzeJsRefs(node["key"], scope, refs, dynamics, isTypeContext);
    }
    analyzeJsRefs(node["decorators"], scope, refs, dynamics, false);
    analyzeJsRefs(node["typeAnnotation"], scope, refs, dynamics, true);
    analyzeJsRefs(node["value"], scope, refs, dynamics, isTypeContext);
    return;
  }

  if (type === "VariableDeclarator") {
    analyzeJsRefs(node["id"], scope, refs, dynamics, false);
    analyzeJsRefs(node["init"], scope, refs, dynamics, false);
    return;
  }

  for (const key of Rec.keys(node)) {
    if (
      JS_AST_METADATA_KEYS.has(key) ||
      key === "comments" ||
      key === "tokens" ||
      key === "errors"
    ) {
      continue;
    }
    if (
      (type === "ClassMethod" ||
        type === "ObjectMethod" ||
        type === "TSMethodSignature" ||
        type === "TSPropertySignature") &&
      key === "key" &&
      node["computed"] !== true
    ) {
      continue;
    }
    if (
      (type === "LabeledStatement" ||
        type === "BreakStatement" ||
        type === "ContinueStatement") &&
      key === "label"
    ) {
      continue;
    }
    if (type === "TSEnumMember" && key === "id") {
      continue;
    }
    if (key === "typeAnnotation" || key === "returnType") {
      analyzeJsRefs(node[key], scope, refs, dynamics, true);
      continue;
    }
    analyzeJsRefs(node[key], scope, refs, dynamics, isTypeContext);
  }
};

const isPureTopLevelStatement = (stmt: JsNode): boolean => {
  const type = strOf(stmt, "type");
  return (
    type === "ImportDeclaration" ||
    type === "ExportNamedDeclaration" ||
    type === "ExportDefaultDeclaration" ||
    type === "ExportAllDeclaration" ||
    type === "FunctionDeclaration" ||
    type === "ClassDeclaration" ||
    type === "VariableDeclaration" ||
    type === "TSTypeAliasDeclaration" ||
    type === "TSInterfaceDeclaration" ||
    type === "TSEnumDeclaration" ||
    type === "EmptyStatement"
  );
};

const parseTypeScriptFile = (file: SourceFileSnapshot): ParsedFile => {
  const fileDigest = sha256Digest(file.content);
  const parsed = parseSourceSync({
    filename: file.path,
    source: file.content,
  });
  if (parsed.internalFailure || parsed.errors.length > 0) {
    return {
      path: file.path,
      language: "typescript",
      fileDigest,
      symbols: [],
      imports: [],
      reexports: [],
      exportAllSpecifiers: [],
      importSpecifiers: [],
      dynamicReasons: [],
      parseError:
        parsed.errors[0]?.message ?? "failed to parse TypeScript source",
    };
  }
  const imports: Array<ImportBinding> = [];
  const reexports: Array<ReexportBinding> = [];
  const exportAllSpecifiers: Array<string> = [];
  const importSpecifiers: Array<string> = [];
  const fileDynamics: Array<string> = [];
  const rawDecls: Array<{
    readonly name: string;
    readonly kind: SymbolKind;
    readonly node: JsNode;
    readonly exported: boolean;
  }> = [];

  const registerDecl = (decl: JsNode, exported: boolean): void => {
    const type = strOf(decl, "type");
    if (type === "FunctionDeclaration") {
      const id = decl["id"];
      const name = isRec(id) ? strOf(id, "name") : undefined;
      if (name === undefined) {
        fileDynamics.push("anonymous default function declaration");
        return;
      }
      rawDecls.push({ name, kind: "value", node: decl, exported });
      return;
    }
    if (type === "ClassDeclaration") {
      const id = decl["id"];
      const name = isRec(id) ? strOf(id, "name") : undefined;
      if (name === undefined) {
        fileDynamics.push("anonymous default class declaration");
        return;
      }
      rawDecls.push({ name, kind: "value", node: decl, exported });
      return;
    }
    if (
      type === "TSTypeAliasDeclaration" ||
      type === "TSInterfaceDeclaration" ||
      type === "TSEnumDeclaration"
    ) {
      const id = decl["id"];
      const name = isRec(id) ? strOf(id, "name") : undefined;
      if (name !== undefined) {
        rawDecls.push({ name, kind: "type", node: decl, exported });
      }
      return;
    }
    if (type === "VariableDeclaration") {
      const kind: SymbolKind =
        strOf(decl, "kind") === "const" ? "const" : "value";
      for (const declarator of arrOf(decl, "declarations")) {
        if (!isRec(declarator)) continue;
        const id = declarator["id"];
        if (isRec(id) && strOf(id, "type") === "Identifier") {
          const name = strOf(id, "name");
          if (name !== undefined) {
            rawDecls.push({
              name,
              kind,
              node: declarator,
              exported,
            });
          }
        } else {
          const bound = new Set<string>();
          collectPatternBindings(id, bound);
          fileDynamics.push("top-level destructured binding");
          for (const name of bound) {
            rawDecls.push({ name, kind, node: declarator, exported });
          }
        }
      }
      return;
    }
    fileDynamics.push(`unsupported top-level declaration ${type ?? "unknown"}`);
  };

  for (const rawStmt of parsed.program.body) {
    if (!isRec(rawStmt)) continue;
    const type = strOf(rawStmt, "type");
    if (!isPureTopLevelStatement(rawStmt)) {
      fileDynamics.push(`top-level executable statement ${type ?? "unknown"}`);
      continue;
    }
    if (type === "EmptyStatement") continue;
    if (type === "ImportDeclaration") {
      const src = rawStmt["source"];
      const spec = isRec(src) ? strOf(src, "value") : undefined;
      if (spec === undefined) {
        fileDynamics.push("non-literal import specifier");
        continue;
      }
      importSpecifiers.push(spec);
      const specs = arrOf(rawStmt, "specifiers");
      for (const sp of specs) {
        if (!isRec(sp)) continue;
        const spType = strOf(sp, "type");
        const local = isRec(sp["local"])
          ? strOf(sp["local"], "name")
          : undefined;
        if (local === undefined) continue;
        if (spType === "ImportSpecifier") {
          const impNode = sp["imported"];
          const imported = isRec(impNode)
            ? (strOf(impNode, "name") ?? strOf(impNode, "value"))
            : undefined;
          if (imported !== undefined) {
            imports.push({
              local,
              imported,
              specifier: spec,
              isNamespace: false,
            });
          }
        } else if (spType === "ImportDefaultSpecifier") {
          imports.push({
            local,
            imported: "default",
            specifier: spec,
            isNamespace: false,
          });
        } else if (spType === "ImportNamespaceSpecifier") {
          imports.push({
            local,
            imported: "*",
            specifier: spec,
            isNamespace: true,
          });
          fileDynamics.push(`namespace import from ${spec}`);
        }
      }
      continue;
    }
    if (type === "ExportAllDeclaration") {
      const src = rawStmt["source"];
      const spec = isRec(src) ? strOf(src, "value") : undefined;
      if (spec === undefined) {
        fileDynamics.push("non-literal export-all specifier");
        continue;
      }
      importSpecifiers.push(spec);
      exportAllSpecifiers.push(spec);
      continue;
    }
    if (type === "ExportNamedDeclaration") {
      const src = rawStmt["source"];
      const spec = isRec(src) ? strOf(src, "value") : undefined;
      const decl = rawStmt["declaration"];
      if (isRec(decl)) registerDecl(decl, true);
      if (spec !== undefined) {
        importSpecifiers.push(spec);
        for (const sp of arrOf(rawStmt, "specifiers")) {
          if (!isRec(sp)) continue;
          const expNode = sp["exported"];
          const exported = isRec(expNode)
            ? (strOf(expNode, "name") ?? strOf(expNode, "value"))
            : undefined;
          const locNode = sp["local"];
          const local = isRec(locNode)
            ? (strOf(locNode, "name") ?? strOf(locNode, "value"))
            : undefined;
          if (exported !== undefined && local !== undefined) {
            reexports.push({ exported, local, specifier: spec });
          }
        }
      }
      continue;
    }
    if (type === "ExportDefaultDeclaration") {
      const decl = rawStmt["declaration"];
      if (isRec(decl)) registerDecl(decl, true);
      continue;
    }
    registerDecl(rawStmt, false);
  }

  const symbols: Array<ParsedSymbol> = [];
  for (const decl of rawDecls) {
    const refs = new Set<string>();
    const dynamics = new Set<string>();
    if (strOf(decl.node, "type") === "VariableDeclarator") {
      analyzeJsRefs(
        decl.node["id"],
        new Set([decl.name]),
        refs,
        dynamics,
        false
      );
      analyzeJsRefs(decl.node["init"], new Set(), refs, dynamics, false);
    } else {
      analyzeJsRefs(decl.node, new Set([decl.name]), refs, dynamics, false);
    }
    refs.delete(decl.name);
    const ownDigest = hashList("ts-sym/1", [
      decl.kind,
      decl.name,
      canonicalJsValue(decl.node),
    ]);
    symbols.push({
      name: decl.name,
      kind: decl.kind,
      language: "typescript",
      file: file.path,
      ownDigest,
      refs: sortStrings([...refs]),
      dynamicReasons: sortStrings([...dynamics]),
      exported: decl.exported,
    });
  }

  return {
    path: file.path,
    language: "typescript",
    fileDigest,
    symbols,
    imports,
    reexports,
    exportAllSpecifiers: sortStrings(exportAllSpecifiers),
    importSpecifiers: sortStrings(importSpecifiers),
    dynamicReasons: sortStrings(fileDynamics),
    parseError: undefined,
  };
};

const unrawRustIdent = (raw: string): string => Str.replace(/^r#/u, "")(raw);

const serializeRustNode = (node: RustNode): string => {
  if (node.type === "line_comment" || node.type === "block_comment") return "";
  if (node.type === "attribute_item" || node.type === "inner_attribute_item") {
    const text = node.text;
    if (/^#!?\[\s*doc\s*=/u.test(text)) return "";
  }
  if (node.childCount === 0) {
    return `${node.type}:${encodeJsonString(node.text)}`;
  }
  const parts: Array<string> = [];
  for (const child of node.children) {
    const rendered = serializeRustNode(child);
    if (rendered !== "") parts.push(rendered);
  }
  return `(${node.type} ${Arr.join(parts, " ")})`;
};

const extractRustUseBindings = (
  node: RustNode,
  prefix: ReadonlyArray<string>,
  imports: Array<ImportBinding>,
  importSpecifiers: Array<string>,
  dynamics: Array<string>
): void => {
  if (node.type === "scoped_identifier") {
    const pathNode = node.childForFieldName("path");
    const nameNode = node.childForFieldName("name");
    if (pathNode && nameNode) {
      const segs = Str.split("::")(pathNode.text);
      const spec = Arr.join([...prefix, ...segs], "::");
      const name = unrawRustIdent(nameNode.text);
      importSpecifiers.push(spec);
      imports.push({
        local: name,
        imported: name,
        specifier: spec,
        isNamespace: false,
      });
    }
    return;
  }
  if (node.type === "use_as_clause") {
    const pathNode = node.childForFieldName("path");
    const aliasNode = node.childForFieldName("alias");
    if (pathNode && aliasNode) {
      const segs = Str.split("::")(pathNode.text);
      const imported = unrawRustIdent(segs[segs.length - 1] ?? "");
      const spec = Arr.join([...prefix, ...segs.slice(0, -1)], "::");
      const local = unrawRustIdent(aliasNode.text);
      if (spec !== "") importSpecifiers.push(spec);
      imports.push({
        local,
        imported,
        specifier: spec,
        isNamespace: false,
      });
    }
    return;
  }
  if (node.type === "scoped_use_list") {
    const pathNode = node.childForFieldName("path");
    const listNode = node.childForFieldName("list");
    const nextPrefix = pathNode
      ? [...prefix, ...Str.split("::")(pathNode.text)]
      : prefix;
    if (listNode) {
      for (const child of listNode.namedChildren) {
        extractRustUseBindings(
          child,
          nextPrefix,
          imports,
          importSpecifiers,
          dynamics
        );
      }
    }
    return;
  }
  if (node.type === "use_wildcard") {
    const spec = Arr.join(prefix, "::");
    if (spec !== "") importSpecifiers.push(spec);
    dynamics.push(`wildcard use ${spec}`);
    return;
  }
  if (node.type === "identifier") {
    const name = unrawRustIdent(node.text);
    const spec = Arr.join(prefix, "::");
    if (spec !== "") {
      importSpecifiers.push(spec);
      imports.push({
        local: name,
        imported: name,
        specifier: spec,
        isNamespace: false,
      });
    }
  }
};

const collectRustPatternIdents = (node: RustNode, out: Set<string>): void => {
  if (node.type === "identifier") {
    out.add(unrawRustIdent(node.text));
    return;
  }
  if (
    node.type === "parameter" ||
    node.type === "typed_identifier" ||
    node.type === "let_declaration"
  ) {
    const pat = node.childForFieldName("pattern");
    if (pat) collectRustPatternIdents(pat, out);
    return;
  }
  for (const child of node.namedChildren) {
    collectRustPatternIdents(child, out);
  }
};

const collectRustRefs = (
  node: RustNode,
  scope: ReadonlySet<string>,
  refs: Set<string>,
  dynamics: Set<string>,
  macroDefs: ReadonlySet<string>,
  importedNames: ReadonlySet<string>
): void => {
  if (node.type === "line_comment" || node.type === "block_comment") return;

  if (node.type === "macro_invocation") {
    const macroNode = node.childForFieldName("macro");
    const rawName = macroNode ? unrawRustIdent(macroNode.text) : "";
    const lastSeg = Str.split("::")(rawName).at(-1) ?? rawName;
    if (RUST_DYNAMIC_MACROS.has(lastSeg)) {
      dynamics.add(`dynamic macro ${lastSeg}!`);
    } else if (macroDefs.has(lastSeg) || importedNames.has(lastSeg)) {
      refs.add(lastSeg);
    } else if (rawName !== "") {
      dynamics.add(`unresolved macro ${rawName}!`);
    }
    const tokenTree = node.childForFieldName("arguments");
    if (tokenTree) {
      for (const child of tokenTree.namedChildren) {
        if (child.type === "identifier") {
          const name = unrawRustIdent(child.text);
          if (!scope.has(name)) refs.add(name);
        } else {
          collectRustRefs(
            child,
            scope,
            refs,
            dynamics,
            macroDefs,
            importedNames
          );
        }
      }
    }
    return;
  }

  if (node.type === "attribute_item" || node.type === "inner_attribute_item") {
    const text = node.text;
    if (/^#!?\[\s*cfg\s*\(/u.test(text)) {
      dynamics.add(`conditional attribute ${text}`);
    } else if (/^#!?\[\s*include/u.test(text)) {
      dynamics.add(`include attribute ${text}`);
    }
    return;
  }

  if (node.type === "function_item") {
    const nextScope = new Set(scope);
    const params = node.childForFieldName("parameters");
    const typeParams = node.childForFieldName("type_parameters");
    if (typeParams) {
      for (const tp of typeParams.namedChildren) {
        if (tp.type === "type_identifier") nextScope.add(tp.text);
        else {
          const nm = tp.childForFieldName("name");
          if (nm) nextScope.add(unrawRustIdent(nm.text));
        }
      }
    }
    if (params) {
      for (const param of params.namedChildren) {
        const ty = param.childForFieldName("type");
        if (ty) {
          collectRustRefs(
            ty,
            nextScope,
            refs,
            dynamics,
            macroDefs,
            importedNames
          );
        }
        collectRustPatternIdents(param, nextScope);
      }
    }
    const ret = node.childForFieldName("return_type");
    if (ret) {
      collectRustRefs(ret, nextScope, refs, dynamics, macroDefs, importedNames);
    }
    const body = node.childForFieldName("body");
    if (body) {
      collectRustRefs(
        body,
        nextScope,
        refs,
        dynamics,
        macroDefs,
        importedNames
      );
    }
    return;
  }

  if (node.type === "block") {
    const nextScope = new Set(scope);
    for (const child of node.namedChildren) {
      if (child.type === "let_declaration") {
        const val = child.childForFieldName("value");
        const ty = child.childForFieldName("type");
        if (ty) {
          collectRustRefs(
            ty,
            nextScope,
            refs,
            dynamics,
            macroDefs,
            importedNames
          );
        }
        if (val) {
          collectRustRefs(
            val,
            nextScope,
            refs,
            dynamics,
            macroDefs,
            importedNames
          );
        }
        collectRustPatternIdents(child, nextScope);
      } else {
        collectRustRefs(
          child,
          nextScope,
          refs,
          dynamics,
          macroDefs,
          importedNames
        );
      }
    }
    return;
  }

  if (node.type === "closure_expression") {
    const nextScope = new Set(scope);
    const params = node.childForFieldName("parameters");
    if (params) collectRustPatternIdents(params, nextScope);
    const body = node.childForFieldName("body");
    if (body) {
      collectRustRefs(
        body,
        nextScope,
        refs,
        dynamics,
        macroDefs,
        importedNames
      );
    }
    return;
  }

  if (node.type === "field_expression") {
    const value = node.childForFieldName("value");
    if (value) {
      collectRustRefs(value, scope, refs, dynamics, macroDefs, importedNames);
    }
    return;
  }

  if (
    node.type === "scoped_identifier" ||
    node.type === "scoped_type_identifier"
  ) {
    const segs = Str.split("::")(node.text);
    const last = unrawRustIdent(segs[segs.length - 1] ?? "");
    if (last !== "" && !RUST_BUILTIN_TYPES.has(last)) refs.add(last);
    return;
  }

  if (node.type === "identifier" || node.type === "type_identifier") {
    const name = unrawRustIdent(node.text);
    if (name !== "" && !scope.has(name) && !RUST_BUILTIN_TYPES.has(name)) {
      refs.add(name);
    }
    return;
  }

  for (const child of node.namedChildren) {
    collectRustRefs(child, scope, refs, dynamics, macroDefs, importedNames);
  }
};

const parseRustFile = (file: SourceFileSnapshot): ParsedFile => {
  const fileDigest = sha256Digest(file.content);
  const attempt = Result.try({
    try: () =>
      withRustTree({
        src: file.content,
        fn: (tree) => {
          if (tree.rootNode.hasError) {
            return { error: "failed to parse Rust source" };
          }
          const imports: Array<ImportBinding> = [];
          const importSpecifiers: Array<string> = [];
          const fileDynamics: Array<string> = [];
          const rawItems: Array<{
            readonly name: string;
            readonly kind: SymbolKind;
            readonly node: RustNode;
            readonly exported: boolean;
            readonly leadingAttrs: ReadonlyArray<string>;
          }> = [];
          const implsByType = new Map<string, Array<RustNode>>();
          const macroDefs = new Set<string>();
          const children = tree.rootNode.namedChildren;
          let pendingAttrs: Array<RustNode> = [];

          for (const child of children) {
            if (
              child.type === "line_comment" ||
              child.type === "block_comment"
            ) {
              continue;
            }
            if (child.type === "attribute_item") {
              pendingAttrs.push(child);
              if (/^#\[\s*cfg\s*\(/u.test(child.text)) {
                fileDynamics.push(`conditional attribute ${child.text}`);
              }
              continue;
            }
            if (child.type === "inner_attribute_item") {
              if (/^#!\[\s*cfg\s*\(/u.test(child.text)) {
                fileDynamics.push(`conditional attribute ${child.text}`);
              }
              continue;
            }
            const attrs = pendingAttrs;
            pendingAttrs = [];
            if (child.type === "use_declaration") {
              const arg = child.childForFieldName("argument");
              if (arg) {
                extractRustUseBindings(
                  arg,
                  [],
                  imports,
                  importSpecifiers,
                  fileDynamics
                );
              }
              continue;
            }
            if (child.type === "mod_item") {
              const nameNode = child.childForFieldName("name");
              const body = child.childForFieldName("body");
              if (nameNode && !body) {
                importSpecifiers.push(unrawRustIdent(nameNode.text));
              } else if (nameNode && body) {
                rawItems.push({
                  name: unrawRustIdent(nameNode.text),
                  kind: "declaration",
                  node: child,
                  exported: Str.startsWith("pub")(child.text),
                  leadingAttrs: Arr.map(attrs, serializeRustNode),
                });
              }
              continue;
            }
            if (child.type === "impl_item") {
              const typeNode = child.childForFieldName("type");
              const typeName = typeNode
                ? unrawRustIdent(Str.split("<")(typeNode.text)[0])
                : "";
              const cleaned = Str.trim(typeName);
              if (cleaned !== "") {
                const list = implsByType.get(cleaned) ?? [];
                list.push(child);
                implsByType.set(cleaned, list);
              }
              continue;
            }
            const kind = RUST_ITEM_KINDS.get(child.type);
            if (kind === undefined) {
              if (child.type === "macro_invocation") {
                fileDynamics.push(`top-level macro ${child.text}`);
              }
              continue;
            }
            const nameNode = child.childForFieldName("name");
            if (!nameNode) continue;
            const name = unrawRustIdent(nameNode.text);
            if (kind === "macro") macroDefs.add(name);
            rawItems.push({
              name,
              kind,
              node: child,
              exported: Str.startsWith("pub")(child.text),
              leadingAttrs: Arr.map(attrs, serializeRustNode),
            });
          }

          const importedNames = new Set(Arr.map(imports, (i) => i.local));
          const symbols: Array<ParsedSymbol> = [];
          for (const item of rawItems) {
            const refs = new Set<string>();
            const dynamics = new Set<string>();
            collectRustRefs(
              item.node,
              new Set([item.name]),
              refs,
              dynamics,
              macroDefs,
              importedNames
            );
            const extraParts: Array<string> = [...item.leadingAttrs];
            const attachedImpls = implsByType.get(item.name) ?? [];
            for (const implNode of attachedImpls) {
              extraParts.push(serializeRustNode(implNode));
              collectRustRefs(
                implNode,
                new Set([item.name]),
                refs,
                dynamics,
                macroDefs,
                importedNames
              );
            }
            refs.delete(item.name);
            const ownDigest = hashList("rs-sym/1", [
              item.kind,
              item.name,
              serializeRustNode(item.node),
              ...Arr.filter(extraParts, (part) => part !== ""),
            ]);
            symbols.push({
              name: item.name,
              kind: item.kind,
              language: "rust",
              file: file.path,
              ownDigest,
              refs: sortStrings([...refs]),
              dynamicReasons: sortStrings([...dynamics]),
              exported: item.exported,
            });
          }

          return {
            imports,
            importSpecifiers: sortStrings(importSpecifiers),
            fileDynamics: sortStrings(fileDynamics),
            symbols,
          };
        },
      }),
    catch: (error: unknown) =>
      error instanceof Error ? error.message : String(error),
  });

  if (Result.isFailure(attempt)) {
    return {
      path: file.path,
      language: "rust",
      fileDigest,
      symbols: [],
      imports: [],
      reexports: [],
      exportAllSpecifiers: [],
      importSpecifiers: [],
      dynamicReasons: [],
      parseError: attempt.failure,
    };
  }
  const value = attempt.success;
  if ("error" in value) {
    return {
      path: file.path,
      language: "rust",
      fileDigest,
      symbols: [],
      imports: [],
      reexports: [],
      exportAllSpecifiers: [],
      importSpecifiers: [],
      dynamicReasons: [],
      parseError: value.error,
    };
  }
  return {
    path: file.path,
    language: "rust",
    fileDigest,
    symbols: value.symbols,
    imports: value.imports,
    reexports: [],
    exportAllSpecifiers: [],
    importSpecifiers: value.importSpecifiers,
    dynamicReasons: value.fileDynamics,
    parseError: undefined,
  };
};

const leanModuleFromPath = (filePath: string): string => {
  const withoutExt = Str.replace(/\.lean$/iu, "")(filePath);
  const parts = Str.split("/")(withoutExt);
  return Arr.join(parts, ".");
};

const parseLeanFile = (file: SourceFileSnapshot): ParsedFile => {
  const fileDigest = sha256Digest(file.content);
  const scanned = scanLeanTokens(file.content);
  if (!scanned.closed) {
    return {
      path: file.path,
      language: "lean",
      fileDigest,
      symbols: [],
      imports: [],
      reexports: [],
      exportAllSpecifiers: [],
      importSpecifiers: [],
      dynamicReasons: [],
      parseError: `unclosed comment or string at line ${String(scanned.unclosedLine ?? 1)}`,
    };
  }
  const importSpecifiers = sortStrings(parseImports(file.content));
  const tokens = scanned.tokens;
  const fileDynamics: Array<string> = [];
  const scopes: Array<{
    readonly kind: "namespace" | "section";
    parts: Array<string>;
  }> = [];
  const currentNamespace = (): ReadonlyArray<string> =>
    Arr.flatMap(scopes, (scope) =>
      scope.kind === "namespace" ? scope.parts : []
    );
  const popScope = (endParts: ReadonlyArray<string>): void => {
    if (endParts.length === 0) {
      scopes.pop();
      return;
    }
    let remaining = endParts.length;
    while (remaining > 0 && scopes.length > 0) {
      const top = scopes[scopes.length - 1];
      if (top === undefined) break;
      if (top.parts.length === 0) {
        scopes.pop();
        continue;
      }
      const matchLen = Math.min(remaining, top.parts.length);
      let matched = true;
      for (let k = 0; k < matchLen; k += 1) {
        if (
          top.parts[top.parts.length - 1 - k] !== endParts[remaining - 1 - k]
        ) {
          matched = false;
          break;
        }
      }
      if (!matched) break;
      top.parts = top.parts.slice(0, top.parts.length - matchLen);
      remaining -= matchLen;
      if (top.parts.length === 0) scopes.pop();
    }
  };

  interface RawLeanDecl {
    readonly name: string;
    readonly kind: SymbolKind;
    readonly tokens: Array<LeanToken>;
    readonly exported: boolean;
  }

  const rawDecls: Array<RawLeanDecl> = [];
  let current: RawLeanDecl | undefined;

  const flush = (): void => {
    if (current !== undefined) {
      rawDecls.push(current);
      current = undefined;
    }
  };

  let i = 0;
  while (i < tokens.length) {
    const tok = tokens[i];
    if (tok === undefined) break;
    if (tok.lineStart && tok.depth === 0) {
      let j = i;
      let isPrivate = false;
      while (j < tokens.length) {
        const t = tokens[j];
        if (t === undefined) break;
        if (t.text === "@" && tokens[j + 1]?.text === "[") {
          fileDynamics.push("Lean attribute command");
          let d = 0;
          j += 1;
          while (j < tokens.length) {
            const inner = tokens[j];
            if (inner === undefined) break;
            if (inner.text === "[") d += 1;
            else if (inner.text === "]") {
              d -= 1;
              if (d === 0) {
                j += 1;
                break;
              }
            }
            j += 1;
          }
          continue;
        }
        if (t.kind === "id" && LEAN_MODIFIERS.has(t.text)) {
          if (t.text === "private") isPrivate = true;
          j += 1;
          continue;
        }
        break;
      }
      const head = tokens[j];
      if (head !== undefined && head.kind === "id") {
        if (LEAN_DYNAMIC_KEYWORDS.has(head.text)) {
          flush();
          fileDynamics.push(`Lean meta construct ${head.text}`);
          i = j + 1;
          continue;
        }
        if (head.text === "namespace") {
          flush();
          const nameTok = tokens[j + 1];
          if (nameTok !== undefined && nameTok.kind === "id") {
            scopes.push({
              kind: "namespace",
              parts: [...Str.split(".")(nameTok.text)],
            });
            i = j + 2;
            continue;
          }
        }
        if (head.text === "section") {
          flush();
          const nameTok = tokens[j + 1];
          if (
            nameTok !== undefined &&
            nameTok.kind === "id" &&
            !nameTok.lineStart
          ) {
            scopes.push({
              kind: "section",
              parts: [...Str.split(".")(nameTok.text)],
            });
            i = j + 2;
            continue;
          }
          scopes.push({ kind: "section", parts: [] });
          i = j + 1;
          continue;
        }
        if (head.text === "end") {
          flush();
          const nameTok = tokens[j + 1];
          if (
            nameTok !== undefined &&
            nameTok.kind === "id" &&
            !nameTok.lineStart
          ) {
            popScope(Str.split(".")(nameTok.text));
            i = j + 2;
            continue;
          }
          popScope([]);
          i = j + 1;
          continue;
        }
        if (head.text === "open") {
          flush();
          fileDynamics.push("Lean open namespace");
          i = j + 1;
          continue;
        }
        const declKind = LEAN_DECL_KINDS.get(head.text);
        if (declKind !== undefined) {
          flush();
          const nameTok = tokens[j + 1];
          if (nameTok !== undefined && nameTok.kind === "id") {
            const ns = currentNamespace();
            const qualified =
              ns.length === 0
                ? nameTok.text
                : `${Arr.join(ns, ".")}.${nameTok.text}`;
            current = {
              name: qualified,
              kind: declKind,
              tokens: tokens.slice(i, j + 2),
              exported: !isPrivate,
            };
            i = j + 2;
            continue;
          }
        }
      }
    }
    if (current !== undefined) {
      current.tokens.push(tok);
    }
    i += 1;
  }
  flush();

  const symbols: Array<ParsedSymbol> = [];
  for (const decl of rawDecls) {
    const refs = new Set<string>();
    const dynamics = new Set<string>();
    const tokSig: Array<string> = [];
    for (const tok of decl.tokens) {
      tokSig.push(`${tok.kind}:${tok.text}`);
      if (tok.kind === "id") {
        if (tok.text === "by_elab") dynamics.add("Lean by_elab");
        if (
          tok.text !== decl.name &&
          !LEAN_IGNORED_WORDS.has(tok.text) &&
          !LEAN_DECL_KINDS.has(tok.text)
        ) {
          refs.add(tok.text);
        }
      }
    }
    const ownDigest = hashList("lean-sym/1", [decl.kind, decl.name, ...tokSig]);
    symbols.push({
      name: decl.name,
      kind: decl.kind,
      language: "lean",
      file: file.path,
      ownDigest,
      refs: sortStrings([...refs]),
      dynamicReasons: sortStrings([...dynamics]),
      exported: decl.exported,
    });
  }

  return {
    path: file.path,
    language: "lean",
    fileDigest,
    symbols,
    imports: [],
    reexports: [],
    exportAllSpecifiers: [],
    importSpecifiers,
    dynamicReasons: sortStrings(fileDynamics),
    parseError: undefined,
    extraModNames: [leanModuleFromPath(file.path)],
  };
};

const parseFile = (file: SourceFileSnapshot): ParsedFile => {
  const language = detectSourceLanguage({
    filePath: file.path,
    ...(file.language === undefined ? {} : { override: file.language }),
  });
  switch (language) {
    case "typescript":
      return parseTypeScriptFile(file);
    case "rust":
      return parseRustFile(file);
    case "lean":
      return parseLeanFile(file);
    case "other":
      return {
        path: file.path,
        language: "other",
        fileDigest: sha256Digest(file.content),
        symbols: [
          {
            name: file.path,
            kind: "file",
            language: "other",
            file: file.path,
            ownDigest: sha256Digest(file.content),
            refs: [],
            dynamicReasons: [],
            exported: true,
          },
        ],
        imports: [],
        reexports: [],
        exportAllSpecifiers: [],
        importSpecifiers: [],
        dynamicReasons: [],
        parseError: undefined,
      };
  }
};

const buildIndex = (
  snapshots: ReadonlyArray<SourceFileSnapshot>,
  graph: ImportGraphSnapshot
): FileIndex => {
  const files = new Map<string, ParsedFile>();
  const allSymbolsByName = new Map<string, Array<ParsedSymbol>>();
  const symbolsByFileName = new Map<string, Array<ParsedSymbol>>();
  const leanModuleToFile = new Map<string, Array<string>>();

  for (const snap of snapshots) {
    const parsed = parseFile(snap);
    files.set(snap.path, parsed);
    for (const sym of parsed.symbols) {
      const globalList = allSymbolsByName.get(sym.name) ?? [];
      globalList.push(sym);
      allSymbolsByName.set(sym.name, globalList);
      const localKey = symFileKey(snap.path, sym.name);
      const localList = symbolsByFileName.get(localKey) ?? [];
      localList.push(sym);
      symbolsByFileName.set(localKey, localList);
    }
    if (parsed.extraModNames !== undefined) {
      for (const modName of parsed.extraModNames) {
        const list = leanModuleToFile.get(modName) ?? [];
        list.push(snap.path);
        leanModuleToFile.set(modName, list);
      }
    }
  }

  const edgesByFrom = new Map<string, Array<ImportEdge>>();
  const edgesByFromSpec = new Map<string, Array<string | null>>();
  for (const edge of graph.edges) {
    const list = edgesByFrom.get(edge.from) ?? [];
    list.push(edge);
    edgesByFrom.set(edge.from, list);
    const ek = edgeKey(edge.from, edge.specifier);
    const targets = edgesByFromSpec.get(ek) ?? [];
    targets.push(edge.resolved);
    edgesByFromSpec.set(ek, targets);
  }

  return {
    files,
    edgesByFrom,
    edgesByFromSpec,
    allSymbolsByName,
    symbolsByFileName,
    leanModuleToFile,
    complete: graph.complete,
  };
};

type ResolveOutcome =
  | { readonly _tag: "found"; readonly symbol: ParsedSymbol }
  | { readonly _tag: "missing" }
  | { readonly _tag: "ambiguous"; readonly message: string }
  | { readonly _tag: "unresolved"; readonly message: string };

const resolveExportInFile = (
  index: FileIndex,
  filePath: string,
  name: string,
  visited: Set<string>
): ResolveOutcome => {
  const visitKey = `${filePath}#${name}`;
  if (visited.has(visitKey)) return { _tag: "missing" };
  visited.add(visitKey);
  const file = index.files.get(filePath);
  if (file === undefined) {
    return {
      _tag: "unresolved",
      message: `Imported file not in snapshot: ${filePath}`,
    };
  }
  const direct = index.symbolsByFileName.get(symFileKey(filePath, name)) ?? [];
  if (direct.length > 1) {
    return {
      _tag: "ambiguous",
      message: `Symbol ${name} is defined multiple times in ${filePath}`,
    };
  }
  if (direct.length === 1 && direct[0] !== undefined) {
    return { _tag: "found", symbol: direct[0] };
  }
  const reexport = Arr.findFirst(file.reexports, (r) => r.exported === name);
  if (reexport._tag === "Some") {
    const targets =
      index.edgesByFromSpec.get(edgeKey(filePath, reexport.value.specifier)) ??
      [];
    const resolved = Arr.filter(targets, (t): t is string => t !== null);
    if (targets.length === 0 || resolved.length === 0) {
      return {
        _tag: "unresolved",
        message: `Unresolved re-export ${reexport.value.specifier} in ${filePath}`,
      };
    }
    if (resolved.length > 1) {
      return {
        _tag: "ambiguous",
        message: `Ambiguous re-export ${reexport.value.specifier} in ${filePath}`,
      };
    }
    return resolveExportInFile(
      index,
      resolved[0] ?? "",
      reexport.value.local,
      visited
    );
  }
  const matches: Array<ParsedSymbol> = [];
  for (const spec of file.exportAllSpecifiers) {
    const targets = index.edgesByFromSpec.get(edgeKey(filePath, spec)) ?? [];
    const resolved = Arr.filter(targets, (t): t is string => t !== null);
    if (targets.length === 0 || resolved.length === 0) {
      return {
        _tag: "unresolved",
        message: `Unresolved export-all ${spec} in ${filePath}`,
      };
    }
    for (const target of resolved) {
      const inner = resolveExportInFile(index, target, name, visited);
      if (inner._tag === "found") matches.push(inner.symbol);
      else if (inner._tag === "ambiguous" || inner._tag === "unresolved") {
        return inner;
      }
    }
  }
  if (matches.length > 1) {
    return {
      _tag: "ambiguous",
      message: `Symbol ${name} is exported from multiple star re-exports in ${filePath}`,
    };
  }
  if (matches.length === 1 && matches[0] !== undefined) {
    return { _tag: "found", symbol: matches[0] };
  }
  return { _tag: "missing" };
};

const resolveReference = (
  index: FileIndex,
  fromFile: ParsedFile,
  refName: string
): ResolveOutcome => {
  const local =
    index.symbolsByFileName.get(symFileKey(fromFile.path, refName)) ?? [];
  if (local.length > 1) {
    return {
      _tag: "ambiguous",
      message: `Symbol ${refName} is defined multiple times in ${fromFile.path}`,
    };
  }
  if (local.length === 1 && local[0] !== undefined) {
    return { _tag: "found", symbol: local[0] };
  }

  if (fromFile.language === "lean") {
    const matches: Array<ParsedSymbol> = [];
    for (const spec of fromFile.importSpecifiers) {
      const edgeTargets =
        index.edgesByFromSpec.get(edgeKey(fromFile.path, spec)) ?? [];
      const fallbackTargets = index.leanModuleToFile.get(spec) ?? [];
      const resolved =
        edgeTargets.length > 0
          ? Arr.filter(edgeTargets, (t): t is string => t !== null)
          : fallbackTargets;
      if (resolved.length === 0) {
        return {
          _tag: "unresolved",
          message: `Unresolved Lean import ${spec} in ${fromFile.path}`,
        };
      }
      for (const target of resolved) {
        const res = resolveExportInFile(index, target, refName, new Set());
        if (res._tag === "found") matches.push(res.symbol);
        else if (res._tag === "ambiguous" || res._tag === "unresolved") {
          return res;
        }
      }
    }
    if (matches.length > 1) {
      return {
        _tag: "ambiguous",
        message: `Lean symbol ${refName} found in multiple imported modules`,
      };
    }
    if (matches.length === 1 && matches[0] !== undefined) {
      return { _tag: "found", symbol: matches[0] };
    }
    return { _tag: "missing" };
  }

  const matchingImports = Arr.filter(
    fromFile.imports,
    (imp) => imp.local === refName
  );
  if (matchingImports.length > 1) {
    return {
      _tag: "ambiguous",
      message: `Imported name ${refName} is declared multiple times in ${fromFile.path}`,
    };
  }
  if (matchingImports.length === 1 && matchingImports[0] !== undefined) {
    const imp = matchingImports[0];
    const targets =
      index.edgesByFromSpec.get(edgeKey(fromFile.path, imp.specifier)) ?? [];
    const resolved = Arr.filter(targets, (t): t is string => t !== null);
    if (targets.length === 0 || resolved.length === 0) {
      return {
        _tag: "unresolved",
        message: `Unresolved import ${imp.specifier} for ${refName} in ${fromFile.path}`,
      };
    }
    if (resolved.length > 1) {
      return {
        _tag: "ambiguous",
        message: `Ambiguous import ${imp.specifier} in ${fromFile.path}`,
      };
    }
    const targetFile = resolved[0] ?? "";
    const out = resolveExportInFile(index, targetFile, imp.imported, new Set());
    if (out._tag === "missing") {
      return {
        _tag: "unresolved",
        message: `Symbol ${imp.imported} not found in imported file ${targetFile}`,
      };
    }
    return out;
  }

  return { _tag: "missing" };
};

const findBoundSymbol = (
  index: FileIndex,
  binding: SeamSymbolBinding
): ResolveOutcome => {
  if (binding.language === "other") {
    const targetFile = binding.hintFile ?? binding.name;
    const file = index.files.get(targetFile);
    const first = file?.symbols[0];
    if (file === undefined || first === undefined) {
      return { _tag: "missing" };
    }
    return { _tag: "found", symbol: first };
  }
  const matches = index.allSymbolsByName.get(binding.name) ?? [];
  if (matches.length === 0) return { _tag: "missing" };
  if (matches.length > 1) {
    return {
      _tag: "ambiguous",
      message: `Symbol ${binding.name} exists ${String(matches.length)} times across snapshot`,
    };
  }
  const sym = matches[0];
  if (sym === undefined) return { _tag: "missing" };
  if (binding.kind !== undefined && sym.kind !== binding.kind) {
    return { _tag: "missing" };
  }
  return { _tag: "found", symbol: sym };
};

const checkFileImports = (
  index: FileIndex,
  file: ParsedFile
): string | undefined => {
  const edges = index.edgesByFrom.get(file.path) ?? [];
  for (const edge of edges) {
    if (edge.resolved === null) {
      return `Unresolved import ${edge.specifier} in ${file.path}`;
    }
    if (!index.files.has(edge.resolved)) {
      return `Imported file ${edge.resolved} is missing from snapshot (from ${file.path})`;
    }
  }
  for (const spec of file.importSpecifiers) {
    const targets = index.edgesByFromSpec.get(edgeKey(file.path, spec)) ?? [];
    if (targets.length === 0) {
      if (file.language === "lean") {
        const modFiles = index.leanModuleToFile.get(spec) ?? [];
        if (modFiles.length === 0) {
          return `Unresolved Lean import ${spec} in ${file.path}`;
        }
        continue;
      }
      return `Unresolved import ${spec} in ${file.path}`;
    }
    for (const target of targets) {
      if (target === null) {
        return `Unresolved import ${spec} in ${file.path}`;
      }
      if (!index.files.has(target)) {
        return `Imported file ${target} is missing from snapshot (from ${file.path})`;
      }
    }
  }
  return undefined;
};

const computeClosure = (
  index: FileIndex,
  root: ParsedSymbol,
  seamId: string
): ClosureResult => {
  const visited = new Map<
    string,
    {
      readonly sym: ParsedSymbol;
      readonly deps: Array<string>;
      readonly parentPath: ReadonlyArray<string>;
    }
  >();
  const reachableFiles = new Set<string>();
  const orderKeys: Array<string> = [];

  const stack: Array<{
    readonly sym: ParsedSymbol;
    readonly path: ReadonlyArray<string>;
  }> = [{ sym: root, path: [seamId, root.name] }];

  while (stack.length > 0) {
    const item = stack.pop();
    if (item === undefined) break;
    const { sym, path: curPath } = item;
    const key = symFileKey(sym.file, sym.name);
    if (visited.has(key)) continue;

    if (sym.language === "other") {
      return {
        ok: false,
        reason: "unsupported-language",
        message: `Unsupported language for ${sym.file}`,
        path: curPath,
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }

    const file = index.files.get(sym.file);
    if (file === undefined) {
      return {
        ok: false,
        reason: "symbol-missing",
        message: `File ${sym.file} missing for symbol ${sym.name}`,
        path: curPath,
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }
    reachableFiles.add(sym.file);

    if (file.parseError !== undefined) {
      return {
        ok: false,
        reason: "parse-error",
        message: `Parse error in ${sym.file}: ${file.parseError}`,
        path: [...curPath, sym.file],
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }

    if (file.dynamicReasons.length > 0) {
      return {
        ok: false,
        reason: "dynamic-construct",
        message: `Dynamic construct in ${sym.file}: ${file.dynamicReasons[0]}`,
        path: [...curPath, sym.file],
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }

    if (sym.dynamicReasons.length > 0) {
      return {
        ok: false,
        reason: "dynamic-construct",
        message: `Dynamic construct in ${sym.name}: ${sym.dynamicReasons[0]}`,
        path: curPath,
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }

    const importProblem = checkFileImports(index, file);
    if (importProblem !== undefined) {
      return {
        ok: false,
        reason: "unresolved-import",
        message: importProblem,
        path: [...curPath, sym.file],
        reachableFiles,
        symbolDigests: new Map(),
        symbolOrder: [],
      };
    }

    const deps: Array<string> = [];
    visited.set(key, { sym, deps, parentPath: curPath });
    orderKeys.push(key);

    for (const refName of sym.refs) {
      const resolved = resolveReference(index, file, refName);
      if (resolved._tag === "ambiguous") {
        return {
          ok: false,
          reason: "symbol-ambiguous",
          message: resolved.message,
          path: [...curPath, refName],
          reachableFiles,
          symbolDigests: new Map(),
          symbolOrder: [],
        };
      }
      if (resolved._tag === "unresolved") {
        return {
          ok: false,
          reason: "unresolved-import",
          message: resolved.message,
          path: [...curPath, refName],
          reachableFiles,
          symbolDigests: new Map(),
          symbolOrder: [],
        };
      }
      if (resolved._tag === "found") {
        const depKey = symFileKey(resolved.symbol.file, resolved.symbol.name);
        deps.push(depKey);
        if (!visited.has(depKey)) {
          stack.push({
            sym: resolved.symbol,
            path: [...curPath, resolved.symbol.name],
          });
        }
      }
    }
  }

  const keyToNodeId = new Map<string, number>();
  for (let i = 0; i < orderKeys.length; i += 1) {
    keyToNodeId.set(orderKeys[i] ?? "", i);
  }

  const nodeParts: Array<string> = [];
  const symbolDigests = new Map<string, Sha256Digest>();
  const symbolOrder: Array<{
    readonly key: string;
    readonly sym: ParsedSymbol;
    readonly deps: ReadonlyArray<string>;
  }> = [];

  for (const key of orderKeys) {
    const entry = visited.get(key);
    if (entry === undefined) continue;
    const nodeId = keyToNodeId.get(key) ?? 0;
    const depIds = Arr.sort(
      Arr.map(entry.deps, (d) => keyToNodeId.get(d) ?? -1),
      Order.Number
    );
    const sig = hashList("sym-node/1", [
      String(nodeId),
      entry.sym.name,
      entry.sym.kind,
      entry.sym.language,
      entry.sym.ownDigest,
      Arr.join(Arr.map(depIds, String), ","),
    ]);
    nodeParts.push(sig);
    symbolDigests.set(entry.sym.name, entry.sym.ownDigest);
    symbolOrder.push({
      key,
      sym: entry.sym,
      deps: entry.deps,
    });
  }

  return {
    ok: true,
    path: [seamId, root.name],
    digest: hashList("sym-closure/1", nodeParts),
    reachableFiles,
    symbolDigests,
    symbolOrder,
  };
};

const flattenEnv = (
  env: BuildEnvironment | undefined
): ReadonlyMap<string, string> => {
  const out = new Map<string, string>();
  if (env === undefined) return out;
  for (const [k, v] of Rec.toEntries(env.featureFlags ?? {})) {
    out.set(`feature:${k}`, v);
  }
  for (const [k, v] of Rec.toEntries(env.buildSettings ?? {})) {
    out.set(`setting:${k}`, v);
  }
  for (const [k, v] of Rec.toEntries(env.toolVersions ?? {})) {
    out.set(`tool:${k}`, v);
  }
  return out;
};

const findChangedEnvKey = (
  beforeEnv: ReadonlyMap<string, string>,
  afterEnv: ReadonlyMap<string, string>,
  buildDeps: ReadonlyArray<string> | undefined
): string | undefined => {
  const keys =
    buildDeps !== undefined
      ? sortStrings(buildDeps)
      : sortStrings([...beforeEnv.keys(), ...afterEnv.keys()]);
  for (const key of keys) {
    const b = beforeEnv.get(key);
    const a = afterEnv.get(key);
    if (b !== a) return key;
  }
  return undefined;
};

const findFirstDiffPath = (
  seamId: string,
  rootName: string,
  before: ClosureResult,
  after: ClosureResult
): {
  readonly reason: SeamReasonCode;
  readonly path: ReadonlyArray<string>;
  readonly message: string;
} => {
  const beforeByName = new Map(
    Arr.map(before.symbolOrder, (entry) => [entry.sym.name, entry])
  );
  const afterByName = new Map(
    Arr.map(after.symbolOrder, (entry) => [entry.sym.name, entry])
  );
  const rootBefore = beforeByName.get(rootName);
  const rootAfter = afterByName.get(rootName);
  if (
    rootBefore !== undefined &&
    rootAfter !== undefined &&
    rootBefore.sym.ownDigest !== rootAfter.sym.ownDigest
  ) {
    return {
      reason: "symbol-changed",
      path: [seamId, rootName],
      message: `Symbol ${rootName} content changed`,
    };
  }
  for (const entry of before.symbolOrder) {
    if (entry.sym.name === rootName) continue;
    const afterEntry = afterByName.get(entry.sym.name);
    if (afterEntry === undefined) {
      return {
        reason: "dependency-changed",
        path: [seamId, rootName, entry.sym.name],
        message: `Dependency ${entry.sym.name} was removed or unlinked from ${rootName}`,
      };
    }
    if (entry.sym.ownDigest !== afterEntry.sym.ownDigest) {
      return {
        reason: "dependency-changed",
        path: [seamId, rootName, entry.sym.name],
        message: `Dependency ${entry.sym.name} changed`,
      };
    }
  }
  for (const entry of after.symbolOrder) {
    if (!beforeByName.has(entry.sym.name)) {
      return {
        reason: "dependency-changed",
        path: [seamId, rootName, entry.sym.name],
        message: `Dependency ${entry.sym.name} was added to ${rootName}`,
      };
    }
  }
  return {
    reason: "dependency-changed",
    path: [seamId, rootName],
    message: `Dependency structure of ${rootName} changed`,
  };
};

const didPlaceOrFileBytesChange = (
  beforeIndex: FileIndex,
  afterIndex: FileIndex,
  beforeClosure: ClosureResult,
  afterClosure: ClosureResult
): boolean => {
  const beforeFiles = sortStrings([...beforeClosure.reachableFiles]);
  const afterFiles = sortStrings([...afterClosure.reachableFiles]);
  if (beforeFiles.length !== afterFiles.length) return true;
  for (let i = 0; i < beforeFiles.length; i += 1) {
    if (beforeFiles[i] !== afterFiles[i]) return true;
    const bf = beforeIndex.files.get(beforeFiles[i] ?? "");
    const af = afterIndex.files.get(afterFiles[i] ?? "");
    if (
      bf === undefined ||
      af === undefined ||
      bf.fileDigest !== af.fileDigest
    ) {
      return true;
    }
  }
  return false;
};

const evaluateSeam = (
  seam: SeamDefinition,
  beforeIndex: FileIndex,
  afterIndex: FileIndex,
  beforeEnv: ReadonlyMap<string, string>,
  afterEnv: ReadonlyMap<string, string>
): SeamEvaluation => {
  if (!beforeIndex.complete || !afterIndex.complete) {
    return {
      seamId: seam.id,
      affected: true,
      refusal: true,
      reason: "graph-incomplete",
      message: "Import graph is incomplete",
      path: [seam.id],
    };
  }

  const envChange = findChangedEnvKey(beforeEnv, afterEnv, seam.buildDeps);
  if (envChange !== undefined) {
    return {
      seamId: seam.id,
      affected: true,
      refusal: false,
      reason: "env-changed",
      message: `Build environment input changed: ${envChange}`,
      path: [seam.id, envChange],
    };
  }

  if (seam.symbols.length === 0 && (seam.files?.length ?? 0) === 0) {
    return {
      seamId: seam.id,
      affected: true,
      refusal: true,
      reason: "symbol-missing",
      message: `Seam ${seam.id} declares no bound symbols or files`,
      path: [seam.id],
    };
  }

  for (const filePath of seam.files ?? []) {
    const bf = beforeIndex.files.get(filePath);
    const af = afterIndex.files.get(filePath);
    if (bf === undefined && af === undefined) {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-missing",
        message: `Bound file ${filePath} is missing before and after`,
        path: [seam.id, filePath],
      };
    }
    if (
      bf === undefined ||
      af === undefined ||
      bf.fileDigest !== af.fileDigest
    ) {
      return {
        seamId: seam.id,
        affected: true,
        refusal: af === undefined,
        reason: af === undefined ? "symbol-deleted" : "file-changed",
        message:
          af === undefined
            ? `Bound file ${filePath} was deleted`
            : `Bound file ${filePath} changed`,
        path: [seam.id, filePath],
      };
    }
  }

  const beforeDigests: Array<string> = [];
  const afterDigests: Array<string> = [];
  let movedOrReformatted = false;

  const findParseError = (
    index: FileIndex,
    hintFile?: string
  ): string | undefined => {
    if (hintFile !== undefined) {
      const f = index.files.get(hintFile);
      if (f?.parseError !== undefined) return `${hintFile}: ${f.parseError}`;
    }
    for (const f of index.files.values()) {
      if (f.parseError !== undefined) return `${f.path}: ${f.parseError}`;
    }
    return undefined;
  };

  for (const binding of seam.symbols) {
    const beforeSym = findBoundSymbol(beforeIndex, binding);
    const afterSym = findBoundSymbol(afterIndex, binding);

    if (beforeSym._tag === "ambiguous") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-ambiguous",
        message: beforeSym.message,
        path: [seam.id, binding.name],
      };
    }
    if (afterSym._tag === "ambiguous") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-ambiguous",
        message: afterSym.message,
        path: [seam.id, binding.name],
      };
    }
    if (beforeSym._tag === "missing" || afterSym._tag === "missing") {
      const parseErr =
        findParseError(beforeIndex, binding.hintFile) ??
        findParseError(afterIndex, binding.hintFile);
      if (parseErr !== undefined) {
        return {
          seamId: seam.id,
          affected: true,
          refusal: true,
          reason: "parse-error",
          message: `Parse error prevents resolving ${binding.name}: ${parseErr}`,
          path: [seam.id, binding.name],
        };
      }
    }
    if (beforeSym._tag === "found" && afterSym._tag === "missing") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-deleted",
        message: `Bound symbol ${binding.name} was deleted`,
        path: [seam.id, binding.name],
      };
    }
    if (beforeSym._tag === "missing" && afterSym._tag === "missing") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-missing",
        message: `Bound symbol ${binding.name} is missing before and after`,
        path: [seam.id, binding.name],
      };
    }
    if (beforeSym._tag === "missing" && afterSym._tag === "found") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: false,
        reason: "symbol-changed",
        message: `Bound symbol ${binding.name} was added`,
        path: [seam.id, binding.name],
      };
    }
    if (beforeSym._tag !== "found" || afterSym._tag !== "found") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "symbol-missing",
        message: `Bound symbol ${binding.name} could not be resolved`,
        path: [seam.id, binding.name],
      };
    }

    const bLang = beforeSym.symbol.language;
    const aLang = afterSym.symbol.language;
    if (bLang === "other" || aLang === "other") {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "unsupported-language",
        message: `Language for ${binding.name} is not supported for symbol scoping`,
        path: [seam.id, binding.name, afterSym.symbol.file],
      };
    }

    const beforeClosure = computeClosure(
      beforeIndex,
      beforeSym.symbol,
      seam.id
    );
    if (!beforeClosure.ok) {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: beforeClosure.reason ?? "parse-error",
        message: beforeClosure.message ?? "Before closure failed",
        path: beforeClosure.path,
      };
    }
    const afterClosure = computeClosure(afterIndex, afterSym.symbol, seam.id);
    if (!afterClosure.ok) {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: afterClosure.reason ?? "parse-error",
        message: afterClosure.message ?? "After closure failed",
        path: afterClosure.path,
      };
    }

    const beforeDigest = beforeClosure.digest;
    const afterDigest = afterClosure.digest;
    if (beforeDigest === undefined || afterDigest === undefined) {
      return {
        seamId: seam.id,
        affected: true,
        refusal: true,
        reason: "parse-error",
        message: `Missing closure digest for ${binding.name}`,
        path: [seam.id, binding.name],
      };
    }
    beforeDigests.push(beforeDigest);
    afterDigests.push(afterDigest);

    if (beforeDigest !== afterDigest) {
      const diff = findFirstDiffPath(
        seam.id,
        binding.name,
        beforeClosure,
        afterClosure
      );
      return {
        seamId: seam.id,
        affected: true,
        refusal: false,
        reason: diff.reason,
        message: diff.message,
        path: diff.path,
        beforeDigest,
        afterDigest,
      };
    }

    if (
      didPlaceOrFileBytesChange(
        beforeIndex,
        afterIndex,
        beforeClosure,
        afterClosure
      )
    ) {
      movedOrReformatted = true;
    }
  }

  const combinedBefore = hashList("seam-digest/1", beforeDigests);
  const combinedAfter = hashList("seam-digest/1", afterDigests);
  return {
    seamId: seam.id,
    affected: false,
    refusal: false,
    reason: movedOrReformatted ? "moved-or-reformatted" : "unchanged",
    message: movedOrReformatted
      ? `Only placement or formatting changed for seam ${seam.id}`
      : `Seam ${seam.id} is unchanged`,
    path: [seam.id],
    beforeDigest: combinedBefore,
    afterDigest: combinedAfter,
  };
};

export const selectChangedSeams = (
  input: ChangedSeamsInput
): ChangedSeamsResult => {
  const beforeIndex = buildIndex(input.beforeFiles, input.beforeGraph);
  const afterIndex = buildIndex(input.afterFiles, input.afterGraph);
  const beforeEnv = flattenEnv(input.beforeEnv);
  const afterEnv = flattenEnv(input.afterEnv);

  const evaluations: Array<SeamEvaluation> = [];
  const affectedSeamIds: Array<string> = [];
  const refusedSeamIds: Array<string> = [];

  for (const seam of input.seams) {
    const ev = evaluateSeam(seam, beforeIndex, afterIndex, beforeEnv, afterEnv);
    evaluations.push(ev);
    if (ev.affected) affectedSeamIds.push(ev.seamId);
    if (ev.refusal) refusedSeamIds.push(ev.seamId);
  }

  return { evaluations, affectedSeamIds, refusedSeamIds };
};

export const prepareChangedSeams = prepareRustSyntax;

export const readSourceFilesConfined = (input: {
  readonly root: string;
  readonly paths: ReadonlyArray<string>;
}): Result.Result<ReadonlyArray<SourceFileSnapshot>, string> => {
  const rootResolved = path.resolve(input.root);
  const out: Array<SourceFileSnapshot> = [];
  for (const relPath of input.paths) {
    if (!isConfinedPath(relPath)) {
      return Result.fail(`Path escapes repository root: ${relPath}`);
    }
    const full = path.join(rootResolved, relPath);
    const readRes = Result.try({
      try: () => decodeStrictUtf8(readUnlinkedBytes(full)),
      catch: (error: unknown) =>
        `Failed to read ${relPath}: ${error instanceof Error ? error.message : String(error)}`,
    });
    if (Result.isFailure(readRes)) return Result.fail(readRes.failure);
    out.push({ path: relPath, content: readRes.success });
  }
  return Result.succeed(out);
};

export const readChangedSeamsFromDisk = (input: {
  readonly root: string;
  readonly beforePaths: ReadonlyArray<string>;
  readonly afterPaths: ReadonlyArray<string>;
  readonly seams: ReadonlyArray<SeamDefinition>;
  readonly beforeGraph: ImportGraphSnapshot;
  readonly afterGraph: ImportGraphSnapshot;
  readonly beforeEnv?: BuildEnvironment;
  readonly afterEnv?: BuildEnvironment;
}): Result.Result<ChangedSeamsResult, string> => {
  const before = readSourceFilesConfined({
    root: input.root,
    paths: input.beforePaths,
  });
  if (Result.isFailure(before)) return Result.fail(before.failure);
  const after = readSourceFilesConfined({
    root: input.root,
    paths: input.afterPaths,
  });
  if (Result.isFailure(after)) return Result.fail(after.failure);
  return Result.succeed(
    selectChangedSeams({
      seams: input.seams,
      beforeFiles: before.success,
      afterFiles: after.success,
      beforeGraph: input.beforeGraph,
      afterGraph: input.afterGraph,
      ...(input.beforeEnv === undefined ? {} : { beforeEnv: input.beforeEnv }),
      ...(input.afterEnv === undefined ? {} : { afterEnv: input.afterEnv }),
    })
  );
};
