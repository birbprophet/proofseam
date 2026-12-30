import { execFileSync } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import { join, posix } from "node:path";
import { fileURLToPath } from "node:url";

import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  type FormalSuite,
  type RuntimeDependents,
  type SourceTree,
  closeFormalSuites,
  deriveRuntimeDependents,
  isUnsafePath,
  leanImportClosure,
  parseFormalSuites,
  runtimeSuitesForFile,
  rustTargetClosure,
} from "./select-shards.ts";

const UnknownJson = Schema.fromJsonString(Schema.Unknown);
const decodeUnknownJson = Schema.decodeUnknownSync(UnknownJson);
const encodeUnknownJson = Schema.encodeSync(UnknownJson);

export interface RuntimeAuditProblem {
  readonly suite: string;
  readonly file: string;
  readonly line: number;
  readonly kind: "undeclared" | "unresolved" | "stale-cover";
  readonly target: string;
  readonly detail: string;
  readonly suggest: string;
}

export interface RuntimeCheckResult {
  readonly ok: boolean;
  readonly summary: string;
  readonly problems: ReadonlyArray<RuntimeAuditProblem>;
}

interface AstNode {
  readonly type: string;
  readonly loc?: { readonly start: { readonly line: number } } | null;
  readonly [key: string]: unknown;
}

type PathVal =
  | { readonly kind: "exact"; readonly rel: string }
  | { readonly kind: "dir"; readonly rel: string }
  | { readonly kind: "multi"; readonly rels: ReadonlyArray<string> }
  | { readonly kind: "external" }
  | { readonly kind: "dir-entry"; readonly dir: string }
  | { readonly kind: "unresolved"; readonly reason: string };

interface HelperTemplate {
  readonly param: string;
  readonly render: (arg: string) => PathVal;
}

interface DirWalker {
  readonly param: string;
  readonly baseRel: string;
}

interface ManifestRef {
  readonly file: string;
  readonly field: string;
  readonly key: string;
}

interface Scope {
  readonly paths: Map<string, PathVal>;
  readonly strs: Map<string, string>;
  readonly arrs: Map<string, ReadonlyArray<string>>;
  readonly objFields: Map<string, string>;
  readonly objArrFields: Map<string, ReadonlyArray<string>>;
  readonly objNestedArrFields: Map<string, ReadonlyArray<string>>;
  readonly dirEntries: Map<string, string>;
  readonly dirArrays: Map<string, string>;
  readonly helpers: Map<string, HelperTemplate>;
  readonly dirWalkers: Map<string, DirWalker>;
  readonly manifestRefs: Map<string, ManifestRef>;
  readonly parent?: Scope;
}

const FAIL_GLOBAL = new Set<string>([
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  "packages/ops/src/select-shards.ts",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
  "lean/lean-toolchain",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  "packages/core/src/contract/index.ts",
]);

const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

const PRODUCTION_SOURCE =
  /^packages\/(?!ops\/)[^/]+\/src\/(?!.*\.(?:test|fake)\.)/u;

const CODE_FILE = /\.[cm]?[jt]sx?$/u;

const FS_READ_METHODS = new Set<string>([
  "readFileSync",
  "readFile",
  "openSync",
  "createReadStream",
  "readlinkSync",
  "copyFileSync",
]);

const FS_DIR_METHODS = new Set<string>(["readdirSync", "readdir"]);

const TEMP_CALLS = new Set<string>(["mkdtempSync", "mkdtemp", "tmpdir"]);

const RUST_TARGET_FILES = {
  arena_boundary: {
    target: "rust/proofseam-kcheck/tests/arena_boundary.rs",
    crateSrcRoots: ["rust/proofseam-kcheck-core/src"],
  },
  conformance: {
    target: "rust/proofseam-kcheck/tests/conformance.rs",
    crateSrcRoots: ["rust/proofseam-kcheck-core/src"],
  },
  session_boundary: {
    target: "rust/proofseam-kcheck/tests/session_boundary.rs",
    crateSrcRoots: ["rust/proofseam-kcheck-core/src"],
  },
  whnf_boundary: {
    target: "rust/proofseam-kcheck/tests/whnf_boundary.rs",
    crateSrcRoots: ["rust/proofseam-kcheck-core/src"],
  },
  cli: {
    target: "rust/proofseam-kcheck/tests/cli.rs",
    crateSrcRoots: [
      "rust/proofseam-kcheck/src",
      "rust/proofseam-kcheck-core/src",
    ],
  },
  "proofseam-kcheck": {
    target: "rust/proofseam-kcheck/src/main.rs",
    crateSrcRoots: [
      "rust/proofseam-kcheck/src",
      "rust/proofseam-kcheck-core/src",
    ],
  },
} satisfies Readonly<
  Record<
    string,
    { readonly target: string; readonly crateSrcRoots: ReadonlyArray<string> }
  >
>;

const RUST_TARGET_MAP: ReadonlyMap<
  string,
  { readonly target: string; readonly crateSrcRoots: ReadonlyArray<string> }
> = new Map(R.toEntries(RUST_TARGET_FILES));

const rustTargetInfo = (
  name: string
):
  | { readonly target: string; readonly crateSrcRoots: ReadonlyArray<string> }
  | undefined => RUST_TARGET_MAP.get(name);

const isGlobalTrigger = (file: string): boolean =>
  FAIL_GLOBAL.has(file) ||
  FAIL_BASENAME.test(file) ||
  Str.startsWith(".github/workflows/")(file) ||
  Str.startsWith(".semguard/")(file);

const isNode = (value: unknown): value is AstNode =>
  value !== null &&
  typeof value === "object" &&
  !Arr.isArray(value) &&
  "type" in value;

const nodeLine = (node: AstNode): number => node.loc?.start.line ?? 1;

const asNodes = (value: unknown): ReadonlyArray<AstNode> =>
  Arr.isArray(value) ? Arr.filter(value, isNode) : [];

const asNode = (value: unknown): AstNode | undefined =>
  isNode(value) ? value : undefined;

const makeScope = (parent?: Scope): Scope => ({
  paths: new Map(),
  strs: new Map(),
  arrs: new Map(),
  objFields: new Map(),
  objArrFields: new Map(),
  objNestedArrFields: new Map(),
  dirEntries: new Map(),
  dirArrays: new Map(),
  helpers: new Map(),
  dirWalkers: new Map(),
  manifestRefs: new Map(),
  ...(parent === undefined ? {} : { parent }),
});

const lookup = <T>(
  scope: Scope | undefined,
  pick: (s: Scope) => ReadonlyMap<string, T>,
  key: string
): T | undefined => {
  let cur = scope;
  while (cur !== undefined) {
    const map = pick(cur);
    if (map.has(key)) return map.get(key);
    cur = cur.parent;
  }
  return undefined;
};

const lookupPath = (s: Scope, k: string) => lookup(s, (x) => x.paths, k);
const lookupStr = (s: Scope, k: string) => lookup(s, (x) => x.strs, k);
const lookupArr = (s: Scope, k: string) => lookup(s, (x) => x.arrs, k);
const lookupObjField = (s: Scope, k: string) =>
  lookup(s, (x) => x.objFields, k);
const lookupObjArrField = (s: Scope, k: string) =>
  lookup(s, (x) => x.objArrFields, k);
const lookupObjNestedArrField = (s: Scope, k: string) =>
  lookup(s, (x) => x.objNestedArrFields, k);
const lookupDirEntry = (s: Scope, k: string) =>
  lookup(s, (x) => x.dirEntries, k);
const lookupDirArray = (s: Scope, k: string) =>
  lookup(s, (x) => x.dirArrays, k);
const lookupHelper = (s: Scope, k: string) => lookup(s, (x) => x.helpers, k);
const lookupDirWalker = (s: Scope, k: string) =>
  lookup(s, (x) => x.dirWalkers, k);
const lookupManifestRef = (s: Scope, k: string) =>
  lookup(s, (x) => x.manifestRefs, k);

const shadowName = (scope: Scope, name: string): void => {
  scope.paths.set(name, { kind: "external" });
  scope.strs.delete(name);
  scope.arrs.delete(name);
  scope.dirEntries.delete(name);
  scope.dirArrays.delete(name);
  scope.helpers.delete(name);
  scope.dirWalkers.delete(name);
  scope.manifestRefs.delete(name);
};

const unwrapExpr = (node: AstNode | undefined): AstNode | undefined => {
  let cur = node;
  while (
    cur !== undefined &&
    (cur.type === "TSAsExpression" ||
      cur.type === "TSSatisfiesExpression" ||
      cur.type === "ParenthesizedExpression" ||
      cur.type === "TSNonNullExpression")
  )
    cur = asNode(cur["expression"]);
  return cur;
};

const strLiteral = (node: AstNode | undefined): string | undefined => {
  const cur = unwrapExpr(node);
  if (cur === undefined) return undefined;
  if (cur.type === "StringLiteral" && typeof cur["value"] === "string")
    return cur["value"];
  if (
    cur.type === "TemplateLiteral" &&
    asNodes(cur["expressions"]).length === 0
  ) {
    const first = asNodes(cur["quasis"])[0];
    const value = first?.["value"];
    if (
      first !== undefined &&
      value !== null &&
      typeof value === "object" &&
      "cooked" in value &&
      typeof value.cooked === "string"
    )
      return value.cooked;
  }
  return undefined;
};

const propKey = (node: AstNode): string | undefined => {
  const kNode = asNode(node["key"]);
  if (node["computed"] === true) return strLiteral(kNode);
  if (kNode?.type === "Identifier" && typeof kNode["name"] === "string")
    return kNode["name"];
  return strLiteral(kNode);
};

const memberPropKey = (
  node: AstNode,
  prop: AstNode | undefined
): string | undefined => {
  if (node["computed"] === true) return strLiteral(prop);
  if (prop?.type === "Identifier" && typeof prop["name"] === "string")
    return prop["name"];
  return undefined;
};

const calleeName = (
  node: AstNode | undefined
): { readonly obj?: string; readonly name: string } | undefined => {
  const cur = unwrapExpr(node);
  if (cur === undefined) return undefined;
  if (cur.type === "Identifier" && typeof cur["name"] === "string")
    return { name: cur["name"] };
  if (cur.type === "MemberExpression") {
    const obj = unwrapExpr(asNode(cur["object"]));
    const prop = asNode(cur["property"]);
    const propName = memberPropKey(cur, prop);
    if (propName === undefined) return undefined;
    const objName =
      obj?.type === "Identifier" && typeof obj["name"] === "string"
        ? obj["name"]
        : undefined;
    return objName === undefined
      ? { name: propName }
      : { obj: objName, name: propName };
  }
  return undefined;
};

const isImportMetaProp = (node: AstNode | undefined, prop: string): boolean => {
  const cur = unwrapExpr(node);
  if (cur?.type !== "MemberExpression") return false;
  const meta = asNode(cur["object"]);
  if (meta?.type !== "MetaProperty") return false;
  const metaId = asNode(meta["meta"]);
  const propId = asNode(meta["property"]);
  const field = asNode(cur["property"]);
  return (
    metaId?.["name"] === "import" &&
    propId?.["name"] === "meta" &&
    field?.["name"] === prop
  );
};

const normalizeRepoRel = (rel: string): string | undefined => {
  if (rel === "" || rel === ".") return "";
  const norm = Str.replace(posix.normalize(rel), /\/$/u, "");
  if (norm === "." || norm === "") return "";
  if (Str.startsWith("../")(norm) || norm === ".." || Str.startsWith("/")(norm))
    return undefined;
  return norm;
};

const resolveRelativeToFile = (currentFile: string, spec: string): PathVal => {
  if (Str.includes("node_modules")(spec) || Str.includes(".lake/")(spec))
    return { kind: "external" };
  const joined = posix.normalize(posix.join(posix.dirname(currentFile), spec));
  const norm = normalizeRepoRel(joined);
  if (norm === undefined) return { kind: "external" };
  return { kind: "exact", rel: norm };
};

const combineRepoPath = (
  baseRel: string,
  parts: ReadonlyArray<string>
): PathVal => {
  const joined = posix.normalize(posix.join(baseRel || ".", ...parts));
  const norm = normalizeRepoRel(joined);
  if (norm === undefined) return { kind: "external" };
  if (Str.includes("node_modules")(norm) || Str.includes(".lake/")(norm))
    return { kind: "external" };
  return { kind: "exact", rel: norm };
};

const isExternalPathText = (text: string): boolean =>
  Str.startsWith("/proc/")(text) ||
  Str.startsWith("/dev/")(text) ||
  Str.startsWith("/tmp/")(text) ||
  Str.includes("node_modules/")(text) ||
  Str.includes(".lake/")(text);

const astCache = new WeakMap<SourceTree, Map<string, AstNode>>();

const parseAst = (file: string, source: string, tree?: SourceTree): AstNode => {
  if (tree !== undefined) {
    let map = astCache.get(tree);
    if (map === undefined) {
      map = new Map();
      astCache.set(tree, map);
    }
    const hit = map.get(file);
    if (hit !== undefined) return hit;
    const isJsx = /\.[cm]?[jt]sx$/iu.test(file);
    const parsed = parse(source, {
      sourceType: "unambiguous",
      plugins: isJsx ? ["typescript", "jsx"] : ["typescript"],
      errorRecovery: false,
    }) as unknown;
    if (!isNode(parsed)) throw new Error(`failed to parse ${file}`);
    map.set(file, parsed);
    return parsed;
  }
  const isJsx = /\.[cm]?[jt]sx$/iu.test(file);
  const parsed = parse(source, {
    sourceType: "unambiguous",
    plugins: isJsx ? ["typescript", "jsx"] : ["typescript"],
    errorRecovery: false,
  }) as unknown;
  if (!isNode(parsed)) throw new Error(`failed to parse ${file}`);
  return parsed;
};

const extractObjArrayFields = (
  node: AstNode | undefined,
  localStrs: ReadonlyMap<string, string>
): ReadonlyMap<string, ReadonlyArray<string>> | undefined => {
  const cur = unwrapExpr(node);
  if (cur?.type !== "ArrayExpression") return undefined;
  const buckets = new Map<string, Array<string>>();
  for (const el of asNodes(cur["elements"])) {
    if (el.type !== "ObjectExpression") return undefined;
    for (const prop of asNodes(el["properties"])) {
      if (prop.type !== "ObjectProperty") continue;
      const k = propKey(prop);
      const valNode = unwrapExpr(asNode(prop["value"]));
      const v =
        strLiteral(valNode) ??
        (valNode?.type === "Identifier" && typeof valNode["name"] === "string"
          ? localStrs.get(valNode["name"])
          : undefined);
      if (k !== undefined && v !== undefined) {
        const list = buckets.get(k) ?? [];
        list.push(v);
        buckets.set(k, list);
      }
    }
  }
  return buckets.size > 0 ? buckets : undefined;
};

interface ModuleExports {
  readonly initializers: ReadonlyMap<string, AstNode>;
  readonly strs: ReadonlyMap<string, string>;
  readonly objFields: ReadonlyMap<string, ReadonlyMap<string, string>>;
  readonly objNestedArrFields: ReadonlyMap<
    string,
    ReadonlyMap<string, ReadonlyArray<string>>
  >;
}

const extractModuleExports = (
  file: string,
  source: string,
  tree?: SourceTree
): ModuleExports => {
  const initializers = new Map<string, AstNode>();
  const strs = new Map<string, string>();
  const objFields = new Map<string, Map<string, string>>();
  const objNestedArrFields = new Map<
    string,
    Map<string, ReadonlyArray<string>>
  >();
  try {
    const ast = parseAst(file, source, tree);
    const body = asNodes(asNode(ast["program"])?.["body"]);
    const localStrs = new Map<string, string>();
    const scanDecl = (d: AstNode, exported: boolean): void => {
      const id = asNode(d["id"]);
      const init = unwrapExpr(asNode(d["init"]));
      if (
        id?.type !== "Identifier" ||
        typeof id["name"] !== "string" ||
        init === undefined
      )
        return;
      const name = id["name"];
      if (exported) initializers.set(name, init);
      const lit = strLiteral(init);
      if (lit !== undefined) {
        localStrs.set(name, lit);
        if (exported) strs.set(name, lit);
      }
      if (exported && init.type === "ObjectExpression") {
        const strMap = new Map<string, string>();
        const nestedMap = new Map<string, Array<string>>();
        for (const prop of asNodes(init["properties"])) {
          if (prop.type !== "ObjectProperty") continue;
          const k = propKey(prop);
          if (k === undefined) continue;
          const vNode = unwrapExpr(asNode(prop["value"]));
          const v = strLiteral(vNode);
          if (v !== undefined) strMap.set(k, v);
          const arrFields = extractObjArrayFields(vNode, localStrs);
          if (arrFields !== undefined) {
            for (const [fk, fvals] of arrFields) {
              const bucket = nestedMap.get(fk) ?? [];
              bucket.push(...fvals);
              nestedMap.set(fk, bucket);
            }
          }
        }
        if (strMap.size > 0) objFields.set(name, strMap);
        if (nestedMap.size > 0) objNestedArrFields.set(name, nestedMap);
      }
    };
    for (const stmt of body) {
      if (stmt.type === "VariableDeclaration")
        for (const d of asNodes(stmt["declarations"])) scanDecl(d, false);
      if (stmt.type === "ExportNamedDeclaration") {
        const decl = asNode(stmt["declaration"]);
        if (decl?.type === "VariableDeclaration")
          for (const d of asNodes(decl["declarations"])) scanDecl(d, true);
      }
    }
  } catch {
    return { initializers, strs, objFields, objNestedArrFields };
  }
  return { initializers, strs, objFields, objNestedArrFields };
};

const isUnknownRecord = (
  value: unknown
): value is Readonly<Record<string, unknown>> =>
  value !== null && typeof value === "object" && !Arr.isArray(value);

const resolveRelativeModule = (
  importer: string,
  spec: string,
  tree: SourceTree | undefined
): string | undefined => {
  if (
    tree === undefined ||
    (!Str.startsWith("./")(spec) && !Str.startsWith("../")(spec))
  )
    return undefined;
  const base = posix.normalize(posix.join(posix.dirname(importer), spec));
  for (const candidate of [
    base,
    `${base}.ts`,
    `${base}/index.ts`,
    Str.replace(base, /\.js$/u, ".ts"),
  ])
    if (tree.files.has(candidate)) return candidate;
  return undefined;
};

const readJsonPaths = (
  tree: SourceTree | undefined,
  manifestFile: string,
  field: string,
  key: string
): ReadonlyArray<string> | undefined => {
  if (tree === undefined || !tree.files.has(manifestFile)) return undefined;
  try {
    const parsed = decodeUnknownJson(tree.read(manifestFile));
    if (!isUnknownRecord(parsed)) return undefined;
    const raw = Option.getOrUndefined(R.get(parsed, field));
    if (Arr.isArray(raw)) {
      const out: Array<string> = [];
      for (const item of raw) {
        if (isUnknownRecord(item) && R.has(item, key)) {
          const val = Option.getOrUndefined(R.get(item, key));
          if (typeof val === "string") out.push(val);
        }
      }
      return out;
    }
    if (isUnknownRecord(raw) && key === "__keys__") return R.keys(raw);
    return undefined;
  } catch {
    return undefined;
  }
};

const collectIdentifierRefs = (node: unknown, out: Set<string>): void => {
  if (Arr.isArray(node)) {
    for (const item of node) collectIdentifierRefs(item, out);
    return;
  }
  if (!isNode(node)) return;
  if (node.type === "Identifier" && typeof node["name"] === "string") {
    out.add(node["name"]);
    return;
  }
  if (node.type === "MemberExpression" && node["computed"] !== true) {
    collectIdentifierRefs(node["object"], out);
    return;
  }
  if (node.type === "ObjectProperty" && node["computed"] !== true) {
    collectIdentifierRefs(node["value"], out);
    return;
  }
  if (node.type === "VariableDeclarator") {
    collectIdentifierRefs(node["init"], out);
    return;
  }
  for (const [k, v] of R.toEntries(node)) {
    if (k === "loc" || k === "start" || k === "end" || k === "extra") continue;
    collectIdentifierRefs(v, out);
  }
};

const reachableTopLevelNames = (
  ast: AstNode,
  exportedNames: ReadonlySet<string> | "all"
): ReadonlySet<string> | "all" => {
  if (exportedNames === "all") return "all";
  const body = asNodes(asNode(ast["program"])?.["body"]);
  const defs = new Map<string, AstNode>();
  const topSideEffects: Array<AstNode> = [];
  for (const stmt of body) {
    if (
      stmt.type === "ImportDeclaration" ||
      stmt.type === "ExportAllDeclaration"
    )
      continue;
    const inner =
      stmt.type === "ExportNamedDeclaration"
        ? asNode(stmt["declaration"])
        : stmt;
    if (inner === undefined) continue;
    if (inner.type === "FunctionDeclaration") {
      const id = asNode(inner["id"]);
      if (typeof id?.["name"] === "string") defs.set(id["name"], inner);
      continue;
    }
    if (inner.type === "VariableDeclaration") {
      let hasCall = false;
      for (const d of asNodes(inner["declarations"])) {
        const id = asNode(d["id"]);
        const init = unwrapExpr(asNode(d["init"]));
        if (typeof id?.["name"] === "string") defs.set(id["name"], inner);
        if (
          init !== undefined &&
          init.type !== "ArrowFunctionExpression" &&
          init.type !== "FunctionExpression" &&
          init.type !== "ObjectExpression" &&
          init.type !== "ArrayExpression" &&
          init.type !== "StringLiteral" &&
          init.type !== "NumericLiteral"
        ) {
          const isLazy =
            init.type === "CallExpression" &&
            (() => {
              const c = calleeName(asNode(init["callee"]));
              return (
                c?.name === "pipe" ||
                (c?.obj === "Effect" &&
                  (c.name === "gen" ||
                    c.name === "sync" ||
                    c.name === "fn" ||
                    c.name === "promise" ||
                    c.name === "try" ||
                    c.name === "tryPromise" ||
                    c.name === "succeed")) ||
                c?.obj === "Schema" ||
                c?.obj === "S" ||
                c?.obj === "Order" ||
                c?.obj === "Config" ||
                c?.obj === "Duration" ||
                c?.obj === "Context"
              );
            })();
          if (!isLazy) hasCall = true;
        }
      }
      if (hasCall && stmt.type !== "ExportNamedDeclaration")
        topSideEffects.push(inner);
      continue;
    }
    if (
      inner.type === "TSTypeAliasDeclaration" ||
      inner.type === "TSInterfaceDeclaration" ||
      inner.type === "ExportDefaultDeclaration"
    )
      continue;
    if (inner.type === "IfStatement") {
      const test = unwrapExpr(asNode(inner["test"]));
      const isMainGuard =
        (test?.type === "CallExpression" &&
          calleeName(asNode(test["callee"]))?.name === "isMain") ||
        isImportMetaProp(test, "main");
      if (isMainGuard) continue;
    }
    topSideEffects.push(inner);
  }
  const visited = new Set<string>();
  const queue: Array<string> = [...exportedNames];
  for (const name of queue) visited.add(name);
  const refs = new Set<string>();
  for (const side of topSideEffects) collectIdentifierRefs(side, refs);
  for (const name of refs) {
    if (defs.has(name) && !visited.has(name)) {
      visited.add(name);
      queue.push(name);
    }
  }
  while (queue.length > 0) {
    const name = queue.shift();
    if (name === undefined) break;
    const def = defs.get(name);
    if (def === undefined) continue;
    const innerRefs = new Set<string>();
    collectIdentifierRefs(def, innerRefs);
    for (const ref of innerRefs) {
      if (defs.has(ref) && !visited.has(ref)) {
        visited.add(ref);
        queue.push(ref);
      }
    }
  }
  return visited;
};

interface ExtractedUses {
  readonly files: ReadonlyArray<{
    readonly line: number;
    readonly rel: string;
    readonly call: string;
  }>;
  readonly dirs: ReadonlyArray<{
    readonly line: number;
    readonly rel: string;
    readonly nonRecursive?: boolean;
    readonly dotFilter?: boolean;
    readonly call: string;
  }>;
  readonly rustTargets: ReadonlyArray<{
    readonly line: number;
    readonly target: string;
    readonly crateSrcRoots: ReadonlyArray<string>;
    readonly call: string;
  }>;
  readonly imports: ReadonlyArray<{
    readonly resolved: string;
    readonly names: ReadonlySet<string> | "all";
  }>;
  readonly unresolved: ReadonlyArray<{
    readonly line: number;
    readonly call: string;
    readonly reason: string;
  }>;
}

const resolveStrings = (
  node: AstNode | undefined,
  scope: Scope,
  tree: SourceTree | undefined
): ReadonlyArray<string> | undefined => {
  const cur = unwrapExpr(node);
  if (cur === undefined) return undefined;
  const lit = strLiteral(cur);
  if (lit !== undefined) return [lit];
  if (cur.type === "Identifier" && typeof cur["name"] === "string") {
    const s = lookupStr(scope, cur["name"]);
    if (s !== undefined) return [s];
    const a = lookupArr(scope, cur["name"]);
    if (a !== undefined) return a;
    return undefined;
  }
  if (cur.type === "TemplateLiteral") {
    const quasis = asNodes(cur["quasis"]);
    const exprs = asNodes(cur["expressions"]);
    let acc: Array<string> = [""];
    for (let i = 0; i < quasis.length; i += 1) {
      const q = quasis[i]?.["value"];
      const cooked =
        q !== null &&
        typeof q === "object" &&
        "cooked" in q &&
        typeof q.cooked === "string"
          ? q.cooked
          : "";
      acc = Arr.map(acc, (prefix) => `${prefix}${cooked}`);
      const expr = exprs[i];
      if (expr !== undefined) {
        const vals = resolveStrings(expr, scope, tree);
        if (vals === undefined) return undefined;
        acc = Arr.flatMap(acc, (prefix) =>
          Arr.map(vals, (v) => `${prefix}${v}`)
        );
      }
    }
    return acc;
  }
  if (cur.type === "BinaryExpression" && cur["operator"] === "+") {
    const left = resolveStrings(asNode(cur["left"]), scope, tree);
    const right = resolveStrings(asNode(cur["right"]), scope, tree);
    if (left === undefined || right === undefined) return undefined;
    return Arr.flatMap(left, (l) => Arr.map(right, (r) => `${l}${r}`));
  }
  if (cur.type === "MemberExpression") {
    const obj = unwrapExpr(asNode(cur["object"]));
    const prop = asNode(cur["property"]);
    if (obj?.type === "Identifier" && typeof obj["name"] === "string") {
      const key = memberPropKey(cur, prop);
      if (key !== undefined) {
        const field = lookupObjField(scope, `${obj["name"]}.${key}`);
        if (field !== undefined) return [field];
        const arrField = lookupObjArrField(scope, `${obj["name"]}.${key}`);
        if (arrField !== undefined) return arrField;
        const mRef = lookupManifestRef(scope, obj["name"]);
        if (mRef !== undefined && mRef.field !== "") {
          const fromManifest = readJsonPaths(tree, mRef.file, mRef.field, key);
          if (fromManifest !== undefined) return fromManifest;
        }
      }
    }
  }
  if (cur.type === "CallExpression") {
    const callee = calleeName(asNode(cur["callee"]));
    const args = asNodes(cur["arguments"]);
    if (
      callee?.obj !== undefined &&
      callee.name === "values" &&
      args.length === 1 &&
      args[0]?.type === "Identifier" &&
      typeof args[0]["name"] === "string"
    ) {
      const prefix = `${args[0]["name"]}.`;
      const out: Array<string> = [];
      let curScope: Scope | undefined = scope;
      while (curScope !== undefined) {
        for (const [k, v] of curScope.objFields)
          if (Str.startsWith(prefix)(k)) out.push(v);
        curScope = curScope.parent;
      }
      if (out.length > 0) return out;
    }
  }
  return undefined;
};

const extractStringArray = (
  node: AstNode | undefined,
  scope: Scope,
  tree: SourceTree | undefined
): ReadonlyArray<string> | undefined => {
  const cur = unwrapExpr(node);
  if (cur?.type !== "ArrayExpression") return undefined;
  const out: Array<string> = [];
  for (const el of asNodes(cur["elements"])) {
    if (el.type === "SpreadElement") {
      const spreadVals = resolveStrings(asNode(el["argument"]), scope, tree);
      if (spreadVals === undefined) return undefined;
      out.push(...spreadVals);
      continue;
    }
    const vals = resolveStrings(el, scope, tree);
    if (vals === undefined) return undefined;
    out.push(...vals);
  }
  return out;
};

const evalReaddirCall = (
  node: AstNode | undefined,
  scope: Scope,
  evalPath: (n: AstNode | undefined, s: Scope) => PathVal | undefined
): string | undefined => {
  const cur = unwrapExpr(node);
  if (cur?.type !== "CallExpression") return undefined;
  const callee = calleeName(asNode(cur["callee"]));
  const args = asNodes(cur["arguments"]);
  if (
    callee !== undefined &&
    FS_DIR_METHODS.has(callee.name) &&
    args[0] !== undefined
  ) {
    const p = evalPath(args[0], scope);
    if (p?.kind === "exact" || p?.kind === "dir") return p.rel;
  }
  if (callee?.name === "filter") {
    const recv = asNode(asNode(cur["callee"])?.["object"]);
    const fromRecv =
      recv !== undefined ? evalReaddirCall(recv, scope, evalPath) : undefined;
    if (fromRecv !== undefined) return fromRecv;
    if (args[0] !== undefined) return evalReaddirCall(args[0], scope, evalPath);
  }
  return undefined;
};

const hasDotFilter = (node: AstNode | undefined): boolean => {
  const cur = unwrapExpr(node);
  if (cur?.type !== "CallExpression") return false;
  const callee = calleeName(asNode(cur["callee"]));
  if (callee?.name !== "filter") return false;
  const cb = asNodes(cur["arguments"])[1] ?? asNodes(cur["arguments"])[0];
  if (cb?.type !== "ArrowFunctionExpression") return false;
  const body = unwrapExpr(asNode(cb["body"]));
  if (body?.type !== "CallExpression") return false;
  const bc = calleeName(asNode(body["callee"]));
  if (
    bc?.name === "includes" &&
    strLiteral(asNodes(body["arguments"])[0]) === "."
  )
    return true;
  const innerCallee = unwrapExpr(asNode(body["callee"]));
  if (innerCallee?.type === "CallExpression") {
    const ic = calleeName(asNode(innerCallee["callee"]));
    if (
      ic?.name === "includes" &&
      strLiteral(asNodes(innerCallee["arguments"])[0]) === "."
    )
      return true;
  }
  return false;
};

export const extractSourceRuntimeUses = ({
  file,
  source,
  tree,
  onlyExports = "all",
}: {
  readonly file: string;
  readonly source: string;
  readonly tree?: SourceTree;
  readonly onlyExports?: ReadonlySet<string> | "all";
}): ExtractedUses => {
  const ast = parseAst(file, source, tree);
  const files: Array<{
    readonly line: number;
    readonly rel: string;
    readonly call: string;
  }> = [];
  const dirs: Array<{
    readonly line: number;
    readonly rel: string;
    readonly nonRecursive?: boolean;
    readonly dotFilter?: boolean;
    readonly call: string;
  }> = [];
  const rustTargets: Array<{
    readonly line: number;
    readonly target: string;
    readonly crateSrcRoots: ReadonlyArray<string>;
    readonly call: string;
  }> = [];
  const imports: Array<{
    readonly resolved: string;
    readonly names: ReadonlySet<string> | "all";
  }> = [];
  const unresolved: Array<{
    readonly line: number;
    readonly call: string;
    readonly reason: string;
  }> = [];

  const environmentPath = (expr: AstNode): boolean => {
    if (
      expr.type !== "MemberExpression" &&
      expr.type !== "LogicalExpression" &&
      expr.type !== "TemplateLiteral" &&
      expr.type !== "CallExpression"
    )
      return false;
    const refs = new Set<string>();
    collectIdentifierRefs(expr, refs);
    return refs.has("process");
  };
  const builtPaths = new Set<string>();
  const rootScope = makeScope();
  const fsAliases = new Set<string>(["fs"]);
  const readAliases = new Set<string>();
  const readdirAliases = new Set<string>();
  const pathAliases = new Set<string>(["path"]);
  const joinAliases = new Set<string>();
  const resolveAliases = new Set<string>();
  const fileUrlAliases = new Set<string>();

  const evalPath = (
    node: AstNode | undefined,
    scope: Scope
  ): PathVal | undefined => {
    const cur = unwrapExpr(node);
    if (cur === undefined) return undefined;
    if (isImportMetaProp(cur, "dirname"))
      return { kind: "dir", rel: normalizeRepoRel(posix.dirname(file)) ?? "" };
    if (isImportMetaProp(cur, "url")) return { kind: "exact", rel: file };
    if (cur.type === "Identifier" && typeof cur["name"] === "string") {
      const bound = lookupPath(scope, cur["name"]);
      if (bound !== undefined) return bound;
      const lit = lookupStr(scope, cur["name"]);
      if (lit !== undefined && isExternalPathText(lit))
        return { kind: "external" };
      const de = lookupDirEntry(scope, cur["name"]);
      if (de !== undefined) return { kind: "dir-entry", dir: de };
      return undefined;
    }
    const lit = strLiteral(cur);
    if (lit !== undefined) {
      if (isExternalPathText(lit)) return { kind: "external" };
      return undefined;
    }
    if (cur.type === "TemplateLiteral") {
      const vals = resolveStrings(cur, scope, tree);
      if (vals !== undefined && Arr.every(vals, isExternalPathText))
        return { kind: "external" };
      return undefined;
    }
    if (cur.type === "NewExpression") {
      const callee = calleeName(asNode(cur["callee"]));
      const args = asNodes(cur["arguments"]);
      if (
        callee?.name === "URL" &&
        args.length === 2 &&
        isImportMetaProp(args[1], "url")
      ) {
        const specs = resolveStrings(args[0], scope, tree);
        if (specs === undefined)
          return {
            kind: "unresolved",
            reason: "dynamic URL relative to import.meta.url",
          };
        const vals = Arr.map(specs, (spec) =>
          resolveRelativeToFile(file, spec)
        );
        if (Arr.every(vals, (v) => v.kind === "external"))
          return { kind: "external" };
        const exacts = Arr.flatMap(vals, (v) =>
          v.kind === "exact" ? [v.rel] : []
        );
        if (exacts.length === 1 && exacts[0] !== undefined)
          return { kind: "exact", rel: exacts[0] };
        if (exacts.length > 1) return { kind: "multi", rels: exacts };
        return { kind: "external" };
      }
      return undefined;
    }
    if (cur.type === "CallExpression") {
      const callee = calleeName(asNode(cur["callee"]));
      const args = asNodes(cur["arguments"]);
      if (callee === undefined) return undefined;
      if (builtPaths.has(callee.name)) return { kind: "external" };
      if (TEMP_CALLS.has(callee.name)) return { kind: "external" };
      if (callee.name === "fileURLToPath" || fileUrlAliases.has(callee.name))
        return evalPath(args[0], scope);
      if (callee.name === "realpathSync") return evalPath(args[0], scope);
      const isJoin =
        (callee.obj !== undefined &&
          pathAliases.has(callee.obj) &&
          (callee.name === "join" || callee.name === "resolve")) ||
        (callee.obj === undefined &&
          (joinAliases.has(callee.name) || resolveAliases.has(callee.name)));
      if (isJoin && args.length > 0) {
        const first = evalPath(args[0], scope);
        if (first === undefined) return undefined;
        if (first.kind === "external") return { kind: "external" };
        if (first.kind === "dir-entry") return first;
        if (first.kind === "unresolved") return first;
        if (first.kind !== "exact" && first.kind !== "dir") return undefined;
        const partSets: Array<ReadonlyArray<string>> = [];
        for (const arg of args.slice(1)) {
          const argUnwrapped = unwrapExpr(arg);
          if (
            argUnwrapped?.type === "Identifier" &&
            typeof argUnwrapped["name"] === "string"
          ) {
            const de = lookupDirEntry(scope, argUnwrapped["name"]);
            if (de !== undefined) return { kind: "dir-entry", dir: de };
          }
          if (
            argUnwrapped?.type === "MemberExpression" &&
            asNode(argUnwrapped["property"])?.["name"] === "name" &&
            asNode(argUnwrapped["object"])?.type === "Identifier"
          ) {
            const de = lookupDirEntry(
              scope,
              String(asNode(argUnwrapped["object"])?.["name"])
            );
            if (de !== undefined) return { kind: "dir-entry", dir: de };
          }
          const vals = resolveStrings(arg, scope, tree);
          if (vals === undefined)
            return {
              kind: "unresolved",
              reason: `non-literal path segment in ${callee.name}(...)`,
            };
          partSets.push(vals);
        }
        let combos: Array<Array<string>> = [[]];
        for (const set of partSets)
          combos = Arr.flatMap(combos, (prefix) =>
            Arr.map(set, (item) => [...prefix, item])
          );
        const resolved = Arr.map(combos, (parts) =>
          combineRepoPath(first.rel, parts)
        );
        if (Arr.every(resolved, (r) => r.kind === "external"))
          return { kind: "external" };
        const exacts = Arr.flatMap(resolved, (r) =>
          r.kind === "exact" ? [r.rel] : []
        );
        if (exacts.length === 1 && exacts[0] !== undefined)
          return { kind: "exact", rel: exacts[0] };
        if (exacts.length > 1) return { kind: "multi", rels: exacts };
        return { kind: "external" };
      }
      if (callee.obj === undefined && args.length === 1) {
        const tpl = lookupHelper(scope, callee.name);
        if (tpl !== undefined && args[0] !== undefined) {
          const vals = resolveStrings(args[0], scope, tree);
          if (vals === undefined)
            return {
              kind: "unresolved",
              reason: `non-literal argument to helper ${callee.name}(...)`,
            };
          const rendered = Arr.map(vals, (v) => tpl.render(v));
          const exacts = Arr.flatMap(rendered, (r) =>
            r.kind === "exact" ? [r.rel] : []
          );
          if (exacts.length === 1 && exacts[0] !== undefined)
            return { kind: "exact", rel: exacts[0] };
          if (exacts.length > 1) return { kind: "multi", rels: exacts };
          if (Arr.every(rendered, (r) => r.kind === "external"))
            return { kind: "external" };
        }
      }
    }
    if (cur.type === "MemberExpression" && cur["computed"] !== true) {
      const obj = unwrapExpr(asNode(cur["object"]));
      const prop = asNode(cur["property"]);
      if (
        obj?.type === "Identifier" &&
        typeof obj["name"] === "string" &&
        prop?.type === "Identifier" &&
        typeof prop["name"] === "string"
      )
        return lookupPath(scope, `${obj["name"]}.${prop["name"]}`);
    }
    return undefined;
  };

  const recordPath = (
    kind: "file" | "dir",
    val: PathVal,
    line: number,
    call: string,
    opts?: { readonly nonRecursive?: boolean; readonly dotFilter?: boolean }
  ): void => {
    if (val.kind === "external") return;
    if (val.kind === "dir-entry") {
      dirs.push({ line, rel: val.dir, call });
      return;
    }
    if (val.kind === "unresolved") {
      unresolved.push({ line, call, reason: val.reason });
      return;
    }
    if (kind === "dir") {
      if (val.kind === "exact" || val.kind === "dir")
        dirs.push({ line, rel: val.rel, call, ...opts });
      else for (const rel of val.rels) dirs.push({ line, rel, call, ...opts });
      return;
    }
    if (val.kind === "exact" || val.kind === "dir")
      files.push({ line, rel: val.rel, call });
    else for (const rel of val.rels) files.push({ line, rel, call });
  };

  const findManifestRef = (
    node: AstNode | undefined,
    scope: Scope
  ): ManifestRef | undefined => {
    const cur = unwrapExpr(node);
    if (cur === undefined) return undefined;
    if (cur.type === "YieldExpression" || cur.type === "AwaitExpression")
      return findManifestRef(asNode(cur["argument"]), scope);
    if (cur.type === "Identifier" && typeof cur["name"] === "string")
      return lookupManifestRef(scope, cur["name"]);
    if (cur.type === "MemberExpression") {
      const obj = unwrapExpr(asNode(cur["object"]));
      const prop = asNode(cur["property"]);
      const key = memberPropKey(cur, prop);
      if (obj?.type === "Identifier" && typeof obj["name"] === "string") {
        const baseRef = lookupManifestRef(scope, obj["name"]);
        if (baseRef !== undefined && key !== undefined) {
          if (key === "success" || key === "file") return baseRef;
          return { ...baseRef, field: key };
        }
      }
      const nested = findManifestRef(obj, scope);
      if (nested !== undefined && key !== undefined)
        return key === "success" || key === "file"
          ? nested
          : { ...nested, field: key };
    }
    if (cur.type === "LogicalExpression") {
      const left = findManifestRef(asNode(cur["left"]), scope);
      if (left !== undefined) return left;
    }
    if (cur.type === "ObjectExpression") {
      for (const prop of asNodes(cur["properties"])) {
        if (prop.type === "SpreadElement") {
          const hit = findManifestRef(asNode(prop["argument"]), scope);
          if (hit !== undefined) return hit;
        } else if (prop.type === "ObjectProperty") {
          const hit = findManifestRef(asNode(prop["value"]), scope);
          if (hit !== undefined) return hit;
        }
      }
      return undefined;
    }
    if (cur.type === "CallExpression") {
      const callee = calleeName(asNode(cur["callee"]));
      const args = asNodes(cur["arguments"]);
      if (callee !== undefined && FS_READ_METHODS.has(callee.name)) {
        const p = evalPath(args[0], scope);
        if (p?.kind === "exact" && Str.endsWith(".json")(p.rel))
          return { file: p.rel, field: "", key: "path" };
      }
      if (
        callee !== undefined &&
        callee.obj === undefined &&
        args.length === 1
      ) {
        const tpl = lookupHelper(scope, callee.name);
        if (tpl !== undefined) {
          const vals = resolveStrings(args[0], scope, tree);
          const first = vals?.[0];
          if (vals !== undefined && vals.length === 1 && first !== undefined) {
            const p = tpl.render(first);
            if (p.kind === "exact" && Str.endsWith(".json")(p.rel))
              return { file: p.rel, field: "", key: "path" };
          }
        }
      }
      if (callee?.name === "filter" && args[0] !== undefined) {
        const recv = asNode(asNode(cur["callee"])?.["object"]);
        const fromRecv =
          recv !== undefined ? findManifestRef(recv, scope) : undefined;
        if (fromRecv !== undefined) return fromRecv;
        return findManifestRef(args[0], scope);
      }
      if (callee?.name === "keys" && args[0] !== undefined) {
        const ref = findManifestRef(args[0], scope);
        if (ref !== undefined) return { ...ref, key: "__keys__" };
      }
      if (args.length === 1) {
        const p = evalPath(args[0], scope);
        if (p?.kind === "exact" && Str.endsWith(".json")(p.rel))
          return { file: p.rel, field: "", key: "path" };
      }
      for (const a of args) {
        const hit = findManifestRef(a, scope);
        if (hit !== undefined) return hit;
      }
    }
    return undefined;
  };

  const bindIterable = (
    pattern: AstNode | undefined,
    srcExpr: AstNode | undefined,
    scope: Scope
  ): void => {
    if (pattern === undefined || srcExpr === undefined) return;
    const unwrapped = unwrapExpr(srcExpr);
    if (unwrapped === undefined) return;
    const dirVal =
      evalReaddirCall(unwrapped, scope, evalPath) ??
      (unwrapped.type === "Identifier" && typeof unwrapped["name"] === "string"
        ? lookupDirArray(scope, unwrapped["name"])
        : undefined);
    if (
      dirVal !== undefined &&
      pattern.type === "Identifier" &&
      typeof pattern["name"] === "string"
    ) {
      scope.dirEntries.set(pattern["name"], dirVal);
      return;
    }
    const mRef = findManifestRef(unwrapped, scope);
    if (mRef !== undefined && mRef.field !== "") {
      if (
        pattern.type === "Identifier" &&
        typeof pattern["name"] === "string"
      ) {
        scope.manifestRefs.set(pattern["name"], mRef);
        const vals = readJsonPaths(tree, mRef.file, mRef.field, mRef.key);
        if (vals !== undefined) scope.arrs.set(pattern["name"], vals);
      }
      return;
    }
    if (
      unwrapped.type === "Identifier" &&
      typeof unwrapped["name"] === "string"
    ) {
      if (pattern.type === "ObjectPattern") {
        for (const prop of asNodes(pattern["properties"])) {
          if (prop.type !== "ObjectProperty") continue;
          const k = propKey(prop);
          const v = asNode(prop["value"]);
          const vName = typeof v?.["name"] === "string" ? v["name"] : undefined;
          if (k !== undefined && vName !== undefined) {
            const vals = lookupObjArrField(scope, `${unwrapped["name"]}.${k}`);
            if (vals !== undefined) scope.arrs.set(vName, vals);
          }
        }
        return;
      }
      if (
        pattern.type === "Identifier" &&
        typeof pattern["name"] === "string"
      ) {
        const vals = lookupArr(scope, unwrapped["name"]);
        if (vals !== undefined) {
          scope.arrs.set(pattern["name"], vals);
          return;
        }
        const fileField = lookupObjArrField(scope, `${unwrapped["name"]}.file`);
        if (fileField !== undefined) {
          scope.objArrFields.set(`${pattern["name"]}.file`, fileField);
          return;
        }
        const pathField = lookupObjArrField(scope, `${unwrapped["name"]}.path`);
        if (pathField !== undefined) {
          scope.objArrFields.set(`${pattern["name"]}.path`, pathField);
          return;
        }
      }
    }
    if (
      unwrapped.type === "MemberExpression" &&
      unwrapped["computed"] === true &&
      asNode(unwrapped["object"])?.type === "Identifier"
    ) {
      const objName = String(asNode(unwrapped["object"])?.["name"]);
      const nested = lookupObjNestedArrField(scope, `${objName}.file`);
      if (
        nested !== undefined &&
        pattern.type === "Identifier" &&
        typeof pattern["name"] === "string"
      ) {
        scope.objArrFields.set(`${pattern["name"]}.file`, nested);
        return;
      }
    }
    if (
      unwrapped.type === "ArrayExpression" &&
      pattern.type === "Identifier" &&
      typeof pattern["name"] === "string"
    ) {
      const combined: Array<string> = [];
      let allOk = true;
      for (const el of asNodes(unwrapped["elements"])) {
        const item =
          el.type === "SpreadElement"
            ? unwrapExpr(asNode(el["argument"]))
            : unwrapExpr(el);
        if (item === undefined) {
          allOk = false;
          break;
        }
        const direct = resolveStrings(item, scope, tree);
        if (direct !== undefined) {
          combined.push(...direct);
          continue;
        }
        if (item.type === "CallExpression") {
          const c = calleeName(asNode(item["callee"]));
          const cArgs = asNodes(item["arguments"]);
          if (c?.name === "map" && cArgs.length >= 2) {
            const ref = findManifestRef(cArgs[0], scope);
            const cb = cArgs[1];
            const cbBody = unwrapExpr(asNode(cb?.["body"]));
            const keyName =
              cbBody?.type === "MemberExpression"
                ? asNode(cbBody["property"])?.["name"]
                : undefined;
            if (
              ref !== undefined &&
              ref.field !== "" &&
              typeof keyName === "string"
            ) {
              const vals = readJsonPaths(tree, ref.file, ref.field, keyName);
              if (vals !== undefined) {
                combined.push(...vals);
                continue;
              }
            }
          }
        }
        allOk = false;
        break;
      }
      if (allOk && combined.length > 0) {
        scope.arrs.set(pattern["name"], combined);
        return;
      }
    }
    const litArr = extractStringArray(unwrapped, scope, tree);
    if (
      litArr !== undefined &&
      pattern.type === "Identifier" &&
      typeof pattern["name"] === "string"
    ) {
      scope.arrs.set(pattern["name"], litArr);
      return;
    }
    const strVals = resolveStrings(unwrapped, scope, tree);
    if (
      strVals !== undefined &&
      pattern.type === "Identifier" &&
      typeof pattern["name"] === "string"
    ) {
      scope.arrs.set(pattern["name"], strVals);
      return;
    }
    if (unwrapped.type === "CallExpression") {
      const callee = calleeName(asNode(unwrapped["callee"]));
      const args = asNodes(unwrapped["arguments"]);
      if (callee?.name === "filter" && args[0] !== undefined) {
        const recv = asNode(asNode(unwrapped["callee"])?.["object"]);
        bindIterable(pattern, recv ?? args[0], scope);
        return;
      }
      if (callee?.name === "values" && args.length === 1) {
        const vals = resolveStrings(unwrapped, scope, tree);
        if (
          vals !== undefined &&
          pattern.type === "Identifier" &&
          typeof pattern["name"] === "string"
        )
          scope.arrs.set(pattern["name"], vals);
        return;
      }
      if (callee?.name === "keys" && args.length === 1) {
        const ref = findManifestRef(args[0], scope);
        if (
          ref !== undefined &&
          pattern.type === "Identifier" &&
          typeof pattern["name"] === "string"
        ) {
          const vals = readJsonPaths(tree, ref.file, ref.field, "__keys__");
          if (vals !== undefined) scope.arrs.set(pattern["name"], vals);
        }
      }
    }
  };

  const collectImports = (body: ReadonlyArray<AstNode>): void => {
    const importedByModule = new Map<string, Set<string> | "all">();
    for (const stmt of body) {
      if (stmt.type !== "ImportDeclaration") continue;
      if (stmt["importKind"] === "type") continue;
      const src = strLiteral(asNode(stmt["source"]));
      if (src === undefined) continue;
      const specs = asNodes(stmt["specifiers"]);
      if (
        src === "node:fs" ||
        src === "fs" ||
        src === "node:fs/promises" ||
        src === "fs/promises"
      ) {
        for (const s of specs) {
          const name = asNode(s["local"])?.["name"];
          if (typeof name !== "string") continue;
          if (
            s.type === "ImportNamespaceSpecifier" ||
            s.type === "ImportDefaultSpecifier"
          )
            fsAliases.add(name);
          if (s.type === "ImportSpecifier") {
            const imp = asNode(s["imported"]);
            const impName =
              typeof imp?.["name"] === "string" ? imp["name"] : strLiteral(imp);
            if (impName !== undefined && FS_READ_METHODS.has(impName))
              readAliases.add(name);
            if (impName !== undefined && FS_DIR_METHODS.has(impName))
              readdirAliases.add(name);
          }
        }
      } else if (src === "node:path" || src === "path") {
        for (const s of specs) {
          const name = asNode(s["local"])?.["name"];
          if (typeof name !== "string") continue;
          if (
            s.type === "ImportNamespaceSpecifier" ||
            s.type === "ImportDefaultSpecifier"
          )
            pathAliases.add(name);
          if (s.type === "ImportSpecifier") {
            const imp = asNode(s["imported"]);
            const impName =
              typeof imp?.["name"] === "string" ? imp["name"] : strLiteral(imp);
            if (impName === "join") joinAliases.add(name);
            if (impName === "resolve") resolveAliases.add(name);
          }
        }
      } else if (src === "node:url" || src === "url") {
        for (const s of specs) {
          const name = asNode(s["local"])?.["name"];
          const imp = asNode(s["imported"]);
          const impName =
            typeof imp?.["name"] === "string" ? imp["name"] : strLiteral(imp);
          if (typeof name === "string" && impName === "fileURLToPath")
            fileUrlAliases.add(name);
        }
      } else {
        const resolvedMod = resolveRelativeModule(file, src, tree);
        if (resolvedMod !== undefined && tree !== undefined) {
          if (!PRODUCTION_SOURCE.test(resolvedMod)) {
            if (specs.length === 0) {
              importedByModule.set(resolvedMod, "all");
            } else {
              for (const s of specs) {
                if (s["importKind"] === "type") continue;
                if (
                  s.type === "ImportNamespaceSpecifier" ||
                  s.type === "ImportDefaultSpecifier"
                ) {
                  importedByModule.set(resolvedMod, "all");
                } else if (s.type === "ImportSpecifier") {
                  const imp = asNode(s["imported"]);
                  const impName =
                    typeof imp?.["name"] === "string"
                      ? imp["name"]
                      : strLiteral(imp);
                  if (impName !== undefined) {
                    const existing = importedByModule.get(resolvedMod);
                    if (existing !== "all") {
                      const next = existing ?? new Set<string>();
                      next.add(impName);
                      importedByModule.set(resolvedMod, next);
                    }
                  }
                }
              }
            }
          }
          const ex = extractModuleExports(
            resolvedMod,
            tree.read(resolvedMod),
            tree
          );
          for (const s of specs) {
            if (s.type !== "ImportSpecifier") continue;
            const localName = asNode(s["local"])?.["name"];
            const imp = asNode(s["imported"]);
            const impName =
              typeof imp?.["name"] === "string" ? imp["name"] : strLiteral(imp);
            if (typeof localName !== "string" || impName === undefined)
              continue;
            const init = ex.initializers.get(impName);
            if (init !== undefined) {
              const values = extractStringArray(init, makeScope(), tree);
              if (values !== undefined) rootScope.arrs.set(localName, values);
              const call = calleeName(asNode(init["callee"]));
              const args = asNodes(init["arguments"]);
              const url = call?.name === "fileURLToPath" ? args[0] : init;
              const parts = asNodes(url?.["arguments"]);
              const first = strLiteral(parts[0]);
              if (
                url?.type === "NewExpression" &&
                first !== undefined &&
                isImportMetaProp(parts[1], "url")
              )
                rootScope.paths.set(
                  localName,
                  resolveRelativeToFile(resolvedMod, first)
                );
              if (
                (call?.name === "resolve" || call?.name === "join") &&
                isImportMetaProp(args[0], "dirname")
              ) {
                const tail = Arr.flatMap(args.slice(1), (a) => {
                  const value = strLiteral(a);
                  return value === undefined ? [] : [value];
                });
                if (tail.length === args.length - 1)
                  rootScope.paths.set(
                    localName,
                    combineRepoPath(posix.dirname(resolvedMod), tail)
                  );
              }
            }
            const strVal = ex.strs.get(impName);
            if (strVal !== undefined) rootScope.strs.set(localName, strVal);
            const objVal = ex.objFields.get(impName);
            if (objVal !== undefined)
              for (const [k, v] of objVal)
                rootScope.objFields.set(`${localName}.${k}`, v);
            const nestedVal = ex.objNestedArrFields.get(impName);
            if (nestedVal !== undefined)
              for (const [k, v] of nestedVal)
                rootScope.objNestedArrFields.set(`${localName}.${k}`, v);
          }
        }
      }
    }
    for (const [resolved, names] of importedByModule)
      imports.push({ resolved, names });
  };

  const registerHelperOrWalker = (
    name: string,
    fn: AstNode,
    scope: Scope
  ): boolean => {
    const params = asNodes(fn["params"]);
    if (params.length !== 1) return false;
    const paramName =
      params[0]?.type === "Identifier" ? params[0]["name"] : undefined;
    if (typeof paramName !== "string") return false;
    const body = asNode(fn["body"]);
    if (body === undefined) return false;

    const findCallArg = (
      n: AstNode,
      methods: ReadonlySet<string>,
      aliases: ReadonlySet<string>
    ): AstNode | undefined => {
      if (n.type === "CallExpression") {
        const callee = calleeName(asNode(n["callee"]));
        if (callee !== undefined) {
          const hit =
            (callee.obj !== undefined &&
              fsAliases.has(callee.obj) &&
              methods.has(callee.name)) ||
            (callee.obj === undefined && aliases.has(callee.name));
          if (hit) return asNodes(n["arguments"])[0];
        }
        for (const a of asNodes(n["arguments"])) {
          const found = findCallArg(a, methods, aliases);
          if (found !== undefined) return found;
        }
      }
      for (const [k, v] of R.toEntries(n)) {
        if (k === "loc" || k === "start" || k === "end" || k === "extra")
          continue;
        if (Arr.isArray(v)) {
          for (const item of v) {
            if (isNode(item)) {
              const found = findCallArg(item, methods, aliases);
              if (found !== undefined) return found;
            }
          }
        } else if (isNode(v)) {
          const found = findCallArg(v, methods, aliases);
          if (found !== undefined) return found;
        }
      }
      return undefined;
    };

    const dirArg = findCallArg(body, FS_DIR_METHODS, readdirAliases);
    if (dirArg !== undefined) {
      const inner = makeScope(scope);
      inner.strs.set(paramName, "__dir__");
      const probed = evalPath(dirArg, inner);
      if (probed?.kind === "exact" && Str.endsWith("__dir__")(probed.rel)) {
        const baseRel = posix.dirname(probed.rel);
        scope.dirWalkers.set(name, {
          param: paramName,
          baseRel: baseRel === "." ? "" : baseRel,
        });
        return true;
      }
    }

    const unwrappedBody = unwrapExpr(body);
    if (unwrappedBody === undefined) return false;
    const findDirectReadArg = (n: AstNode): AstNode | undefined => {
      if (n.type === "CallExpression") {
        const callee = calleeName(asNode(n["callee"]));
        if (callee !== undefined) {
          const isRead =
            (callee.obj !== undefined &&
              fsAliases.has(callee.obj) &&
              FS_READ_METHODS.has(callee.name)) ||
            (callee.obj === undefined && readAliases.has(callee.name));
          if (isRead) return asNodes(n["arguments"])[0];
        }
        for (const a of asNodes(n["arguments"])) {
          const hit = findDirectReadArg(a);
          if (hit !== undefined) return hit;
        }
      }
      return undefined;
    };
    const arg0 = findDirectReadArg(unwrappedBody);
    if (arg0 === undefined) return false;
    const probeScope = makeScope(scope);
    probeScope.strs.set(paramName, "__probe__");
    const probed = evalPath(arg0, probeScope);
    if (probed === undefined || probed.kind === "external") return false;
    const render = (val: string): PathVal => {
      const inner = makeScope(scope);
      inner.strs.set(paramName, val);
      return (
        evalPath(arg0, inner) ?? {
          kind: "unresolved",
          reason: `cannot resolve helper ${name}(${encodeUnknownJson(val)})`,
        }
      );
    };
    scope.helpers.set(name, { param: paramName, render });
    return true;
  };

  const bindPattern = (scope: Scope, pattern: AstNode): void => {
    for (const prop of asNodes(pattern["properties"])) {
      const name = asNode(prop["value"])?.["name"];
      if (typeof name === "string") shadowName(scope, name);
    }
  };
  const walk = (node: unknown, scope: Scope): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, scope);
      return;
    }
    if (!isNode(node)) return;

    if (
      node.type === "ArrowFunctionExpression" ||
      node.type === "FunctionExpression" ||
      node.type === "FunctionDeclaration"
    ) {
      const fnScope = makeScope(scope);
      for (const p of asNodes(node["params"])) {
        if (p.type === "Identifier" && typeof p["name"] === "string")
          shadowName(fnScope, p["name"]);
        else if (p.type === "ObjectPattern") bindPattern(fnScope, p);
        else if (p.type === "AssignmentPattern") {
          const left = asNode(p["left"]);
          if (left?.type === "Identifier" && typeof left["name"] === "string")
            shadowName(fnScope, left["name"]);
        }
      }
      walk(node["body"], fnScope);
      return;
    }

    if (node.type === "BlockStatement") {
      const blockScope = makeScope(scope);
      for (const stmt of asNodes(node["body"])) walk(stmt, blockScope);
      return;
    }

    if (node.type === "ForOfStatement") {
      const loopScope = makeScope(scope);
      const left = asNode(node["left"]);
      const right = asNode(node["right"]);
      if (left?.type === "VariableDeclaration") {
        const d = asNodes(left["declarations"])[0];
        const id = asNode(d?.["id"]);
        if (id?.type === "Identifier" && typeof id["name"] === "string")
          shadowName(loopScope, id["name"]);
        bindIterable(id, right, loopScope);
      }
      walk(right, scope);
      walk(node["body"], loopScope);
      return;
    }

    if (node.type === "VariableDeclarator") {
      const id = asNode(node["id"]);
      const init = unwrapExpr(asNode(node["init"]));
      if (id?.type === "Identifier" && typeof id["name"] === "string") {
        const name = id["name"];
        shadowName(scope, name);
        if (init !== undefined) {
          if (init.type === "ArrowFunctionExpression") {
            const body = asNode(init["body"]);
            if (
              body?.type === "CallExpression" &&
              calleeName(asNode(body["callee"]))?.name === "join" &&
              Arr.some(asNodes(body["arguments"]), (a) =>
                Str.includes(".lake/")(strLiteral(a) ?? "")
              )
            )
              builtPaths.add(name);
          }
          const pVal = evalPath(init, scope);
          if (pVal !== undefined && pVal.kind !== "unresolved")
            scope.paths.set(name, pVal);
          if (
            pVal?.kind === "unresolved" ||
            (pVal === undefined && environmentPath(init))
          ) {
            scope.paths.set(name, {
              kind: "unresolved",
              reason: "dynamic filesystem path",
            });
          }
          const sVal = strLiteral(init);
          if (sVal !== undefined) scope.strs.set(name, sVal);
          const aVal = extractStringArray(init, scope, tree);
          if (aVal !== undefined) scope.arrs.set(name, aVal);
          const dirArr = evalReaddirCall(init, scope, evalPath);
          if (dirArr !== undefined) scope.dirArrays.set(name, dirArr);
          const mRef = findManifestRef(init, scope);
          if (mRef !== undefined) {
            scope.manifestRefs.set(name, mRef);
            if (mRef.field !== "" && mRef.key === "__keys__") {
              const keys = readJsonPaths(
                tree,
                mRef.file,
                mRef.field,
                "__keys__"
              );
              if (keys !== undefined) scope.arrs.set(name, keys);
            }
          }
          if (
            init.type === "MemberExpression" &&
            init["computed"] === true &&
            asNode(init["object"])?.type === "Identifier"
          ) {
            const objName = String(asNode(init["object"])?.["name"]);
            const nested = lookupObjNestedArrField(scope, `${objName}.file`);
            if (nested !== undefined)
              scope.objArrFields.set(`${name}.file`, nested);
          }
          if (init.type === "ObjectExpression") {
            for (const prop of asNodes(init["properties"])) {
              if (prop.type !== "ObjectProperty") continue;
              const k = propKey(prop);
              const v = strLiteral(asNode(prop["value"]));
              if (k !== undefined && v !== undefined)
                scope.objFields.set(`${name}.${k}`, v);
            }
          }
          const objFields = extractObjArrayFields(init, scope.strs);
          if (objFields !== undefined)
            for (const [k, vals] of objFields)
              scope.objArrFields.set(`${name}.${k}`, vals);
          if (
            (init.type === "ArrowFunctionExpression" ||
              init.type === "FunctionExpression") &&
            registerHelperOrWalker(name, init, scope)
          )
            return;
        }
      } else if (id?.type === "ObjectPattern" && init !== undefined) {
        bindPattern(scope, id);
        if (init.type === "Identifier" && typeof init["name"] === "string") {
          const srcName = init["name"];
          const mRef = lookupManifestRef(scope, srcName);
          for (const prop of asNodes(id["properties"])) {
            if (prop.type !== "ObjectProperty") continue;
            const k = propKey(prop);
            const vNode = asNode(prop["value"]);
            const vName =
              vNode?.type === "Identifier" && typeof vNode["name"] === "string"
                ? vNode["name"]
                : undefined;
            if (k !== undefined && vName !== undefined) {
              const f = lookupObjField(scope, `${srcName}.${k}`);
              if (f !== undefined) scope.strs.set(vName, f);
              const af = lookupObjArrField(scope, `${srcName}.${k}`);
              if (af !== undefined) scope.arrs.set(vName, af);
              if (mRef !== undefined)
                scope.manifestRefs.set(vName, { ...mRef, field: k });
            }
          }
        }
      }
      walk(init, scope);
      return;
    }

    if (node.type === "CallExpression") {
      const callee = calleeName(asNode(node["callee"]));
      const args = asNodes(node["arguments"]);
      if (callee !== undefined) {
        const isRead =
          (callee.obj !== undefined &&
            fsAliases.has(callee.obj) &&
            FS_READ_METHODS.has(callee.name)) ||
          (callee.obj === undefined && readAliases.has(callee.name));
        const isDir =
          (callee.obj !== undefined &&
            fsAliases.has(callee.obj) &&
            FS_DIR_METHODS.has(callee.name)) ||
          (callee.obj === undefined && readdirAliases.has(callee.name));
        if ((isRead || isDir) && args[0] !== undefined) {
          const val = evalPath(args[0], scope);
          const call = callee.name;
          const kind = isDir ? "dir" : "file";
          const relative = resolveStrings(args[0], scope, tree);
          if (relative !== undefined) {
            for (const path of relative) {
              const rel = normalizeRepoRel(path);
              if (
                rel !== undefined &&
                (val?.kind !== "exact" || val.rel !== rel)
              )
                recordPath(kind, { kind: "exact", rel }, nodeLine(node), call);
            }
          }
          if (
            val === undefined &&
            relative === undefined &&
            (environmentPath(args[0]) ||
              args[0].type === "CallExpression" ||
              args[0].type === "TemplateLiteral")
          ) {
            unresolved.push({
              line: nodeLine(node),
              call,
              reason: "unknown filesystem expression",
            });
          }
          if (val !== undefined) {
            const optsNode = args[1];
            const isRecursive =
              optsNode?.type === "ObjectExpression" &&
              Arr.some(
                asNodes(optsNode["properties"]),
                (p) =>
                  p.type === "ObjectProperty" &&
                  propKey(p) === "recursive" &&
                  asNode(p["value"])?.["value"] === true
              );
            const opts = isDir
              ? {
                  nonRecursive: !isRecursive,
                  dotFilter: false,
                }
              : undefined;
            recordPath(
              isDir ? "dir" : "file",
              val,
              nodeLine(node),
              `${callee.obj !== undefined ? `${callee.obj}.` : ""}${callee.name}`,
              opts
            );
          }
        }
        if (
          callee.obj === undefined &&
          callee.name === "describeRustSuite" &&
          args[0]?.type === "ObjectExpression"
        ) {
          for (const prop of asNodes(args[0]["properties"])) {
            if (prop.type !== "ObjectProperty") continue;
            if (asNode(prop["key"])?.["name"] !== "suite") continue;
            const target = strLiteral(asNode(prop["value"]));
            if (target !== undefined) {
              const info = rustTargetInfo(target);
              if (info !== undefined)
                rustTargets.push({
                  line: nodeLine(node),
                  target: info.target,
                  crateSrcRoots: info.crateSrcRoots,
                  call: `describeRustSuite(${target})`,
                });
              else
                unresolved.push({
                  line: nodeLine(node),
                  call: `describeRustSuite(${target})`,
                  reason: `unknown Cargo target ${target}`,
                });
            } else {
              unresolved.push({
                line: nodeLine(node),
                call: "describeRustSuite",
                reason: "non-literal Cargo target suite name",
              });
            }
          }
        }
        if (
          callee.obj === undefined &&
          callee.name === "exhaustive" &&
          args[0]?.type === "ObjectExpression"
        ) {
          const props = asNodes(args[0]["properties"]);
          const axesProp = Option.getOrUndefined(
            Arr.findFirst(
              props,
              (p) => p.type === "ObjectProperty" && propKey(p) === "axes"
            )
          );
          const propFn = asNode(
            Option.getOrUndefined(
              Arr.findFirst(
                props,
                (p) => p.type === "ObjectProperty" && propKey(p) === "prop"
              )
            )?.["value"]
          );
          const axesObj = asNode(axesProp?.["value"]);
          if (
            axesObj?.type === "ObjectExpression" &&
            (propFn?.type === "ArrowFunctionExpression" ||
              propFn?.type === "FunctionExpression")
          ) {
            const cbScope = makeScope(scope);
            const param0 = asNodes(propFn["params"])[0];
            if (param0?.type === "ObjectPattern") {
              for (const ax of asNodes(axesObj["properties"])) {
                if (ax.type !== "ObjectProperty") continue;
                const axKey = propKey(ax);
                const axVal = unwrapExpr(asNode(ax["value"]));
                if (axKey === undefined || axVal === undefined) continue;
                const pat = Option.getOrUndefined(
                  Arr.findFirst(
                    asNodes(param0["properties"]),
                    (p) => p.type === "ObjectProperty" && propKey(p) === axKey
                  )
                );
                const valNode = asNode(pat?.["value"]);
                if (
                  valNode?.type === "ObjectPattern" &&
                  axVal.type === "Identifier" &&
                  typeof axVal["name"] === "string"
                ) {
                  for (const sub of asNodes(valNode["properties"])) {
                    if (sub.type !== "ObjectProperty") continue;
                    const sk = propKey(sub);
                    const sv = asNode(sub["value"]);
                    if (sk !== undefined && typeof sv?.["name"] === "string") {
                      const arr = lookupObjArrField(
                        scope,
                        `${axVal["name"]}.${sk}`
                      );
                      if (arr !== undefined) cbScope.arrs.set(sv["name"], arr);
                    }
                  }
                } else if (
                  valNode?.type === "Identifier" &&
                  typeof valNode["name"] === "string"
                ) {
                  bindIterable(valNode, axVal, cbScope);
                }
              }
            }
            walk(propFn["body"], cbScope);
            return;
          }
        }
        if (callee.obj === undefined && args.length === 1) {
          const walker = lookupDirWalker(scope, callee.name);
          if (walker !== undefined && args[0] !== undefined) {
            const vals = resolveStrings(args[0], scope, tree);
            if (vals === undefined)
              unresolved.push({
                line: nodeLine(node),
                call: `${callee.name}(...)`,
                reason: `non-literal directory passed to walker ${callee.name}`,
              });
            else
              for (const v of vals)
                recordPath(
                  "dir",
                  combineRepoPath(walker.baseRel, [v]),
                  nodeLine(node),
                  `${callee.name}(${encodeUnknownJson(v)})`
                );
          }
          const tpl = lookupHelper(scope, callee.name);
          if (tpl !== undefined && args[0] !== undefined) {
            const vals = resolveStrings(args[0], scope, tree);
            if (vals === undefined)
              unresolved.push({
                line: nodeLine(node),
                call: `${callee.name}(...)`,
                reason: `non-literal argument to file-reading helper ${callee.name}`,
              });
            else
              for (const v of vals)
                recordPath(
                  "file",
                  tpl.render(v),
                  nodeLine(node),
                  `${callee.name}(${encodeUnknownJson(v)})`
                );
          }
        }
        if (callee.name === "filter" && args.length >= 1) {
          const val = evalReaddirCall(node, scope, evalPath);
          if (val !== undefined && hasDotFilter(node)) {
            dirs.push({
              line: nodeLine(node),
              rel: val,
              nonRecursive: true,
              dotFilter: true,
              call: "readdirSync.filter",
            });
            return;
          }
        }
        if (
          (callee.name === "map" ||
            callee.name === "flatMap" ||
            callee.name === "filter" ||
            callee.name === "forEach") &&
          args.length >= 1
        ) {
          if (
            args.length === 2 &&
            args[1]?.type === "Identifier" &&
            typeof args[1]["name"] === "string"
          ) {
            const walker = lookupDirWalker(scope, args[1]["name"]);
            if (walker !== undefined) {
              const vals =
                extractStringArray(args[0], scope, tree) ??
                resolveStrings(args[0], scope, tree);
              if (vals === undefined)
                unresolved.push({
                  line: nodeLine(node),
                  call: `${callee.name}(..., ${args[1]["name"]})`,
                  reason: `non-literal directory list passed to walker ${args[1]["name"]}`,
                });
              else
                for (const v of vals)
                  recordPath(
                    "dir",
                    combineRepoPath(walker.baseRel, [v]),
                    nodeLine(node),
                    `${args[1]["name"]}(${encodeUnknownJson(v)})`
                  );
              return;
            }
          }
          const cb =
            args.length >= 2 &&
            (args[1]?.type === "ArrowFunctionExpression" ||
              args[1]?.type === "FunctionExpression")
              ? args[1]
              : args[0];
          const srcExpr =
            args.length >= 2
              ? args[0]
              : asNode(asNode(node["callee"])?.["object"]);
          if (
            cb?.type === "ArrowFunctionExpression" ||
            cb?.type === "FunctionExpression"
          ) {
            const cbScope = makeScope(scope);
            const param0 = asNodes(cb["params"])[0];
            if (param0 !== undefined && srcExpr !== undefined)
              bindIterable(param0, srcExpr, cbScope);
            walk(srcExpr, scope);
            walk(cb["body"], cbScope);
            return;
          }
        }
      }
    }

    if (node.type === "ObjectExpression") {
      const props = asNodes(node["properties"]);
      const hasFiles = Arr.some(
        props,
        (p) => p.type === "ObjectProperty" && propKey(p) === "files"
      );
      const hasSymlinks = Arr.some(
        props,
        (p) => p.type === "ObjectProperty" && propKey(p) === "symlinks"
      );
      if (hasFiles && hasSymlinks) {
        const readProp = Option.getOrUndefined(
          Arr.findFirst(
            props,
            (p) => p.type === "ObjectProperty" && propKey(p) === "read"
          )
        );
        const readFn = unwrapExpr(asNode(readProp?.["value"]));
        const readParam =
          readFn?.type === "ArrowFunctionExpression" &&
          asNodes(readFn["params"]).length === 1 &&
          asNodes(readFn["params"])[0]?.type === "Identifier"
            ? String(asNodes(readFn["params"])[0]?.["name"])
            : undefined;
        const readBody = unwrapExpr(asNode(readFn?.["body"]));
        const readArg0 =
          readBody?.type === "CallExpression" &&
          (() => {
            const c = calleeName(asNode(readBody["callee"]));
            return c !== undefined && FS_READ_METHODS.has(c.name);
          })()
            ? unwrapExpr(asNodes(readBody["arguments"])[0])
            : undefined;
        const readsOwnParam =
          readParam !== undefined &&
          readArg0?.type === "CallExpression" &&
          asNodes(readArg0["arguments"]).length === 2 &&
          asNodes(readArg0["arguments"])[1]?.type === "Identifier" &&
          asNodes(readArg0["arguments"])[1]?.["name"] === readParam;
        if (readsOwnParam) {
          for (const p of props) {
            if (p.type !== "ObjectProperty") continue;
            if (propKey(p) === "read") continue;
            walk(p["value"], scope);
          }
          return;
        }
      }
    }

    for (const [key, value] of R.toEntries(node)) {
      if (key === "loc" || key === "start" || key === "end" || key === "extra")
        continue;
      walk(value, scope);
    }
  };

  const program = asNode(ast["program"]);
  const topBody = asNodes(program?.["body"]);
  collectImports(topBody);
  const reachable = reachableTopLevelNames(ast, onlyExports);
  for (const stmt of topBody) {
    if (stmt.type === "ImportDeclaration") continue;
    if (reachable !== "all") {
      const inner =
        stmt.type === "ExportNamedDeclaration"
          ? asNode(stmt["declaration"])
          : stmt;
      if (inner?.type === "FunctionDeclaration") {
        const id = asNode(inner["id"]);
        if (typeof id?.["name"] !== "string" || !reachable.has(id["name"]))
          continue;
      } else if (inner?.type === "VariableDeclaration") {
        const keep = Arr.some(asNodes(inner["declarations"]), (d) => {
          const id = asNode(d["id"]);
          return typeof id?.["name"] === "string" && reachable.has(id["name"]);
        });
        if (!keep) continue;
      }
    }
    walk(stmt, rootScope);
  }
  return { files, dirs, rustTargets, imports, unresolved };
};

const isDeclaredForSuite = ({
  target,
  suite,
  runtime,
}: {
  readonly target: string;
  readonly suite: FormalSuite;
  readonly runtime: RuntimeDependents;
}): boolean => {
  if (target === suite.path) return true;
  if (suite.inputs.has(target)) return true;
  if (suite.closure?.has(target) === true) return true;
  if (runtimeSuitesForFile({ file: target, runtime }).has(suite.path))
    return true;
  if (isGlobalTrigger(target)) return true;
  return false;
};

const isDirCoveredForSuite = ({
  dir,
  suite,
  tree,
  runtime,
  nonRecursive = false,
  dotFilter = false,
}: {
  readonly dir: string;
  readonly suite: FormalSuite;
  readonly tree: SourceTree;
  readonly runtime: RuntimeDependents;
  readonly nonRecursive?: boolean;
  readonly dotFilter?: boolean;
}): boolean => {
  const prefix = dir === "" ? "" : `${dir}/`;
  if (isGlobalTrigger(prefix)) return true;
  const matchedFiles = Arr.filter([...tree.files], (file) => {
    if (prefix !== "" && !Str.startsWith(prefix)(file)) return false;
    if (nonRecursive) {
      const rest = prefix === "" ? file : Str.slice(prefix.length)(file);
      if (Str.includes("/")(rest)) return false;
      if (dotFilter && !Str.includes(".")(rest)) return false;
    }
    return true;
  });
  if (matchedFiles.length === 0) return false;
  return Arr.every(matchedFiles, (file) =>
    isDeclaredForSuite({ target: file, suite, runtime })
  );
};

export const auditRuntimeInputs = ({
  suites,
  tree,
  runtime = deriveRuntimeDependents({ tree, suites }),
  specsRaw,
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly tree: SourceTree;
  readonly runtime?: RuntimeDependents;
  readonly specsRaw?: unknown;
}): ReadonlyArray<RuntimeAuditProblem> => {
  const problems: Array<RuntimeAuditProblem> = [];
  const coversBySuite = new Map<string, ReadonlyArray<string>>();
  if (isUnknownRecord(specsRaw)) {
    const mbt = Option.getOrUndefined(R.get(specsRaw, "mbt"));
    if (isUnknownRecord(mbt)) {
      for (const [suitePath, entry] of R.toEntries(mbt)) {
        if (isUnknownRecord(entry)) {
          const covers = Option.getOrUndefined(R.get(entry, "covers"));
          if (Arr.isArray(covers))
            coversBySuite.set(
              suitePath,
              Arr.filter(
                covers,
                (item): item is string => typeof item === "string"
              )
            );
        }
      }
    }
  }

  for (const suite of suites) {
    const covers = coversBySuite.get(suite.path) ?? [...suite.inputs];
    for (const cover of covers) {
      if (isUnsafePath(cover) || !tree.files.has(cover)) {
        problems.push({
          suite: suite.path,
          file: "specs.json",
          line: 1,
          kind: "stale-cover",
          target: cover,
          detail: `declared cover ${cover} does not exist in tracked repo files`,
          suggest: `remove or update ${cover} in mbt["${suite.path}"].covers`,
        });
      }
    }

    const seenProblems = new Set<string>();
    const pushProblem = (p: RuntimeAuditProblem): void => {
      const key = `${p.kind}:${p.file}:${String(p.line)}:${p.target}`;
      if (seenProblems.has(key)) return;
      seenProblems.add(key);
      problems.push(p);
    };

    const visitedFiles = new Map<string, ReadonlySet<string> | "all">();
    const queue: Array<{
      readonly file: string;
      readonly names: ReadonlySet<string> | "all";
    }> = [];
    if (tree.files.has(suite.path) && CODE_FILE.test(suite.path))
      queue.push({ file: suite.path, names: "all" });

    while (queue.length > 0) {
      const item = queue.shift();
      if (item === undefined) break;
      const prev = visitedFiles.get(item.file);
      if (prev === "all") continue;
      let nextNames: ReadonlySet<string> | "all" = item.names;
      if (prev !== undefined && item.names !== "all") {
        const merged = new Set(prev);
        let grew = false;
        for (const n of item.names) {
          if (!merged.has(n)) {
            merged.add(n);
            grew = true;
          }
        }
        if (!grew) continue;
        nextNames = merged;
      }
      visitedFiles.set(item.file, nextNames);

      const uses = extractSourceRuntimeUses({
        file: item.file,
        source: tree.read(item.file),
        tree,
        onlyExports: nextNames,
      });
      for (const imp of uses.imports)
        if (tree.files.has(imp.resolved))
          queue.push({ file: imp.resolved, names: imp.names });

      for (const use of uses.files) {
        if (!tree.files.has(use.rel)) continue;
        if (isDeclaredForSuite({ target: use.rel, suite, runtime })) continue;
        pushProblem({
          suite: suite.path,
          file: item.file,
          line: use.line,
          kind: "undeclared",
          target: use.rel,
          detail: `${use.call} reads tracked file ${use.rel}`,
          suggest: `add "${use.rel}" to mbt["${suite.path}"].covers or derive it in select-shards.ts`,
        });
      }
      for (const use of uses.dirs) {
        if (
          isDirCoveredForSuite({
            dir: use.rel,
            suite,
            tree,
            runtime,
            ...(use.nonRecursive === undefined
              ? {}
              : { nonRecursive: use.nonRecursive }),
            ...(use.dotFilter === undefined
              ? {}
              : { dotFilter: use.dotFilter }),
          })
        )
          continue;
        pushProblem({
          suite: suite.path,
          file: item.file,
          line: use.line,
          kind: "undeclared",
          target: use.rel,
          detail: `${use.call} lists tracked directory ${use.rel || "."}`,
          suggest: `derive directory ${use.rel || "."} in select-shards.ts or declare every file in it`,
        });
      }
      for (const rt of uses.rustTargets) {
        if (!tree.files.has(rt.target)) {
          pushProblem({
            suite: suite.path,
            file: item.file,
            line: rt.line,
            kind: "unresolved",
            target: rt.target,
            detail: `missing target for ${rt.call}`,
            suggest: `restore ${rt.target} and declare it in mbt["${suite.path}"].covers`,
          });
          continue;
        }
        for (const dep of rustTargetClosure({
          tree,
          targetFile: rt.target,
          crateSrcRoots: rt.crateSrcRoots,
        })) {
          if (isDeclaredForSuite({ target: dep, suite, runtime })) continue;
          pushProblem({
            suite: suite.path,
            file: item.file,
            line: rt.line,
            kind: "undeclared",
            target: dep,
            detail: `${rt.call} compiles or embeds ${dep}`,
            suggest: `add "${dep}" to mbt["${suite.path}"].covers or derive it in select-shards.ts`,
          });
        }
      }
      for (const use of uses.unresolved) {
        pushProblem({
          suite: suite.path,
          file: item.file,
          line: use.line,
          kind: "unresolved",
          target: use.call,
          detail: use.reason,
          suggest: `resolve the path statically or declare the target files in mbt["${suite.path}"].covers`,
        });
      }
    }

    for (const input of suite.inputs) {
      if (Str.endsWith(".lean")(input) && tree.files.has(input)) {
        for (const dep of leanImportClosure({ tree, rootFile: input })) {
          if (isDeclaredForSuite({ target: dep, suite, runtime })) continue;
          pushProblem({
            suite: suite.path,
            file: input,
            line: 1,
            kind: "undeclared",
            target: dep,
            detail: `Lean file ${input} imports ${dep}`,
            suggest: `add "${dep}" to mbt["${suite.path}"].covers or derive it in select-shards.ts`,
          });
        }
      }
    }
  }
  return problems;
};

const walkRepoDisk = (root: string, rel = ""): ReadonlyArray<string> => {
  const dir = rel === "" ? root : join(root, rel);
  const out: Array<string> = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === ".git" || entry.name === "node_modules") continue;
    const child = rel === "" ? entry.name : `${rel}/${entry.name}`;
    if (entry.isDirectory()) out.push(...walkRepoDisk(root, child));
    else if (entry.isFile()) out.push(child);
  }
  return out;
};

const loadRepoTree = (root: string): SourceTree => {
  const rawList = execFileSync("git", ["ls-files", "-z"], {
    cwd: root,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  const listed = Arr.filter(
    Str.split(rawList, "\0"),
    (entry) => entry.length > 0
  );
  const files = new Set(listed.length > 0 ? listed : walkRepoDisk(root));
  const cache = new Map<string, string>();
  return {
    files,
    symlinks: new Set(),
    read: (file) => {
      const hit = cache.get(file);
      if (hit !== undefined) return hit;
      const text = readFileSync(join(root, file), "utf8");
      cache.set(file, text);
      return text;
    },
  };
};

export const checkRuntimeInputs = ({
  root,
}: {
  readonly root: string;
}): RuntimeCheckResult => {
  const tree = loadRepoTree(root);
  const specsRaw = decodeUnknownJson(tree.read("specs.json"));
  const parsed = parseFormalSuites(specsRaw);
  const suites = tree.files.has("tsconfig.json")
    ? closeFormalSuites({ suites: parsed, tree })
    : parsed;
  const runtime = deriveRuntimeDependents({ tree, suites });
  const problems = auditRuntimeInputs({ suites, tree, runtime, specsRaw });
  return {
    ok: problems.length === 0,
    summary:
      problems.length === 0
        ? `runtime inputs: ${String(suites.length)} suites checked, 0 problems`
        : `runtime inputs: ${String(problems.length)} problems across ${String(new Set(Arr.map(problems, (p) => p.suite)).size)} suites`,
    problems,
  };
};

if (
  process.argv[1] !== undefined &&
  Str.endsWith("specs-anchor-runtime.ts")(process.argv[1])
) {
  const targetRoot =
    process.argv[2] ?? fileURLToPath(new URL("../../..", import.meta.url));
  const verdict = checkRuntimeInputs({ root: targetRoot });
  process.stdout.write(`${verdict.summary}\n`);
  if (!verdict.ok) {
    for (const problem of verdict.problems)
      process.stdout.write(
        `runtime inputs: [${problem.kind}] ${problem.suite} @ ${problem.file}:${String(problem.line)} (${problem.target}): ${problem.detail}; ${problem.suggest}\n`
      );
    process.exitCode = 1;
  }
}
