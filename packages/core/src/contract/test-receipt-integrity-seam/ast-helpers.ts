import type { ParserOptions, ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import type {
  GlobalOrMockMutationKind,
  TeardownHookKind,
  TeardownResetKind,
  TestSourceMutationHit,
  TestSourceResetHit,
} from "./schema.ts";

export type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };

export const isRec = (v: unknown): v is Record<string, AstVal> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const strProp = (v: unknown, k: string): string | null => {
  if (!isRec(v)) return null;
  const x = v[k];
  return typeof x === "string" ? x : null;
};

export const lineOf = (node: unknown): number => {
  if (!isRec(node)) return 1;
  const loc = node["loc"];
  if (!isRec(loc)) return 1;
  const start = loc["start"];
  return isRec(start) && typeof start["line"] === "number" ? start["line"] : 1;
};

export const unwrapExpr = (node: unknown): unknown => {
  let cur = node;
  while (isRec(cur)) {
    const t = cur["type"];
    if (
      t === "ParenthesizedExpression" ||
      t === "TSAsExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "TSNonNullExpression" ||
      t === "TSTypeAssertion" ||
      t === "ChainExpression"
    ) {
      cur = cur["expression"];
      continue;
    }
    break;
  }
  return cur;
};

const propKeyName = (
  node: unknown,
  computed: boolean
): string | null => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return null;
  if (!computed && inner["type"] === "Identifier")
    return strProp(inner, "name");
  if (inner["type"] === "Literal" && typeof inner["value"] === "string")
    return inner["value"];
  if (inner["type"] === "StringLiteral" && typeof inner["value"] === "string")
    return inner["value"];
  return null;
};

export const memberPath = (node: unknown): ReadonlyArray<string> | null => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return null;
  if (inner["type"] === "Identifier") {
    const name = strProp(inner, "name");
    return name === null ? null : [name];
  }
  if (inner["type"] !== "MemberExpression") return null;
  const obj = memberPath(inner["object"]);
  if (obj === null) return null;
  const prop = propKeyName(inner["property"], inner["computed"] === true);
  return prop === null ? [...obj, "*"] : [...obj, prop];
};

export const isGlobalRoot = (name: string): boolean =>
  name === "globalThis" || name === "global";

export const isGlobalObjectExpr = (node: unknown): boolean => {
  const p = memberPath(node);
  return p !== null && p.length === 1 && isGlobalRoot(p[0] ?? "");
};

export const isProcessExpr = (node: unknown): boolean => {
  const p = memberPath(node);
  if (p === null) return false;
  return (
    (p.length === 1 && p[0] === "process") ||
    (p.length === 2 && isGlobalRoot(p[0] ?? "") && p[1] === "process")
  );
};

export const isProcessEnvExpr = (node: unknown): boolean => {
  const p = memberPath(node);
  if (p === null) return false;
  return (
    (p.length === 2 && p[0] === "process" && p[1] === "env") ||
    (p.length === 3 &&
      isGlobalRoot(p[0] ?? "") &&
      p[1] === "process" &&
      p[2] === "env")
  );
};

export const IDENT_SEG = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;

export const formatSegment = (part: string): string =>
  IDENT_SEG.test(part) ? `.${part}` : `[${canonicalJson(part)}]`;

const formatStaticPath = (
  prefix: string,
  rest: ReadonlyArray<string>
): string | null => {
  if (rest.length === 0) return null;
  let out = prefix;
  for (const part of rest) {
    if (part === "*") return null;
    out += formatSegment(part);
  }
  return out;
};

const pathsOverlap = (a: string, b: string): boolean =>
  a === b ||
  Str.startsWith(`${b}.`)(a) ||
  Str.startsWith(`${b}[`)(a) ||
  Str.startsWith(`${a}.`)(b) ||
  Str.startsWith(`${a}[`)(b);

const suiteCovers = (
  hookSuite: string,
  mutationSuite: string
): boolean =>
  hookSuite === "" ||
  mutationSuite === hookSuite ||
  Str.startsWith(`${hookSuite}/`)(mutationSuite);

type GlobalMemberTarget = {
  readonly kind: "global-assign" | "process-env-assign";
  readonly target: string | null;
};

export const targetOfGlobalMember = (
  node: unknown
): GlobalMemberTarget | null => {
  const p = memberPath(node);
  if (p === null || p.length < 2) return null;
  const head = p[0] ?? "";
  if (head === "process" && p[1] === "env") {
    return {
      kind: "process-env-assign",
      target: formatStaticPath("process.env", p.slice(2)),
    };
  }
  if (isGlobalRoot(head)) {
    if (p[1] === "process" && p[2] === "env") {
      return {
        kind: "process-env-assign",
        target: formatStaticPath("process.env", p.slice(3)),
      };
    }
    return {
      kind: "global-assign",
      target: formatStaticPath("globalThis", p.slice(1)),
    };
  }
  return null;
};

export const evalConstBool = (node: unknown): boolean | undefined => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return undefined;
  const t = inner["type"];
  if (t === "Literal") {
    const v = inner["value"];
    if (typeof v === "boolean") return v;
    if (typeof v === "number") return v !== 0 && !Number.isNaN(v);
    if (typeof v === "string") return v.length > 0;
    if (v === null) return false;
    return undefined;
  }
  if (t === "BooleanLiteral")
    return typeof inner["value"] === "boolean" ? inner["value"] : undefined;
  if (t === "NumericLiteral") {
    const v = inner["value"];
    return typeof v === "number" ? v !== 0 && !Number.isNaN(v) : undefined;
  }
  if (t === "StringLiteral")
    return typeof inner["value"] === "string"
      ? inner["value"].length > 0
      : undefined;
  if (t === "NullLiteral") return false;
  if (t === "Identifier") {
    if (inner["name"] === "undefined" || inner["name"] === "NaN") return false;
    return undefined;
  }
  if (t === "UnaryExpression") {
    if (inner["operator"] === "!") {
      const arg = evalConstBool(inner["argument"]);
      return arg === undefined ? undefined : !arg;
    }
    if (inner["operator"] === "void") return false;
    return undefined;
  }
  if (t === "LogicalExpression") {
    const left = evalConstBool(inner["left"]);
    const right = evalConstBool(inner["right"]);
    if (inner["operator"] === "&&") {
      if (left === false) return false;
      if (left === true) return right;
      return undefined;
    }
    if (inner["operator"] === "||") {
      if (left === true) return true;
      if (left === false) return right;
      return undefined;
    }
  }
  return undefined;
};

export const isDefinitelyNullish = (node: unknown): boolean | undefined => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return undefined;
  const t = inner["type"];
  if (t === "NullLiteral") return true;
  if (t === "Literal") return inner["value"] === null;
  if (t === "Identifier" && inner["name"] === "undefined") return true;
  if (t === "BooleanLiteral" || t === "NumericLiteral" || t === "StringLiteral")
    return false;
  return undefined;
};

export const parserOptionsFor = (filePath: string): ParserOptions => {
  const lower = Str.toLowerCase(filePath);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["estree", "decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push("typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: false,
    attachComment: false,
    plugins,
  };
};

export interface VitestAliases {
  readonly viNames: Set<string>;
  readonly namespaceNames: Set<string>;
  readonly hookAliases: Map<string, TeardownHookKind>;
  readonly describeNames: Set<string>;
}

export const collectVitestAliases = (
  body: ReadonlyArray<unknown>
): VitestAliases => {
  const viNames = new Set<string>(["vi"]);
  const namespaceNames = new Set<string>(["vitest"]);
  const hookAliases = new Map<string, TeardownHookKind>([
    ["afterEach", "afterEach"],
    ["afterAll", "afterAll"],
  ]);
  const describeNames = new Set<string>(["describe", "suite"]);
  for (const stmt of body) {
    if (!isRec(stmt) || stmt["type"] !== "ImportDeclaration") continue;
    const src = strProp(stmt["source"], "value");
    if (src !== "vitest") continue;
    if (stmt["importKind"] === "type") continue;
    const specs = stmt["specifiers"];
    if (!Arr.isArray(specs)) continue;
    for (const spec of specs) {
      if (!isRec(spec)) continue;
      if (spec["importKind"] === "type") continue;
      const local = strProp(spec["local"], "name");
      if (local === null) continue;
      if (spec["type"] === "ImportNamespaceSpecifier") {
        namespaceNames.add(local);
      } else if (spec["type"] === "ImportSpecifier") {
        const imported =
          strProp(spec["imported"], "name") ??
          strProp(spec["imported"], "value");
        if (imported === "vi") viNames.add(local);
        if (imported === "afterEach" || imported === "afterAll")
          hookAliases.set(local, imported);
        if (imported === "describe" || imported === "suite")
          describeNames.add(local);
      }
    }
  }
  return { viNames, namespaceNames, hookAliases, describeNames };
};

export const EMPTY_STRINGS: ReadonlySet<string> = new Set();

const viMethodOf = (
  callee: unknown,
  aliases: VitestAliases,
  shadowed: ReadonlySet<string> = EMPTY_STRINGS
): string | null => {
  const p = memberPath(callee);
  if (p === null) return null;
  const head = p[0] ?? "";
  if (shadowed.has(head)) return null;
  if (p.length === 2 && aliases.viNames.has(head)) return p[1] ?? null;
  if (p.length === 3 && isGlobalRoot(head) && aliases.viNames.has(p[1] ?? ""))
    return p[2] ?? null;
  if (p.length === 3 && aliases.namespaceNames.has(head) && p[1] === "vi")
    return p[2] ?? null;
  return null;
};

const hookKindOf = (
  callee: unknown,
  aliases: VitestAliases,
  shadowed: ReadonlySet<string> = EMPTY_STRINGS
): TeardownHookKind | null => {
  const p = memberPath(callee);
  if (p === null) return null;
  const head = p[0] ?? "";
  if (shadowed.has(head)) return null;
  if (p.length === 1) return aliases.hookAliases.get(head) ?? null;
  if (p.length === 2 && aliases.namespaceNames.has(head)) {
    const method = p[1] ?? "";
    if (method === "afterEach" || method === "afterAll") return method;
  }
  if (p.length === 2 && isGlobalRoot(head)) {
    return aliases.hookAliases.get(p[1] ?? "") ?? null;
  }
  return null;
};

const isDescribeCall = (
  callee: unknown,
  aliases: VitestAliases,
  shadowed: ReadonlySet<string> = EMPTY_STRINGS
): boolean => {
  const p = memberPath(callee);
  if (p === null) return false;
  const head = p[0] ?? "";
  if (shadowed.has(head)) return false;
  if (p.length === 1) return aliases.describeNames.has(head);
  if (p.length === 2 && aliases.namespaceNames.has(head)) {
    const method = p[1] ?? "";
    return method === "describe" || method === "suite";
  }
  if (p.length === 2 && isGlobalRoot(head)) {
    return aliases.describeNames.has(p[1] ?? "");
  }
  return false;
};

export const isFunctionNode = (v: unknown): boolean =>
  isRec(v) &&
  (v["type"] === "ArrowFunctionExpression" ||
    v["type"] === "FunctionExpression" ||
    v["type"] === "FunctionDeclaration" ||
    v["type"] === "ObjectMethod" ||
    v["type"] === "ClassMethod");

export const isMetaKey = (k: string): boolean =>
  k === "loc" || k === "start" || k === "end" || k === "extra" || k === "raw";

const isGlobalOrEnvObjectCall = (
  callee: unknown,
  args: ReadonlyArray<unknown>
): {
  readonly kind: GlobalOrMockMutationKind;
  readonly target: string | null;
  readonly isDelete: boolean;
} | null => {
  const p = memberPath(callee);
  if (p === null || p.length !== 2 || args.length === 0) return null;
  const obj = p[0] ?? "";
  const method = p[1] ?? "";
  const first = args[0];
  const isObjDef =
    (obj === "Object" &&
      (method === "defineProperty" || method === "defineProperties")) ||
    (obj === "Reflect" && method === "defineProperty");
  const isDelete = obj === "Reflect" && method === "deleteProperty";
  const isObjAssign =
    (obj === "Object" && method === "assign") ||
    (obj === "Reflect" && (method === "set" || isDelete));
  if (!isObjDef && !isObjAssign) return null;
  if (isGlobalObjectExpr(first)) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    return {
      kind: isObjDef ? "global-define" : "global-assign",
      target: key === null ? null : formatStaticPath("globalThis", [key]),
      isDelete,
    };
  }
  if (isProcessEnvExpr(first)) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    return {
      kind: "process-env-assign",
      target: key === null ? null : formatStaticPath("process.env", [key]),
      isDelete,
    };
  }
  if (isProcessExpr(first)) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    if (key === "env" || method === "defineProperties" || method === "assign") {
      return {
        kind: "process-env-assign",
        target: null,
        isDelete: false,
      };
    }
    return null;
  }
  const nested = targetOfGlobalMember(first);
  if (nested !== null) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    const fullTarget =
      nested.target === null || key === null
        ? null
        : `${nested.target}${formatSegment(key)}`;
    let nestedKind: GlobalOrMockMutationKind = "global-assign";
    if (nested.kind === "process-env-assign") {
      nestedKind = "process-env-assign";
    } else if (isObjDef) {
      nestedKind = "global-define";
    }
    return {
      kind: nestedKind,
      target: fullTarget,
      isDelete,
    };
  }
  return null;
};

export const resetKindOfViMethod = (
  method: string
): TeardownResetKind | null => {
  if (method === "resetModules") return "reset-modules";
  if (method === "unstubAllGlobals") return "unstub-all-globals";
  if (method === "unstubAllEnvs") return "unstub-all-envs";
  if (method === "restoreAllMocks") return "restore-all-mocks";
  if (method === "doUnmock") return "unmock";
  return null;
};

export type ExecCtx = "active" | "conditional" | "dead";

const downgrade = (current: ExecCtx, next: ExecCtx): ExecCtx => {
  if (current === "dead" || next === "dead") return "dead";
  if (current === "conditional" || next === "conditional") return "conditional";
  return "active";
};

const branchExecCtx = (
  cond: boolean | undefined,
  ctx: ExecCtx,
  whenValue: boolean
): ExecCtx => {
  if (cond === whenValue) return ctx;
  if (cond === !whenValue) return downgrade(ctx, "dead");
  return downgrade(ctx, "conditional");
};

export interface ScopedMutationHit extends TestSourceMutationHit {
  readonly suitePath: string;
}

export interface ScopedResetHit extends TestSourceResetHit {
  readonly suitePath: string;
}

export interface InternalHygieneScan {
  readonly parseErrors: ReadonlyArray<string>;
  readonly mutations: ReadonlyArray<ScopedMutationHit>;
  readonly activeResets: ReadonlyArray<ScopedResetHit>;
  readonly deadBranchResets: ReadonlyArray<ScopedResetHit>;
  readonly outsideTeardownResets: ReadonlyArray<ScopedResetHit>;
}

export const astOps = {
  branchExecCtx,
  downgrade,
  formatStaticPath,
  hookKindOf,
  isDescribeCall,
  isGlobalOrEnvObjectCall,
  pathsOverlap,
  propKeyName,
  strProp,
  suiteCovers,
  viMethodOf,
};
