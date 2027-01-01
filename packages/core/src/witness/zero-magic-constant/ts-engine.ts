import * as A from "effect/Array";
import * as Str from "effect/String";

import type * as C from "../../contract/index.ts";
import { jsKind } from "../ast-walker.ts";
import {
  type JsParseResult,
  parseSourceSync,
  resolveJsxFallback,
} from "../js-parse.ts";
import {
  isTrustedRoot,
  type LoaderRole,
  meetAll,
  meetProvenance,
  type Provenance,
  ScopeStack,
} from "../zero-magic-provenance.ts";
import {
  type AstNode,
  type ExprClass,
  isRec,
  lineStarts,
  listProp,
  stripJsGlobal,
  strProp,
  TS_BASE10_RE,
  TS_VALUE_GLOBALS,
  tsMemberChain,
  tsMutatedNames,
  tsNumericRaw,
  tsPatternNames,
  tsRootIdent,
  tsStaticString,
  unwrapTs,
} from "./shared.ts";
import * as TI from "./ts-inspect.ts";

export interface TsEngineInput {
  readonly findings: Array<C.ZeroMagicConstantFinding>;
  readonly file: string;
  readonly source: string;
  readonly language: "typescript" | "javascript";
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly parsed?: JsParseResult | undefined;
}

export const initTsState = (input: TsEngineInput) => {
  const { file, source } = input;
  const starts = lineStarts(source);
  const parsed =
    input.parsed === undefined
      ? parseSourceSync({ filename: file, source })
      : resolveJsxFallback({ filename: file, parsed: input.parsed, source });
  const attempt = { parsed };
  return {
    attempt,
    emitted: new Set<string>(),
    mutated: tsMutatedNames(parsed.program),
    program: parsed.program,
    scopes: new ScopeStack(),
    settled: new Set<unknown>(),
    starts,
    walked: new Set<unknown>(),
  };
};

export const callProvTail = (deps: {
  readonly callee: unknown;
  readonly args: ReadonlyArray<unknown>;
  readonly chain: ReadonlyArray<string> | undefined;
  readonly scopes: ScopeStack;
  readonly provenanceOf: (node: unknown) => Provenance;
  readonly nameProvenance: (name: string) => Provenance;
  readonly checkLive: (
    prov: Provenance,
    path: ReadonlyArray<string>
  ) => Provenance;
}): Provenance => {
  const { args, callee, chain, checkLive, nameProvenance, provenanceOf, scopes } =
    deps;
  if (chain === undefined)
    return isRec(callee) && callee["type"] === "MemberExpression"
      ? meetProvenance(["input", provenanceOf(callee["object"])])
      : meetProvenance(["input", provenanceOf(callee)]);
  const root = chain[0] ?? "";
  const binding = scopes.get(root);
  if (binding === undefined)
    return TS_VALUE_GLOBALS.has(stripJsGlobal(chain)[0] ?? "") &&
      !A.some(args, (arg) => tsStaticString(arg) !== undefined)
      ? meetAll(A.map(args, provenanceOf))
      : "unverified";
  const prov = nameProvenance(root);
  const path =
    binding.path === undefined && chain.length === 1
      ? []
      : [...(binding.path ?? [root]), ...chain.slice(1)];
  return checkLive(prov, path);
};

export const base10LivePowRoot = (deps: {
  readonly baseNode: unknown;
  readonly expNode: unknown;
  readonly source: string;
  readonly classifyExpr: (node: unknown) => { readonly kind: string };
  readonly isGlobal: (name: string) => boolean;
}): string | undefined => {
  const baseRaw = tsNumericRaw(deps.baseNode, deps.source);
  if (baseRaw === undefined || !TS_BASE10_RE.test(Str.trim(baseRaw)))
    return undefined;
  if (deps.classifyExpr(deps.expNode).kind !== "dynamic") return undefined;
  return tsRootIdent(deps.expNode, deps.isGlobal);
};

export const emitTsIdentFinding = (deps: {
  readonly node: AstNode;
  readonly name: string;
  readonly ctxName: string | undefined;
  readonly scopes: ScopeStack;
  readonly isUnverifiedRoot: (name: string) => boolean;
  readonly emit: (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void;
}): boolean => {
  const { ctxName, emit, name, node, scopes } = deps;
  const b = scopes.kind(name);
  if (b === "shadowed-config") {
    emit(
      node,
      "untrusted-config-source",
      ctxName ?? name,
      `Locally shadowed config/state binding ${name} initialized from hardcoded constant`
    );
    return true;
  }
  if (b === "magic") {
    emit(
      node,
      "aliased-magic-constant",
      ctxName ?? name,
      `Aliased magic constant identifier ${name} used in declared money/risk math path`
    );
    return true;
  }
  return false;
};

export const tsAuditHandlers = (
  language: "typescript" | "javascript",
  emit: (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void,
  textOf: (node: AstNode) => string
) => ({
  unhandled: (node: AstNode): void => {
    emit(
      node,
      "unparseable-source",
      undefined,
      `Unhandled ${language} syntax ${jsKind(node)} in declared money/risk math path`
    );
  },
  unreached: (node: AstNode): void => {
    emit(
      node,
      "unparseable-source",
      undefined,
      `Numeric constant ${textOf(node)} sits in syntax the analyzer does not inspect`
    );
  },
});

export const inspectTsClassBody = (deps: {
  readonly stmt: AstNode;
  readonly clsName: string | undefined;
  readonly scopes: ScopeStack;
  readonly inspectExpr: (node: unknown, ctx: string | undefined) => void;
  readonly inspectKey: (owner: AstNode, ctx: string | undefined) => void;
  readonly inspectFunction: (fn: AstNode, name: string | undefined) => void;
  readonly inspectStatements: (
    stmts: ReadonlyArray<unknown>,
    ctx: string | undefined
  ) => void;
  readonly leaveScope: (owner: AstNode) => void;
  readonly isMethod: (item: AstNode) => boolean;
}): void => {
  const {
    clsName,
    inspectExpr,
    inspectFunction,
    inspectKey,
    inspectStatements,
    isMethod,
    leaveScope,
    scopes,
    stmt,
  } = deps;
  const body = isRec(stmt["body"]) ? listProp(stmt["body"], "body") : [];
  for (const d of listProp(stmt, "decorators")) inspectExpr(d, clsName);
  for (const item of body) {
    if (!isRec(item)) continue;
    for (const d of listProp(item, "decorators")) inspectExpr(d, clsName);
    inspectKey(item, clsName);
    const keyNode = item["key"];
    const memberName =
      isRec(keyNode) && keyNode["type"] === "Identifier"
        ? strProp(keyNode, "name")
        : clsName;
    if (
      item["type"] === "PropertyDefinition" ||
      item["type"] === "AccessorProperty"
    )
      inspectExpr(item["value"], memberName);
    else if (isMethod(item) && isRec(item["value"]))
      inspectFunction(item["value"], memberName);
    else if (item["type"] === "StaticBlock") {
      scopes.push();
      inspectStatements(listProp(item, "body"), clsName);
      leaveScope(item);
    }
  }
};

export const inspectTsSwitchBody = (deps: {
  readonly stmt: AstNode;
  readonly ctxName: string | undefined;
  readonly scopes: ScopeStack;
  readonly prebindBlockDecls: (stmts: ReadonlyArray<unknown>) => void;
  readonly inspectExpr: (node: unknown, ctx: string | undefined) => void;
  readonly inspectStatement: (stmt: unknown, ctx: string | undefined) => void;
  readonly leaveScope: (owner: AstNode) => void;
}): void => {
  const {
    ctxName,
    inspectExpr,
    inspectStatement,
    leaveScope,
    prebindBlockDecls,
    scopes,
    stmt,
  } = deps;
  scopes.push();
  const cases = A.filter(listProp(stmt, "cases"), isRec);
  prebindBlockDecls(A.flatMap(cases, (c) => listProp(c, "consequent")));
  for (const c of cases) {
    inspectExpr(c["test"], ctxName);
    for (const s of listProp(c, "consequent")) inspectStatement(s, ctxName);
  }
  leaveScope(stmt);
};

export const checkTsCalleeRoot = (deps: {
  readonly callee: unknown;
  readonly settles: boolean;
  readonly ctxName: string | undefined;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly isUnverifiedRoot: (name: string) => boolean;
  readonly isExternalRoot: (name: string) => boolean;
  readonly inspectExpr: (node: unknown, ctx: string | undefined) => void;
  readonly isExternalCallable: (name: string) => boolean;
}): void => {
  const chain = tsMemberChain(deps.callee) ?? [];
  const name = chain[0] ?? "";
  const callable =
    chain.length === 1
      ? deps.isUnverifiedRoot(name)
      : !deps.settles && deps.isExternalCallable(name);
  if (!callable) deps.inspectExpr(deps.callee, deps.ctxName);
};

export const isTsForwardedFactory = (
  callee: unknown,
  method: string | undefined,
  inner: LoaderRole | undefined,
  loaderRole: (node: unknown) => LoaderRole | undefined
): LoaderRole | undefined => {
  const isForwarded = method === "call" || method === "apply";
  return loaderRole(callee) === "factory" ||
    (isForwarded && inner === "factory")
    ? "loader"
    : undefined;
};

export const makeTsInspectDeps = (deps: TI.TsInspectDeps): TI.TsInspectDeps =>
  deps;

export const isTrustedOrExternal = (
  name: string,
  policy: C.ResolvedZeroMagicConstantPolicy,
  isExternal: (n: string) => boolean
): boolean => isExternal(name) && !isTrustedRoot({ name, policy });

export const tsUnwrappedCall = (node: AstNode): {
  readonly callee: unknown;
  readonly method: string | undefined;
  readonly inner: unknown;
} => {
  const callee = unwrapTs(node["callee"]);
  return {
    callee,
    inner: isRec(callee) ? callee["object"] : undefined,
    method: undefined,
  };
};

export const inspectTsVarDecls = (
  stmt: AstNode,
  ctxName: string | undefined,
  onDecl: (d: AstNode, init: unknown, nameHint: string | undefined) => void
): void => {
  for (const d of listProp(stmt, "declarations")) {
    if (!isRec(d)) continue;
    const names: Array<string> = [];
    tsPatternNames(d["id"], names);
    onDecl(d, d["init"], names[0] ?? ctxName);
  }
};

export const inspectTsForLoop = (deps: {
  readonly stmt: AstNode;
  readonly ctxName: string | undefined;
  readonly scopes: ScopeStack;
  readonly provenanceOf: (node: unknown) => Provenance;
  readonly inspectExpr: (node: unknown, ctx: string | undefined) => void;
  readonly inspectStatement: (stmt: unknown, ctx: string | undefined) => void;
  readonly declarePattern: (pat: unknown, prov: Provenance) => void;
  readonly leaveScope: (owner: AstNode) => void;
  readonly onNonDeclLeft: (left: unknown, items: Provenance) => void;
}): void => {
  const {
    ctxName,
    declarePattern,
    inspectExpr,
    inspectStatement,
    leaveScope,
    onNonDeclLeft,
    provenanceOf,
    scopes,
    stmt,
  } = deps;
  scopes.push();
  const left = stmt["left"];
  const items = meetProvenance(["input", provenanceOf(stmt["right"])]);
  inspectExpr(stmt["right"], ctxName);
  if (isRec(left) && left["type"] === "VariableDeclaration") {
    inspectStatement(left, ctxName);
    for (const d of listProp(left, "declarations"))
      declarePattern(isRec(d) ? d["id"] : undefined, items);
  } else {
    onNonDeclLeft(left, items);
  }
  inspectStatement(stmt["body"], ctxName);
  leaveScope(stmt);
};

export const inspectTsAssign = (deps: {
  readonly node: AstNode;
  readonly ctxName: string | undefined;
  readonly scopes: ScopeStack;
  readonly provenanceOf: (node: unknown) => Provenance;
  readonly patternProvenance: (
    pat: unknown,
    prov: Provenance
  ) => ReadonlyArray<readonly [string, Provenance]>;
  readonly bindingKindForInit: (name: string, init: unknown) => "trivial" | "magic" | "shadowed-config" | "dynamic";
  readonly inspectExpr: (node: unknown, ctx: string | undefined) => void;
}): unknown => {
  const left = deps.node["left"];
  const right = deps.node["right"];
  const leftNames: Array<string> = [];
  tsPatternNames(left, leftNames);
  deps.inspectExpr(right, leftNames[0] ?? deps.ctxName);
  for (const [name, prov] of deps.patternProvenance(
    left,
    deps.provenanceOf(right)
  ))
    deps.scopes.assign(name, {
      kind: deps.bindingKindForInit(name, right),
      prov,
    });
  return left;
};

export const inspectTsKey = (
  owner: AstNode,
  source: string,
  ctxName: string | undefined,
  inspectExpr: (node: unknown, ctx: string | undefined) => void
): void => {
  if (
    owner["computed"] === true ||
    tsNumericRaw(owner["key"], source) !== undefined
  )
    inspectExpr(owner["key"], ctxName);
};

export const tsPatInitName = (pat: AstNode): ReadonlyArray<string> => {
  const names: Array<string> = [];
  tsPatternNames(pat["left"], names);
  return names;
};

export interface TsDriverCtx {
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly source: string;
  readonly scopes: ScopeStack;
  readonly settled: Set<unknown>;
  readonly walked: Set<unknown>;
  readonly isGlobal: (name: string) => boolean;
  readonly isModuleLoad: (node: unknown) => boolean;
  readonly isExternalLoad: (node: unknown) => boolean;
  readonly isExternalRoot: (name: string) => boolean;
  readonly isUnverifiedRoot: (name: string) => boolean;
  readonly moduleProvenance: (specifier: string | undefined) => Provenance;
  readonly nameProvenance: (name: string) => Provenance;
  readonly provenanceOf: (node: unknown) => Provenance;
  readonly patternProvenance: (
    pat: unknown,
    prov: Provenance
  ) => ReadonlyArray<readonly [string, Provenance]>;
  readonly classifyExpr: (node: unknown) => ExprClass;
  readonly emit: (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    contextName: string | undefined,
    message: string
  ) => void;
  readonly emitExternalLoad: (
    node: unknown,
    ctxName: string | undefined
  ) => void;
  readonly textOf: (node: AstNode) => string;
  readonly bindImports: (stmts: ReadonlyArray<unknown>) => void;
  readonly loaderRole: (node: unknown) => LoaderRole | undefined;
  readonly patternRoles: (
    pat: unknown,
    role: LoaderRole | undefined
  ) => ReadonlyArray<readonly [string, LoaderRole | undefined]>;
  readonly refuseOpaqueKeys: (
    pat: unknown,
    role: LoaderRole | undefined,
    ctxName: string | undefined
  ) => void;
  readonly inspectKey: (owner: AstNode, ctxName: string | undefined) => void;
  readonly inspectPattern: (
    root: unknown,
    ctxName: string | undefined
  ) => void;
  readonly inspectLoad: (node: unknown, ctxName: string | undefined) => void;
  readonly inspectCallee: (
    callee: unknown,
    ctxName: string | undefined
  ) => void;
  readonly inspectExpr: (node: unknown, ctxName: string | undefined) => void;
  readonly inspectTypeKeys: (root: AstNode) => void;
  readonly isAllowedBase10LivePow: (
    baseNode: unknown,
    expNode: unknown
  ) => boolean;
}

export interface TsDriverHooks {
  readonly cp: (attempt: {
    readonly parsed: {
      readonly errors: ReadonlyArray<{
        readonly pos?: number;
        readonly message: string;
      }>;
    };
  }) => boolean;
  readonly il: (name: string) => LoaderRole | undefined;
  readonly ml: (
    cur: AstNode,
    key: string | undefined,
    host: string
  ) => LoaderRole | undefined;
  readonly cl: (
    method: string | undefined,
    inner: LoaderRole | undefined,
    callee: unknown
  ) => LoaderRole | undefined;
  readonly rp: (
    ok: boolean,
    args: ReadonlyArray<unknown>
  ) => Provenance;
  readonly lp: (
    prov: Provenance,
    path: ReadonlyArray<string>
  ) => Provenance;
  readonly iu: (name: string) => boolean;
  readonly pr: (
    pat: AstNode,
    role: LoaderRole | undefined
  ) => ReadonlyArray<readonly [string, LoaderRole | undefined]>;
  readonly ie: (init: unknown) => boolean;
  readonly cpow: (root: string) => boolean;
  readonly bk: (
    name: string,
    init: unknown
  ) => "trivial" | "magic" | "shadowed-config" | "dynamic";
  readonly rk: (
    pat: AstNode,
    role: LoaderRole | undefined,
    ctxName: string | undefined
  ) => void;
  readonly pp: (
    part: string,
    pat: AstNode,
    names: ReadonlyArray<string>,
    ctxName: string | undefined
  ) => void;
  readonly ln: (
    t: string,
    cur: AstNode,
    ctxName: string | undefined
  ) => void;
  readonly cs: (
    isOpaqueKey: boolean,
    method: string | undefined
  ) => boolean;
  readonly ex: (
    callee: unknown,
    settles: boolean,
    ctxName: string | undefined
  ) => void;
  readonly ec: (name: string) => boolean;
  readonly ce: (node: AstNode, ctxName: string | undefined) => boolean;
  readonly sn: (op: string, arg: unknown, hasNum: boolean) => void;
  readonly cb: (
    node: AstNode,
    op: string,
    ctxName: string | undefined,
    onFold: (l: ExprClass, r: ExprClass) => void
  ) => boolean;
  readonly cc: (
    node: AstNode,
    args: ReadonlyArray<unknown>,
    ctxName: string | undefined,
    isPow: boolean,
    isCoerce: boolean,
    onCoerceFirst: (first: unknown) => boolean
  ) => boolean;
  readonly ci: (
    node: AstNode,
    name: string,
    ctxName: string | undefined
  ) => void;
  readonly clen: (
    node: AstNode,
    propName: string | undefined,
    ctxName: string | undefined
  ) => boolean;
  readonly fa: (left: unknown, ctxName: string | undefined) => void;
  readonly fn: (
    fn: AstNode,
    fnName: string | undefined,
    body: unknown,
    declarePattern: (pat: unknown, prov: Provenance) => void
  ) => void;
  readonly tk: (key: AstNode) => void;
  readonly lv: (owner: AstNode) => void;
  readonly vi: (
    d: AstNode,
    init: unknown,
    nameHint: string | undefined,
    bindPattern: (pat: unknown, init: unknown) => boolean,
    declarePattern: (pat: unknown, prov: Provenance) => void
  ) => void;
  readonly fd: (t: string) => boolean;
  readonly cu: (stmt: AstNode, clsName: string | undefined) => void;
  readonly ck: (item: AstNode, clsName: string | undefined) => void;
  readonly cm: (item: AstNode) => boolean;
  readonly el: (stmt: AstNode, ctxName: string | undefined) => void;
  readonly fl: (
    left: unknown,
    items: Provenance,
    ctxName: string | undefined
  ) => void;
  readonly sw: (subject: unknown) => void;
  readonly ca: (stmt: AstNode, ctxName: string | undefined) => void;
  readonly mi: (body: AstNode) => void;
  readonly au: (
    root: AstNode,
    handlers: ReturnType<typeof tsAuditHandlers>
  ) => void;
}
