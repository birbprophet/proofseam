import * as A from "effect/Array";

import type * as C from "../../contract/index.ts";
import {
  asJsNode,
  JS_TYPE_ONLY,
  jsChildren,
  jsPatternParts,
  jsTypeKeysWithin,
} from "../ast-walker.ts";
import type { LoaderRole, Provenance } from "../zero-magic-provenance.ts";
import * as S from "./shared.ts";
import { makeTsClassifyHelpers } from "./ts-classify.ts";
import * as TE from "./ts-engine.ts";
import * as TI from "./ts-inspect.ts";

const { listProp, strProp, tsNumericRaw } = S.zmcSharedOps;
const TEO = TE.tsEngineOps;
const TIO = TI.tsInspectOps;

const MAX_TS_AST_DEPTH = 1_024;

const assertTsAstDepth = (root: S.AstNode): void => {
  const stack: Array<readonly [S.AstNode, number]> = [[root, 0]];
  const seen = new Set<S.AstNode>();
  while (stack.length > 0) {
    const top = stack.pop();
    if (top === undefined) break;
    const [node, depth] = top;
    if (depth > MAX_TS_AST_DEPTH) throw new Error("Maximum AST depth exceeded");
    if (seen.has(node)) continue;
    seen.add(node);
    for (const child of jsChildren(node)) stack.push([child, depth + 1]);
  }
};

const runTsDriver = (
  input: TE.TsEngineInput,
  base: {
    readonly classifyNumericRaw: (
      raw: string,
      lang: "ts" | "rust",
      allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
    ) => S.ExprClass;
    readonly loaderMemberRole: (
      owner: LoaderRole | undefined,
      key: string | undefined
    ) => LoaderRole | undefined;
    readonly loaderModuleRole: (specifier: unknown) => LoaderRole | undefined;
    readonly tsPropertyName: (node: unknown) => string | undefined;
  },
  makeHooks: (ctx: TE.TsDriverCtx) => TE.TsDriverHooks
): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const { file, findings, language, policy, source } = input;
  const st = TE.initTsState(input);
  const {
    attempt,
    emitted,
    mutated,
    program,
    scopes,
    settled,
    starts,
    walked,
  } = st;

  const loaderRole = (node: unknown): LoaderRole | undefined => {
    const cur = S.unwrapTs(node);
    if (!S.isRec(cur)) return undefined;
    const t = strProp(cur, "type");
    if (t === "ChainExpression") return loaderRole(cur["expression"]);
    if (t === "AwaitExpression") return loaderRole(cur["argument"]);
    if (t === "ImportExpression") return base.loaderModuleRole(cur["source"]);
    if (t === "Identifier") return hooks.il(strProp(cur, "name") ?? "");
    if (t === "MemberExpression") {
      const key = base.tsPropertyName(cur);
      const host = strProp(S.unwrapTs(cur["object"]), "name") ?? "";
      return hooks.ml(cur, key, host);
    }
    if (t !== "CallExpression") return undefined;
    if (tc.isRequireCallee(cur["callee"]))
      return base.loaderModuleRole(listProp(cur, "arguments")[0]);
    const callee = S.unwrapTs(cur["callee"]);
    const method = base.tsPropertyName(callee);
    const inner = S.isRec(callee) ? loaderRole(callee["object"]) : undefined;
    return hooks.cl(method, inner, callee);
  };

  const callProvenance = (node: S.AstNode): Provenance => {
    const callee = S.unwrapTs(node["callee"]);
    const args = listProp(node, "arguments");
    const chain = S.tsMemberChain(callee);
    if (tc.isRequireCallee(callee)) {
      const loader = A.join(S.stripJsGlobal(chain ?? []), ".");
      const ok =
        (loader === "require" || loader === "module.require") &&
        tc.isGlobal(chain?.[0] ?? "");
      return hooks.rp(ok, args);
    }
    return TE.callProvTail({
      args,
      callee,
      chain,
      checkLive: hooks.lp,
      nameProvenance: tc.nameProvenance,
      provenanceOf: tc.provenanceOf,
      scopes,
    });
  };

  const isAllowedBase10LivePow = (baseNode: unknown, expNode: unknown) => {
    const root = TE.base10LivePowRoot({
      baseNode,
      classifyExpr: tc.classifyExpr,
      expNode,
      isGlobal: tc.isGlobal,
      source,
    });
    return root !== undefined && hooks.cpow(root);
  };

  const patternRoles = (pat: unknown, role: LoaderRole | undefined) =>
    S.isRec(pat) ? hooks.pr(pat, role) : [];

  const bindPattern = (pat: unknown, init: unknown): boolean => {
    let changed = false;
    const external = hooks.ie(init);
    const roles = new Map(patternRoles(pat, loaderRole(init)));
    for (const [name, prov] of tc.patternProvenance(pat, tc.provenanceOf(init)))
      changed =
        scopes.set(name, {
          external,
          kind: hooks.bk(name, init),
          prov,
          role: roles.get(name),
        }) || changed;
    return changed;
  };

  const tc = makeTsClassifyHelpers({
    bindPattern,
    callProvenance,
    classifyNumericRaw: base.classifyNumericRaw,
    emitted,
    file,
    findings,
    isAllowedBase10LivePow,
    loaderMemberRole: base.loaderMemberRole,
    loaderModuleRole: base.loaderModuleRole,
    loaderRole,
    mutated,
    policy,
    scopes,
    settled,
    source,
    starts,
    tsPropertyName: base.tsPropertyName,
  });

  const isUnverifiedRoot = (name: string) => hooks.iu(name);

  const inspectKey = (owner: S.AstNode, ctxName: string | undefined) =>
    TEO.inspectTsKey(owner, source, ctxName, inspectExpr);

  const inspectPattern = (root: unknown, ctxName: string | undefined): void => {
    for (const { node: pat, part } of jsPatternParts(root))
      if (part === "initializer" || part === "key")
        hooks.pp(part, pat, TE.tsPatInitName(pat), ctxName);
      else inspectExpr(pat, ctxName);
  };

  const refuseOpaqueKeys = (
    pat: unknown,
    role: LoaderRole | undefined,
    ctxName: string | undefined
  ) => {
    if (!S.isRec(pat) || role === undefined) return;
    if (pat["type"] === "AssignmentPattern")
      refuseOpaqueKeys(pat["left"], role, ctxName);
    hooks.rk(pat, role, ctxName);
  };

  const inspectLoad = (node: unknown, ctxName: string | undefined): void => {
    const cur = S.unwrapTs(node);
    if (!S.isRec(cur)) return;
    const t = strProp(cur, "type") ?? "";
    if (t === "Identifier") return;
    if (t === "AwaitExpression") inspectLoad(cur["argument"], ctxName);
    else if (t === "ChainExpression") inspectLoad(cur["expression"], ctxName);
    else if (t === "MemberExpression") {
      inspectLoad(cur["object"], ctxName);
      hooks.ln(t, cur, ctxName);
    } else if (t === "CallExpression") {
      inspectCallee(cur["callee"], ctxName);
      hooks.ln(t, cur, ctxName);
    } else if (t === "ImportExpression") {
      hooks.ln(t, cur, ctxName);
      inspectExpr(cur["options"], ctxName);
    } else inspectExpr(cur, ctxName);
  };

  const inspectCallee = (callee: unknown, ctxName: string | undefined) => {
    const inner = S.unwrapTs(callee);
    const method = base.tsPropertyName(inner);
    const isOpaqueKey =
      S.isRec(inner) && inner["computed"] === true && method === undefined;
    const settles = hooks.cs(isOpaqueKey, method);
    if (tc.isRequireCallee(callee) || loaderRole(callee) !== undefined) {
      inspectLoad(callee, ctxName);
      return;
    }
    if (tc.isExternalLoad(callee)) {
      hooks.ex(callee, settles, ctxName);
      inspectLoad(callee, ctxName);
      return;
    }
    TE.checkTsCalleeRoot({
      callee,
      ctxName,
      inspectExpr,
      isExternalCallable: hooks.ec,
      isExternalRoot: tc.isExternalRoot,
      isUnverifiedRoot,
      policy,
      settles,
    });
  };

  const inspectExpr = (node: unknown, ctxName: string | undefined): void => {
    if (!S.isRec(node)) return;
    const t = strProp(node, "type") ?? "";
    if (JS_TYPE_ONLY.has(t)) return;
    if (S.TS_WRAPPERS.has(t)) {
      inspectExpr(node["expression"], ctxName);
      return;
    }
    const rawNum = tsNumericRaw(node, source);
    if (rawNum !== undefined) {
      TIO.inspectTsNumericLiteral(tsDeps, node, rawNum, ctxName);
      return;
    }
    if (hooks.ce(node, ctxName)) return;
    if (t === "UnaryExpression") {
      const op = strProp(node, "operator") ?? "";
      const arg = node["argument"];
      const hasNum = tsNumericRaw(arg, source) !== undefined;
      if (op === "-" && hasNum) {
        hooks.sn(op, arg, hasNum);
        TIO.inspectTsUnaryNegLiteral(tsDeps, node, ctxName);
        return;
      }
      TIO.inspectTsUnaryRest(tsDeps, node, op, arg, ctxName);
      return;
    }
    if (t === "BinaryExpression") {
      const op = strProp(node, "operator") ?? "";
      if (
        hooks.cb(node, op, ctxName, (l, r) =>
          TIO.inspectTsFoldOperands(tsDeps, node, l, r, ctxName)
        )
      )
        return;
      TIO.inspectTsBinaryRemainder(tsDeps, node, op, ctxName);
      return;
    }
    if (t === "CallExpression") {
      const calleeName = tc.globalCallee(node["callee"]);
      const args = listProp(node, "arguments");
      const isPow =
        calleeName === "Math.pow" &&
        args.length === 2 &&
        isAllowedBase10LivePow(args[0], args[1]);
      const isCoerce = S.TS_COERCE_CALLEES.has(calleeName) && args.length >= 1;
      if (isPow) inspectExpr(args[1], ctxName);
      if (
        (isPow || isCoerce) &&
        hooks.cc(node, args, ctxName, isPow, isCoerce, (first) =>
          TIO.inspectTsCoerceFirst(tsDeps, node, first, ctxName)
        )
      )
        return;
      if (TIO.inspectTsMathCall(tsDeps, node, calleeName, args, ctxName))
        return;
      inspectCallee(node["callee"], ctxName);
      for (const a of args) inspectExpr(a, ctxName);
      return;
    }
    if (t === "Identifier") {
      const name = strProp(node, "name") ?? "";
      if (
        !TE.emitTsIdentFinding({
          ctxName,
          emit: tc.emit,
          isUnverifiedRoot,
          name,
          node,
          scopes,
        })
      )
        hooks.ci(node, name, ctxName);
      return;
    }
    if (t === "MemberExpression") {
      const propName = TI.tsMemberPropName(node);
      if (hooks.clen(node, propName, ctxName)) return;
      TIO.inspectTsMemberRest(tsDeps, node, ctxName);
      return;
    }
    if (t === "AssignmentExpression") {
      const left = TE.inspectTsAssign({
        bindingKindForInit: hooks.bk,
        ctxName,
        inspectExpr,
        node,
        patternProvenance: tc.patternProvenance,
        provenanceOf: tc.provenanceOf,
        scopes,
      });
      hooks.fa(left, ctxName);
      return;
    }
    TIO.inspectTsExprTail(tsDeps, node, t, ctxName);
  };

  const inspectTypeKeys = (root: S.AstNode): void => {
    for (const key of jsTypeKeysWithin({ root, walked })) {
      inspectExpr(key, undefined);
      hooks.tk(key);
    }
  };

  const leaveScope = (owner: S.AstNode): void => {
    hooks.lv(owner);
    scopes.pop();
  };

  const inspectFunction = (fn: S.AstNode, fnName: string | undefined): void => {
    scopes.push();
    const selfName = strProp(fn["id"], "name");
    if (selfName !== undefined && fn["type"] === "FunctionExpression")
      scopes.set(selfName, { kind: "dynamic", prov: "input" });
    const body = fn["body"];
    hooks.fn(fn, fnName, body, tc.declarePattern);
    if (S.isRec(body) && body["type"] === "BlockStatement")
      inspectStatements(listProp(body, "body"), fnName);
    else inspectExpr(body, fnName);
    leaveScope(fn);
  };

  const inspectStatement = (
    stmt: unknown,
    ctxName: string | undefined
  ): void => {
    if (!S.isRec(stmt)) return;
    const t = strProp(stmt, "type") ?? "";
    if (JS_TYPE_ONLY.has(t)) return;
    if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration") {
      inspectStatement(stmt["declaration"], ctxName);
      return;
    }
    if (t === "TSEnumDeclaration") {
      TIO.inspectTsEnum(tsDeps, stmt, ctxName);
      return;
    }
    if (t === "VariableDeclaration") {
      TEO.inspectTsVarDecls(stmt, ctxName, (d, init, nameHint) => {
        if (init !== null && init !== undefined) {
          if (tc.isExternalLoad(init) || loaderRole(init) !== undefined) {
            hooks.vi(d, init, nameHint, bindPattern, tc.declarePattern);
            bindPattern(d["id"], init);
          } else {
            inspectExpr(init, nameHint);
            bindPattern(d["id"], init);
            hooks.vi(d, undefined, nameHint, bindPattern, tc.declarePattern);
          }
        } else {
          tc.declarePattern(d["id"], "unset");
          hooks.vi(d, undefined, nameHint, bindPattern, tc.declarePattern);
        }
        refuseOpaqueKeys(d["id"], loaderRole(init), nameHint);
      });
      return;
    }
    if (hooks.fd(t)) {
      const fnName = S.isRec(stmt["id"])
        ? strProp(stmt["id"], "name")
        : ctxName;
      inspectFunction(stmt, fnName);
      return;
    }
    if (t === "ClassDeclaration" || t === "ClassExpression") {
      const clsName = S.isRec(stmt["id"])
        ? strProp(stmt["id"], "name")
        : ctxName;
      hooks.cu(stmt, clsName);
      TE.inspectTsClassBody({
        clsName,
        inspectExpr,
        inspectFunction,
        inspectKey: hooks.ck,
        inspectStatements,
        isMethod: hooks.cm,
        leaveScope,
        scopes,
        stmt,
      });
      return;
    }
    if (t === "ExpressionStatement") {
      if (tc.isModuleLoad(stmt["expression"])) {
        hooks.el(stmt, ctxName);
        return;
      }
      inspectExpr(stmt["expression"], ctxName);
      return;
    }
    if (t === "ForOfStatement" || t === "ForInStatement") {
      TE.inspectTsForLoop({
        ctxName,
        declarePattern: tc.declarePattern,
        inspectExpr,
        inspectStatement,
        leaveScope,
        onNonDeclLeft: (left, items) => hooks.fl(left, items, ctxName),
        provenanceOf: tc.provenanceOf,
        scopes,
        stmt,
      });
      return;
    }
    if (t === "SwitchStatement") {
      const subject = stmt["discriminant"];
      inspectExpr(subject, ctxName);
      hooks.sw(subject);
      TE.inspectTsSwitchBody({
        ctxName,
        inspectExpr,
        inspectStatement,
        leaveScope,
        prebindBlockDecls: tc.prebindBlockDecls,
        scopes,
        stmt,
      });
      return;
    }
    if (t === "TryStatement") {
      inspectStatement(stmt["block"], ctxName);
      if (S.isRec(stmt["handler"])) {
        scopes.push();
        tc.declarePattern(stmt["handler"]["param"], "input");
        hooks.ca(stmt, ctxName);
        inspectStatement(stmt["handler"]["body"], ctxName);
        leaveScope(stmt["handler"]);
      }
      inspectStatement(stmt["finalizer"], ctxName);
      return;
    }
    if (t === "TSModuleDeclaration") {
      const body = stmt["body"];
      if (S.isRec(body) && body["type"] === "TSModuleBlock") {
        scopes.push();
        hooks.mi(body);
        inspectStatements(listProp(body, "body"), ctxName);
        leaveScope(body);
      } else inspectStatement(body, ctxName);
      return;
    }
    TIO.inspectTsStmtTail(tsDeps, stmt, t, ctxName);
  };

  const inspectStatements = (
    stmts: ReadonlyArray<unknown>,
    ctxName: string | undefined
  ): void => {
    tc.prebindBlockDecls(stmts);
    for (const stmt of stmts) inspectStatement(stmt, ctxName);
  };

  const tsDeps = TE.makeTsInspectDeps({
    classifyExpr: tc.classifyExpr,
    classifyNumericRaw: base.classifyNumericRaw,
    emit: tc.emit,
    file,
    inspectCallee,
    inspectExpr,
    inspectFunction,
    inspectKey,
    inspectPattern,
    inspectStatement,
    inspectStatements,
    language,
    leaveScope,
    policy,
    scopes,
    settled,
    source,
    starts,
    textOf: tc.textOf,
  });

  const hooks = makeHooks({
    bindImports: tc.bindImports,
    classifyExpr: tc.classifyExpr,
    emit: tc.emit,
    emitExternalLoad: tc.emitExternalLoad,
    inspectCallee,
    inspectExpr,
    inspectKey,
    inspectLoad,
    inspectPattern,
    inspectTypeKeys,
    isAllowedBase10LivePow,
    isExternalLoad: tc.isExternalLoad,
    isExternalRoot: tc.isExternalRoot,
    isGlobal: tc.isGlobal,
    isModuleLoad: tc.isModuleLoad,
    isUnverifiedRoot,
    loaderRole,
    moduleProvenance: tc.moduleProvenance,
    nameProvenance: tc.nameProvenance,
    patternProvenance: tc.patternProvenance,
    patternRoles,
    policy,
    provenanceOf: tc.provenanceOf,
    refuseOpaqueKeys,
    scopes,
    settled,
    source,
    textOf: tc.textOf,
    walked,
  });

  if (hooks.cp(attempt)) {
    return TI.tsParseErrorFinding({
      file,
      first: attempt.parsed.errors[0],
      language,
      source,
      starts,
    });
  }

  const root = asJsNode({ ...program });
  assertTsAstDepth(root);
  tc.bindImports(program.body);
  scopes.push();
  inspectStatements(program.body, undefined);
  hooks.au(root, TEO.tsAuditHandlers(language, tc.emit, tc.textOf));
  return findings;
};

export const tsDriverOps = { runTsDriver };
