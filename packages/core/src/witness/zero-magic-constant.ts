import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode, Parser } from "web-tree-sitter";

import * as C from "../contract/index.ts";
import { startParserRuntime } from "../contract/parser-runtime.ts";
import {
  auditSyntax,
  isRustAttribute,
  JS_GRAMMAR,
  jsChildren,
  RUST_NESTED_TYPES,
  rustChildren,
} from "./ast-walker.ts";
import * as Z from "./zero-magic-constant/index.ts";
import {
  isLiveStateCall,
  isTrustedRoot,
  type LoaderRole,
  meetProvenance,
} from "./zero-magic-provenance.ts";

export {
  type LoadWasmAsset,
  needsRustAnalyzer,
  type RustAnalyzerStatus,
} from "./zero-magic-constant/shared.ts";

type LR = LoaderRole | undefined;

const {
  HEX_BIN_OCT_RE,
  isRec,
  isRustStringLit,
  LOADER_HOSTS,
  NODE_MODULE,
  OBFUSCATED_TRIVIAL_FLOAT_RE,
  RUST_FOLD_OPS,
  SCI_RE,
  TS_FOLD_OPS,
  tsPatternKey,
  tsStaticString,
  unwrapRust,
  unwrapTs,
} = Z;
const { listProp, loadWasm, matchTrivial, mf, mtl, strProp } = Z.zmcSharedOps;
const G = Z.gateOps;
const { isTsForwardedFactory } = Z.tsEngineOps;
const { patRoleRest, refuseProps } = Z.tsInspectOps;

let rustParser: Parser | undefined;
let rustPending: Promise<Z.RustAnalyzerStatus> | undefined;
let rustRefusal = "Rust analyzer has not been prepared";

const startRustParser = (load: Z.LoadWasmAsset) =>
  G.loadRustParserRuntime(
    load,
    async (init) => {
      await startParserRuntime(async () => {
        await init();
      });
    },
    (p) => {
      rustParser = p;
    },
    (m) => {
      rustRefusal = m;
    }
  );

export const prepareRustAnalyzer = (
  load: Z.LoadWasmAsset = loadWasm
): Promise<Z.RustAnalyzerStatus> => {
  if (rustParser !== undefined) return Promise.resolve({ ready: true });
  rustPending ??= startRustParser(load).finally(() => {
    rustPending = undefined;
  });
  return rustPending;
};

const classifyNumericRaw = (
  raw: string,
  lang: "ts" | "rust",
  allowed: Z.TrivialSet
): Z.ExprClass => {
  const trimmed = Str.trim(raw);
  if (
    HEX_BIN_OCT_RE.test(trimmed) ||
    SCI_RE.test(trimmed) ||
    Z.LEADING_ZERO_INT_RE.test(trimmed) ||
    OBFUSCATED_TRIVIAL_FLOAT_RE.test(trimmed)
  )
    return Z.OBF_RES;
  return matchTrivial(trimmed, lang, allowed);
};

const tsPropertyName = (node: unknown) => {
  if (!isRec(node) || node["type"] !== "MemberExpression") return undefined;
  return node["computed"] === true
    ? tsStaticString(node["property"])
    : strProp(node["property"], "name");
};

const loaderNameRole = (name?: string): LR => {
  if (name === "createRequire") return "factory";
  return name === "require" || name === "_load" ? "loader" : undefined;
};

const loaderMemberRole = (owner: LR, key?: string): LR =>
  owner !== undefined && Z.NODE_MODULE_SELF.has(key ?? "")
    ? "namespace"
    : (loaderNameRole(key) ?? (owner === undefined ? undefined : "derived"));

const loaderModuleRole = (spec: unknown): LR => {
  const name = tsStaticString(spec);
  return name === undefined || NODE_MODULE.has(name) ? "namespace" : undefined;
};

const makeTsHooks = (ctx: Z.TsDriverCtx): Z.TsDriverHooks => {
  const {
    bindImports,
    classifyExpr,
    emit,
    emitExternalLoad,
    inspectCallee,
    inspectExpr,
    inspectKey,
    inspectLoad,
    inspectPattern,
    inspectTypeKeys,
    isAllowedBase10LivePow,
    isExternalLoad,
    isExternalRoot,
    isGlobal,
    isModuleLoad,
    isUnverifiedRoot,
    loaderRole,
    moduleProvenance,
    nameProvenance,
    policy,
    refuseOpaqueKeys,
    scopes,
    settled,
  } = ctx;

  const pr: Z.TsDriverHooks["pr"] = (pat, role) => {
    const t = strProp(pat, "type");
    if (t === "Identifier") return [[strProp(pat, "name") ?? "", role]];
    if (t === "ArrayPattern")
      return A.flatMap(listProp(pat, "elements"), (element) =>
        ctx.patternRoles(element, loaderMemberRole(role, "0"))
      );
    return patRoleRest(pat, t, role, ctx.patternRoles, (prop) =>
      ctx.patternRoles(
        prop["value"],
        loaderMemberRole(role, tsPatternKey(prop))
      )
    );
  };

  const rk = (pat: Z.AstNode, role: LR, ctxName: string | undefined) => {
    if (pat["type"] === "RestElement") {
      emitExternalLoad(pat, ctxName);
      return;
    }
    for (const element of listProp(pat, "elements"))
      refuseOpaqueKeys(element, loaderMemberRole(role, "0"), ctxName);
    refuseProps(pat, role, ctxName, refuseOpaqueKeys, (prop) => {
      const key = tsPatternKey(prop);
      if (key === undefined) emitExternalLoad(prop, ctxName);
      refuseOpaqueKeys(prop["value"], loaderMemberRole(role, key), ctxName);
    });
  };

  const bk: Z.TsDriverHooks["bk"] = (name, init) => {
    const cls = classifyExpr(init);
    if (cls.kind === "trivial") return "trivial";
    if (cls.kind === "magic" || cls.kind === "constant-container") {
      return isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
    }
    return "dynamic";
  };

  const ce = (node: Z.AstNode, ctxName: string | undefined) => {
    if (isExternalLoad(node) || loaderRole(node) !== undefined) {
      emitExternalLoad(node, ctxName);
      inspectLoad(node, ctxName);
      return true;
    }
    return false;
  };

  const fn: Z.TsDriverHooks["fn"] = (fn, fnName, body, decl) => {
    for (const param of listProp(fn, "params")) {
      decl(param, "input");
      inspectPattern(param, fnName);
    }
    for (const part of jsChildren(fn)) if (part !== body) inspectTypeKeys(part);
  };

  const lv = (owner: Z.AstNode) => {
    inspectTypeKeys(owner);
  };

  const iu = (name: string) =>
    isExternalRoot(name) ||
    (isTrustedRoot({ name, policy }) && nameProvenance(name) === "unverified");

  const cpow = (root: string) => {
    const ok =
      isTrustedRoot({ name: root, policy }) &&
      nameProvenance(root) === "verified";
    return ok;
  };

  return {
    au: (root, h) => {
      inspectTypeKeys(root);
      auditSyntax({ grammar: JS_GRAMMAR, root, settled, ...h });
    },
    bk,
    ca: (stmt, ctxName) => {
      if (isRec(stmt["handler"])) {
        inspectPattern(stmt["handler"]["param"], ctxName);
      }
    },
    cb: (node, op, ctxName, f) => {
      if (op === "**" && isAllowedBase10LivePow(node["left"], node["right"])) {
        inspectExpr(node["right"], ctxName);
        settled.add(node["left"]);
        return true;
      }
      if (TS_FOLD_OPS.has(op)) {
        const l = classifyExpr(node["left"]);
        const r = classifyExpr(node["right"]);
        if (
          (l.kind === "trivial" || l.kind === "magic") &&
          (r.kind === "trivial" || r.kind === "magic")
        ) {
          emit(node, Z.OBF, ctxName, mf(ctx.textOf, node));
          f(l, r);
          return true;
        }
      }
      return false;
    },
    cc: (node, args, ctxName, pw, co, f) => {
      if (pw) {
        settled.add(args[0]);
        return true;
      }
      if (co) {
        const first = args[0];
        if (tsStaticString(first) !== undefined) {
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `String-coerced numeric constant ${ctx.textOf(node)} in declared money/risk math path`
          );
          return true;
        }
        return f(first);
      }
      return false;
    },
    ce,
    ci: (node, name, ctxName) => {
      if (!name) {
        return;
      } else if (isUnverifiedRoot(name)) {
        emit(node, Z.UNV, ctxName ?? name, Z.mu(name));
      }
    },
    ck: (item, clsName) => {
      if (isRec(item)) {
        inspectKey(item, clsName);
      }
    },
    cl: (method, inner, callee) => {
      if (method === "getBuiltinModule") return "namespace";
      if (method === "bind") return inner;
      return isTsForwardedFactory(callee, method, inner, loaderRole);
    },
    clen: (node, propName, ctxName) => {
      if (propName === "length") {
        const obj = unwrapTs(node["object"]);
        if (
          tsStaticString(obj) !== undefined ||
          (isRec(obj) && obj["type"] === "ArrayExpression")
        ) {
          emit(node, Z.OBF, ctxName, mtl(ctx.textOf, node));
          return true;
        }
      }
      return false;
    },
    cm: (item) =>
      item["type"] === "MethodDefinition" ||
      item["type"] === "TSAbstractMethodDefinition",
    cp: (attempt) => {
      if (attempt.parsed.errors.length > 0) {
        return true;
      }
      return false;
    },
    cpow,
    cs: (isOpaqueKey, method) =>
      isOpaqueKey || (method !== undefined && Z.PROMISE_METHODS.has(method)),
    cu: (stmt, clsName) => {
      inspectCallee(stmt["superClass"], clsName);
    },
    ec: (name) => isExternalRoot(name) && !isTrustedRoot({ name, policy }),
    el: (stmt, ctxName) => {
      if (stmt["expression"] !== undefined) {
        inspectLoad(stmt["expression"], ctxName);
      }
    },
    ex: (callee, settles, ctxName) => {
      if (settles) emitExternalLoad(callee, ctxName);
    },
    fa: (left, ctxName) => {
      inspectPattern(left, ctxName);
      return;
    },
    fd: (t) => t === "FunctionDeclaration" || t === "TSDeclareFunction",
    fl: (left, items, ctxName) => {
      if (left !== undefined) {
        inspectPattern(left, ctxName);
        for (const [name, prov] of ctx.patternProvenance(left, items))
          scopes.assign(name, { kind: "dynamic", prov });
      }
    },
    fn,
    ie: (init) => {
      const external = isModuleLoad(init);
      return external;
    },
    il: (name) => {
      const binding = scopes.get(name);
      return binding?.role ?? loaderNameRole(binding?.path?.at(-1) ?? name);
    },
    iu,
    ln: (t, cur, ctxName) => {
      if (t === "MemberExpression") {
        if (cur["computed"] === true) inspectExpr(cur["property"], ctxName);
        if (
          loaderRole(cur["object"]) !== undefined &&
          tsPropertyName(cur) === undefined
        )
          emitExternalLoad(cur, ctxName);
      } else if (t === "CallExpression") {
        for (const arg of listProp(cur, "arguments")) inspectExpr(arg, ctxName);
      } else {
        inspectExpr(cur["source"], ctxName);
      }
    },
    lp: (prov, path) => {
      const next = meetProvenance(["input", prov]);
      return prov === "verified" && isLiveStateCall({ path, policy })
        ? "verified"
        : next;
    },
    lv,
    mi: (body) => {
      if (isRec(body)) {
        bindImports(listProp(body, "body"));
      }
    },
    ml: (cur, key, host) =>
      key === undefined && LOADER_HOSTS.has(host) && isGlobal(host)
        ? "loader"
        : loaderMemberRole(loaderRole(cur["object"]), key),
    pp: (part, pat, names, ctxName) => {
      if (part === "initializer") {
        inspectExpr(pat["right"], names[0] ?? ctxName);
      } else {
        inspectKey(pat, ctxName);
      }
    },
    pr,
    rk,
    rp: (isAllowed, args) => {
      const modAllowed = isAllowed;
      return modAllowed
        ? moduleProvenance(tsStaticString(args[0]))
        : "unverified";
    },
    sn: (op, arg, has) => {
      if (op === "-") {
        if (has) {
          settled.add(arg);
        }
      }
    },
    sw: (subject) => {
      if (isRec(subject)) inspectTypeKeys(subject);
    },
    tk: (key) => {
      inspectTypeKeys(key);
    },
    vi: (d, init, nameHint) => {
      if (init !== undefined && isRec(d)) {
        if (d["id"] !== undefined) {
          if (init !== null) {
            inspectLoad(init, nameHint);
          }
        }
      }
      if (isRec(d)) {
        inspectPattern(d["id"], nameHint);
      }
    },
  };
};

const isRustCallee = (node: RustNode): boolean => {
  const { parent } = node;
  if (parent?.childForFieldName("function")?.id !== node.id) return false;
  return (
    parent.type === "call_expression" ||
    (parent.type === "generic_function" && isRustCallee(parent))
  );
};

const makeRustHooks = (ctx: Z.RustDriverCtx): Z.RustDriverHooks => {
  const {
    classifyRustExpr,
    emit,
    inspectRustAttribute,
    inspectRustAttributes,
    inspectRustConstName,
    inspectRustNode,
    inspectRustType,
    isExternalRustPath,
    isTrustedRustType,
    isUnverifiedRoot,
    nameProvenance,
    names,
    policy,
    scopes,
    settled,
    valueOf,
  } = ctx;

  const makeBk = () => {
    const bk: Z.RustDriverHooks["bk"] = (name, init) => {
      const cls = classifyRustExpr(init);
      if (cls.kind === "trivial") return "trivial";
      if (cls.kind === "magic" || cls.kind === "constant-container") {
        return isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
      }
      return "dynamic";
    };
    return bk;
  };

  return {
    aa: (arm, ctxName) => {
      if (arm.type === "match_arm") {
        if (arm.isNamed) {
          inspectRustAttributes(arm, ctxName);
        }
      }
    },
    bf: (node, op, left, right, ctxName) => {
      if (node.type === "binary_expression") {
        if (RUST_FOLD_OPS.has(op)) {
          const l = classifyRustExpr(left);
          const r = classifyRustExpr(right);
          if (
            (l.kind === "trivial" || l.kind === "magic") &&
            (r.kind === "trivial" || r.kind === "magic")
          ) {
            emit(node, Z.OBF, ctxName, Z.mrf(node));
            return true;
          }
        }
      }
      return false;
    },
    bk: makeBk(),
    ce: (root) => {
      if (root.hasError) {
        return true;
      }
      return false;
    },
    ec: (segments) => {
      if (
        typeof segments === "object" &&
        names.isExternalConstArgument(segments)
      )
        return true;
      return false;
    },
    fi: (node, ctxName) => {
      if (node.type === "field_initializer") {
        inspectRustAttributes(node, ctxName);
      }
    },
    fm: (fieldNode, ctxName) => {
      if (fieldNode !== undefined) {
        if (fieldNode !== null && fieldNode.type !== "integer_literal")
          inspectRustNode(fieldNode, ctxName);
        else settled.add(fieldNode?.id);
      }
    },
    gc: (fn, ctxName) => {
      if (fn.type === "generic_function") {
        inspectRustType(fn.childForFieldName("type_arguments"), ctxName, true);
      }
    },
    id: (
      node,
      name,
      ctxName,
      allowUnverifiedTokenTreeIdentifierBinding,
      ce,
      tok,
      path
    ) => {
      if (node.type === "identifier") {
        if (
          isUnverifiedRoot(name) &&
          allowUnverifiedTokenTreeIdentifierBinding
        ) {
          emit(node, Z.UNV, ctxName ?? name, Z.mu(name));
        } else if (ce) {
          const free =
            path.length > 1 ||
            (path.length === 1 &&
              ctx.isUnboundRustItem(name) &&
              (!tok ||
                Z.isRustConstantName(name) ||
                scopes.get(name) !== undefined ||
                names.isImported(name) ||
                names.isReexported(name)));
          if (free && names.isExternalValue(path))
            ctx.emitExternalRust(node, ctxName);
        }
      }
    },
    la: (node, val, pat, ctxName, ok) => {
      if (node.type === "let_declaration") {
        inspectRustNode(node.childForFieldName("alternative"), ctxName);
        if (val === null) ctx.bindRustPattern(pat, "unset");
        else ok();
      }
    },
    mc: (node, recv, method, args, ctxName, pw) => {
      if (node.type === "call_expression") {
        if (recv !== undefined) {
          if (method === "parse" && isRustStringLit(recv)) {
            emit(node, Z.OBF, ctxName, Z.mp(node));
            return true;
          }
          if (
            method === "len" &&
            args.length === 0 &&
            (isRustStringLit(recv) ||
              unwrapRust(recv)?.type === "array_expression")
          ) {
            emit(node, Z.OBF, ctxName, Z.mrl(node));
            return true;
          }
          if (pw) {
            settled.add(recv?.id);
            return true;
          }
        }
      }
      return false;
    },
    nl: (op, arg) => {
      if (op === "-") {
        if (arg.type === "integer_literal" || arg.type === "float_literal") {
          if (arg.isNamed) {
            settled.add(arg.id);
          }
        }
      }
    },
    of: (child) => child.type !== "visibility_modifier",
    pp: (type) => (isTrustedRustType(type) ? "verified" : "input"),
    pw: (rootName) => {
      const ok =
        isTrustedRoot({ name: rootName, policy }) &&
        nameProvenance(rootName) === "verified";
      return ok;
    },
    qp: (part, name) =>
      part === undefined || names.isExternalValue([...part, name]),
    rs: (resolved) => {
      if (resolved.length === 0) return "input";
      return isLiveStateCall({ path: resolved, policy }) ? "verified" : "input";
    },
    sc: (node, pathNode, allowExternalScopedIdentifierInspection, ctxName) => {
      if (node.type === "scoped_identifier") {
        inspectRustType(pathNode, ctxName, true);
        if (
          allowExternalScopedIdentifierInspection &&
          isExternalRustPath(node)
        ) {
          ctx.emitExternalRust(node, ctxName);
          return true;
        }
      }
      return false;
    },
    sp: (fn, args) => {
      if (fn !== null) {
        if (fn.isNamed) {
          if (args.length === 2) {
            settled.add(args[0]?.id);
          }
        }
      }
    },
    ty: (node, ctxName, inExpression) => {
      if (node.type === "scoped_type_identifier") {
        inspectRustConstName(node, ctxName);
        inspectRustType(node.childForFieldName("path"), ctxName, inExpression);
        return true;
      }
      if (node.type === "array_type") {
        const length = node.childForFieldName("length");
        if (
          inExpression ||
          (length !== null && length.type !== "integer_literal")
        )
          inspectRustNode(length, ctxName);
        else settled.add(length?.id);
        return true;
      }
      if (RUST_NESTED_TYPES.has(node.type)) {
        for (const child of rustChildren(node))
          inspectRustType(child, ctxName, inExpression);
        return true;
      }
      return false;
    },
    ub: (name) => {
      const ok = valueOf(name)?.item ?? valueOf(name) === undefined;
      return ok;
    },
    va: (body, enumName, ov) => {
      if (body.type !== "") {
        for (const variant of rustChildren(body)) {
          if (isRustAttribute(variant)) {
            if (variant.isNamed) {
              inspectRustAttribute(variant, enumName);
            }
          }
          ov(variant);
        }
      }
    },
    vo: (name) => {
      const frame = names.blockFrame(name);
      return frame !== undefined && frame > scopes.frameOf(name)
        ? undefined
        : scopes.get(name);
    },
  };
};

const D = {
  classifyNumericRaw,
  isRustCallee,
  loaderMemberRole,
  loaderModuleRole,
  makeRustHooks,
  makeTsHooks,
  tsPropertyName,
};

export const analyzeZeroMagicConstantSource = (
  input: Z.SourceAnalysisInput
): Z.Findings => {
  const target = C.classifyZeroMagicConstantTarget(input);
  if (target === undefined) {
    return Z.unsupportedTargetFinding(input.file);
  }
  const onErr = (findings: Array<C.ZeroMagicConstantFinding>) => {
    findings.push({
      code: "analyzer-unavailable",
      file: input.file,
      category: "syntax-or-target",
      message: "Math analysis failed before completion",
    });
    return findings;
  };
  return G.runSourceDriver(target, input, rustParser, rustRefusal, onErr, D);
};

export const evaluateZeroMagicConstantGate = (input: Z.GateIn): Z.Verdict =>
  G.runGate(input, analyzeZeroMagicConstantSource, (policy, checkedFiles) =>
    C.idleMathPaths({ files: checkedFiles, mathPaths: policy.mathPaths })
  );

export const evaluateZeroMagicConstantGateJson = (raw: string): Z.Verdict =>
  G.runGateJson(raw, evaluateZeroMagicConstantGate);

export const runZeroMagicConstantGateJson = (raw: string): Z.GateOut =>
  G.runGateJsonAsync(raw, prepareRustAnalyzer, evaluateZeroMagicConstantGate);
