import * as A from "effect/Array";
import * as Str from "effect/String";

import type * as C from "../../contract/index.ts";
import { jsChildren } from "../ast-walker.ts";
import {
  type Binding,
  isTrustedRoot,
  isTrustedTsModule,
  type LoaderRole,
  meetAll,
  meetProvenance,
  type Provenance,
  type ScopeStack,
} from "../zero-magic-provenance.ts";
import {
  type AstNode,
  clipExpr,
  enumMembers,
  type ExprClass,
  HEX_BIN_OCT_RE,
  isRec,
  LEADING_ZERO_INT_RE,
  NODE_MODULE,
  SCI_RE,
  stripJsGlobal,
  TS_COERCE_CALLEES,
  TS_FOLD_OPS,
  TS_FUNCTIONS,
  TS_WRAPPERS,
  tsMemberChain,
  tsStaticString,
  unwrapTs,
  zmcSharedOps,
} from "./shared.ts";

const {
  inferCategory,
  isCanonicalOne,
  isCanonicalZero,
  listProp,
  makeSpanFromOffsets,
  numProp,
  strProp,
  tsNumericRaw,
  tsRootIdent,
} = zmcSharedOps;

interface TsClassifyDeps {
  readonly file: string;
  readonly source: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly starts: ReadonlyArray<number>;
  readonly findings: Array<C.ZeroMagicConstantFinding>;
  readonly emitted: Set<string>;
  readonly settled: Set<unknown>;
  readonly scopes: ScopeStack;
  readonly mutated: ReadonlySet<string>;
  readonly classifyNumericRaw: (
    raw: string,
    lang: "ts" | "rust",
    allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
  ) => ExprClass;
  readonly loaderMemberRole: (
    owner: LoaderRole | undefined,
    key: string | undefined
  ) => LoaderRole | undefined;
  readonly loaderModuleRole: (specifier: unknown) => LoaderRole | undefined;
  readonly tsPropertyName: (node: unknown) => string | undefined;
  readonly loaderRole: (node: unknown) => LoaderRole | undefined;
  readonly callProvenance: (node: AstNode) => Provenance;
  readonly isAllowedBase10LivePow: (
    baseNode: unknown,
    expNode: unknown
  ) => boolean;
  readonly bindPattern: (pat: unknown, init: unknown) => boolean;
}

export const makeTsClassifyHelpers = (deps: TsClassifyDeps) => {
  const {
    classifyNumericRaw,
    emitted,
    file,
    findings,
    loaderMemberRole,
    loaderModuleRole,
    mutated,
    policy,
    scopes,
    settled,
    source,
    starts,
    tsPropertyName,
  } = deps;

  const isGlobal = (name: string): boolean => scopes.get(name) === undefined;

  const globalCallee = (callee: unknown): string => {
    const chain = tsMemberChain(callee);
    return chain === undefined || !isGlobal(chain[0] ?? "")
      ? ""
      : A.join(stripJsGlobal(chain), ".");
  };

  const moduleProvenance = (specifier: string | undefined): Provenance =>
    specifier !== undefined && isTrustedTsModule({ file, specifier, policy })
      ? "verified"
      : "unverified";

  const nameProvenance = (name: string): Provenance => {
    const prov =
      scopes.get(name)?.prov ?? (name === "undefined" ? "input" : "unverified");
    if (prov === "unset") return "unverified";
    return mutated.has(name) ? meetProvenance([prov, "input"]) : prov;
  };

  const isRequireCallee = (callee: unknown): boolean => {
    const cur = unwrapTs(callee);
    const method = tsPropertyName(cur);
    return (
      deps.loaderRole(cur) === "loader" ||
      ((method === "call" || method === "apply") &&
        isRec(cur) &&
        deps.loaderRole(cur["object"]) === "loader")
    );
  };

  const provenanceOf = (node: unknown): Provenance => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return "input";
    const t = strProp(cur, "type") ?? "";
    if (t === "Identifier") return nameProvenance(strProp(cur, "name") ?? "");
    if (t === "MemberExpression") return provenanceOf(cur["object"]);
    if (t === "ChainExpression") return provenanceOf(cur["expression"]);
    if (t === "AwaitExpression" || t === "YieldExpression")
      return provenanceOf(cur["argument"]);
    if (t === "CallExpression" || t === "NewExpression")
      return deps.callProvenance(cur);
    if (t === "ImportExpression")
      return moduleProvenance(tsStaticString(cur["source"]));
    if (t === "Literal" || t === "ThisExpression" || TS_FUNCTIONS.has(t))
      return "input";
    if (t === "ConditionalExpression")
      return meetAll([
        provenanceOf(cur["consequent"]),
        provenanceOf(cur["alternate"]),
      ]);
    if (t === "Property") return provenanceOf(cur["value"]);
    if (t === "AssignmentExpression") return provenanceOf(cur["right"]);
    if (t === "SequenceExpression")
      return provenanceOf(listProp(cur, "expressions").at(-1));
    if (t === "TaggedTemplateExpression" || t === "MetaProperty")
      return "unverified";
    return meetAll(A.map(jsChildren(cur), provenanceOf));
  };

  const isExternalRoot = (name: string): boolean =>
    scopes.get(name)?.external === true &&
    nameProvenance(name) === "unverified";

  const isModuleLoad = (node: unknown): boolean => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return false;
    const t = strProp(cur, "type");
    if (t === "AwaitExpression") return isModuleLoad(cur["argument"]);
    if (t === "ChainExpression") return isModuleLoad(cur["expression"]);
    if (t === "MemberExpression") return isModuleLoad(cur["object"]);
    return (
      t === "ImportExpression" ||
      (t === "CallExpression" && isRequireCallee(cur["callee"]))
    );
  };

  const isExternalLoad = (node: unknown): boolean =>
    isModuleLoad(node) && provenanceOf(node) === "unverified";

  const patternProvenance = (
    pat: unknown,
    prov: Provenance
  ): ReadonlyArray<readonly [string, Provenance]> => {
    if (!isRec(pat)) return [];
    const t = strProp(pat, "type");
    if (t === "Identifier") return [[strProp(pat, "name") ?? "", prov]];
    if (t === "AssignmentPattern")
      return patternProvenance(
        pat["left"],
        meetProvenance([prov, provenanceOf(pat["right"])])
      );
    if (t === "RestElement") return patternProvenance(pat["argument"], prov);
    if (t === "TSParameterProperty")
      return patternProvenance(pat["parameter"], prov);
    if (t === "Property") return patternProvenance(pat["value"], prov);
    if (t === "ArrayPattern" || t === "ObjectPattern")
      return A.flatMap(
        listProp(pat, t === "ArrayPattern" ? "elements" : "properties"),
        (child) => patternProvenance(child, prov)
      );
    return [];
  };

  const declarePattern = (pat: unknown, prov: Provenance): void => {
    for (const [name, met] of patternProvenance(pat, prov))
      scopes.set(name, { kind: "dynamic", prov: met });
  };

  const spanOf = (node: AstNode): C.ZeroMagicConstantSpan => {
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return makeSpanFromOffsets(starts, s, e);
  };

  const textOf = (node: AstNode): string => {
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return clipExpr(Str.slice(s, e)(source));
  };

  const emit = (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    contextName: string | undefined,
    message: string
  ): void => {
    settled.add(node);
    const span = spanOf(node);
    const expr = textOf(node);
    const key = `${String(span.start)}:${String(span.end)}:${code}`;
    if (emitted.has(key)) return;
    emitted.add(key);
    findings.push({
      code,
      file,
      span,
      line: span.line,
      column: span.column,
      expression: expr,
      category: inferCategory(contextName, expr),
      message,
    });
  };

  const emitExternalLoad = (
    node: unknown,
    ctxName: string | undefined
  ): void => {
    if (isRec(node))
      emit(
        node,
        "untrusted-config-source",
        ctxName ?? textOf(node),
        `Value ${textOf(node)} is loaded from a module without governed provenance`
      );
  };

  const classifyExpr = (node: unknown): ExprClass => {
    if (!isRec(node)) return { kind: "dynamic" };
    const t = strProp(node, "type") ?? "";
    if (TS_WRAPPERS.has(t)) return classifyExpr(node["expression"]);
    if (t === "SequenceExpression") {
      const exprs = listProp(node, "expressions");
      const last = exprs[exprs.length - 1];
      return classifyExpr(last);
    }
    const rawNum = tsNumericRaw(node, source);
    if (rawNum !== undefined)
      return classifyNumericRaw(rawNum, "ts", policy.allowedTrivialIdentities);
    if (t === "UnaryExpression") {
      const op = strProp(node, "operator") ?? "";
      const arg = node["argument"];
      if (op === "-") {
        const directRaw = tsNumericRaw(arg, source);
        if (directRaw !== undefined) {
          if (
            HEX_BIN_OCT_RE.test(Str.trim(directRaw)) ||
            SCI_RE.test(Str.trim(directRaw)) ||
            LEADING_ZERO_INT_RE.test(Str.trim(directRaw)) ||
            isCanonicalZero(directRaw, "ts")
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (isCanonicalOne(directRaw, "ts")) {
            return policy.allowedTrivialIdentities.has("-1")
              ? { kind: "trivial", identity: "-1" }
              : { kind: "magic", code: "hardcoded-magic-constant" };
          }
          return { kind: "magic", code: "hardcoded-magic-constant" };
        }
        const inner = classifyExpr(arg);
        if (inner.kind === "trivial" || inner.kind === "magic")
          return { kind: "magic", code: "obfuscated-constant-expression" };
        if (tsStaticString(arg) !== undefined)
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      if (op === "+" || op === "~") {
        const inner = classifyExpr(arg);
        if (
          inner.kind === "trivial" ||
          inner.kind === "magic" ||
          tsStaticString(arg) !== undefined
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      return { kind: "dynamic" };
    }
    if (t === "BinaryExpression") {
      const op = strProp(node, "operator") ?? "";
      if (
        op === "**" &&
        deps.isAllowedBase10LivePow(node["left"], node["right"])
      )
        return { kind: "dynamic" };
      if (TS_FOLD_OPS.has(op)) {
        const l = classifyExpr(node["left"]);
        const r = classifyExpr(node["right"]);
        if (
          (l.kind === "trivial" || l.kind === "magic") &&
          (r.kind === "trivial" || r.kind === "magic")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      return { kind: "dynamic" };
    }
    if (t === "CallExpression") {
      const calleeName = globalCallee(node["callee"]);
      const args = listProp(node, "arguments");
      if (
        calleeName === "Math.pow" &&
        args.length === 2 &&
        deps.isAllowedBase10LivePow(args[0], args[1])
      )
        return { kind: "dynamic" };
      if (TS_COERCE_CALLEES.has(calleeName) && args.length >= 1) {
        const first = args[0];
        if (tsStaticString(first) !== undefined)
          return { kind: "magic", code: "obfuscated-constant-expression" };
        const fc = classifyExpr(first);
        if (fc.kind === "magic") {
          if (
            fc.code === "untrusted-config-source" ||
            fc.code === "aliased-magic-constant"
          )
            return fc;
          return { kind: "magic", code: "obfuscated-constant-expression" };
        }
        if (fc.kind === "trivial")
          return { kind: "trivial", identity: fc.identity };
      }
      if (Str.startsWith("Math.")(calleeName) && args.length > 0) {
        const allConst = A.every(args, (a) => {
          const c = classifyExpr(a);
          return c.kind === "trivial" || c.kind === "magic";
        });
        if (allConst)
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      return { kind: "dynamic" };
    }
    if (t === "Identifier") {
      const name = strProp(node, "name") ?? "";
      const b = scopes.kind(name);
      if (b === "trivial") return { kind: "trivial", identity: "1" };
      if (b === "shadowed-config")
        return { kind: "magic", code: "untrusted-config-source" };
      if (b === "magic")
        return { kind: "magic", code: "aliased-magic-constant" };
      return { kind: "dynamic" };
    }
    if (t === "MemberExpression") {
      let propName: string | undefined;
      if (node["computed"] === true) {
        propName = tsStaticString(node["property"]);
      } else if (isRec(node["property"])) {
        propName = strProp(node["property"], "name");
      }
      if (propName === "length") {
        const obj = unwrapTs(node["object"]);
        if (
          tsStaticString(obj) !== undefined ||
          (isRec(obj) && obj["type"] === "ArrayExpression")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      const root = tsRootIdent(node["object"]);
      if (root !== undefined) {
        const b = scopes.kind(root);
        if (b === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (b === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
      }
      const objCls = classifyExpr(node["object"]);
      if (objCls.kind === "constant-container")
        return { kind: "magic", code: "obfuscated-constant-expression" };
      return { kind: "dynamic" };
    }
    if (t === "ArrayExpression") {
      const hasMagic = A.some(listProp(node, "elements"), (el) => {
        const c = classifyExpr(el);
        return c.kind === "magic" || c.kind === "constant-container";
      });
      return hasMagic ? { kind: "constant-container" } : { kind: "dynamic" };
    }
    if (t === "ObjectExpression") {
      const hasMagic = A.some(listProp(node, "properties"), (prop) => {
        if (!isRec(prop)) return false;
        const val =
          prop["type"] === "SpreadElement" ? prop["argument"] : prop["value"];
        const c = classifyExpr(val);
        return c.kind === "magic" || c.kind === "constant-container";
      });
      return hasMagic ? { kind: "constant-container" } : { kind: "dynamic" };
    }
    if (t === "ConditionalExpression") {
      const c1 = classifyExpr(node["consequent"]);
      const c2 = classifyExpr(node["alternate"]);
      if (
        (c1.kind === "trivial" || c1.kind === "magic") &&
        (c2.kind === "trivial" || c2.kind === "magic") &&
        (c1.kind === "magic" || c2.kind === "magic")
      )
        return { kind: "magic", code: "obfuscated-constant-expression" };
      return { kind: "dynamic" };
    }
    return { kind: "dynamic" };
  };

  const enumBinding = (decl: AstNode, name: string): Binding => {
    const hasMagicMember = A.some(enumMembers(decl), (m) => {
      const init = isRec(m) ? m["initializer"] : undefined;
      return (
        init !== null &&
        init !== undefined &&
        classifyExpr(init).kind !== "trivial"
      );
    });
    const magic = isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
    return { kind: hasMagicMember ? magic : "dynamic", prov: "input" };
  };

  const prebindBlockDecls = (stmts: ReadonlyArray<unknown>): void => {
    const vars: Array<AstNode> = [];
    const enums: Array<AstNode> = [];
    for (const stmt of stmts) {
      if (!isRec(stmt)) continue;
      const decl = Str.startsWith("Export")(strProp(stmt, "type") ?? "")
        ? stmt["declaration"]
        : stmt;
      if (!isRec(decl)) continue;
      const t = strProp(decl, "type") ?? "";
      if (t === "VariableDeclaration") {
        for (const d of listProp(decl, "declarations")) {
          if (!isRec(d)) continue;
          declarePattern(d["id"], "unset");
          if (d["init"] !== null && d["init"] !== undefined) vars.push(d);
        }
        continue;
      }
      const name = strProp(decl["id"], "name");
      if (name === undefined) continue;
      if (t === "TSEnumDeclaration") enums.push(decl);
      else if (TS_FUNCTIONS.has(t) || t === "TSModuleDeclaration")
        scopes.set(name, { kind: "dynamic", prov: "input" });
      else if (t === "TSImportEqualsDeclaration") {
        const ref = decl["moduleReference"];
        scopes.set(name, {
          kind: "dynamic",
          prov: isRec(ref)
            ? moduleProvenance(tsStaticString(ref["expression"]))
            : "unverified",
          external: true,
          role: isRec(ref) ? loaderModuleRole(ref["expression"]) : undefined,
          path: [],
        });
      }
    }
    for (let pass = 0; pass < 16; pass += 1) {
      let changed = false;
      for (const d of vars)
        changed = deps.bindPattern(d["id"], d["init"]) || changed;
      for (const d of enums) {
        const name = strProp(d["id"], "name") ?? "";
        changed = scopes.set(name, enumBinding(d, name)) || changed;
      }
      if (!changed) break;
    }
  };

  const bindImports = (stmts: ReadonlyArray<unknown>): void => {
    for (const stmt of stmts) {
      if (!isRec(stmt) || stmt["type"] !== "ImportDeclaration") continue;
      const prov = moduleProvenance(tsStaticString(stmt["source"]));
      const isNodeModule = NODE_MODULE.has(
        tsStaticString(stmt["source"]) ?? ""
      );
      for (const spec of listProp(stmt, "specifiers")) {
        if (!isRec(spec)) continue;
        const name = strProp(spec["local"], "name");
        if (name === undefined) continue;
        const imported =
          strProp(spec["imported"], "name") ?? tsStaticString(spec["imported"]);
        scopes.set(name, {
          kind: "dynamic",
          prov,
          external: true,
          role: isNodeModule
            ? loaderMemberRole("namespace", imported ?? "default")
            : undefined,
          path:
            spec["type"] === "ImportNamespaceSpecifier"
              ? []
              : [imported ?? "default"],
        });
      }
    }
  };

  return {
    bindImports,
    classifyExpr,
    declarePattern,
    emit,
    emitExternalLoad,
    globalCallee,
    isExternalLoad,
    isExternalRoot,
    isGlobal,
    isModuleLoad,
    isRequireCallee,
    moduleProvenance,
    nameProvenance,
    patternProvenance,
    prebindBlockDecls,
    provenanceOf,
    textOf,
  };
};
