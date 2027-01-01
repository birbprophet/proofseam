import * as Arr from "effect/Array";
import type { Node as RustNode, Parser } from "web-tree-sitter";

import type * as C from "../../contract/index.ts";
import {
  auditSyntax,
  isRustAttribute,
  RUST_GRAMMAR,
  rustChildren,
  rustGenericRole,
} from "../ast-walker.ts";
import {
  collectRustNames,
  meetProvenance,
  type Provenance,
  rustPathSegments,
  ScopeStack,
  unrawRust,
} from "../zero-magic-provenance.ts";
import * as RA from "./rust-ast.ts";
import { makeRustClassifyHelpers } from "./rust-classify.ts";
import * as RE from "./rust-engine.ts";
import * as RI from "./rust-inspect.ts";
import * as S from "./shared.ts";

const { rustParseErrorFinding, rustPatternNames } = RA.rustAstOps;
const {
  inspectRustEnumVariant,
  isRustTokenIdentUnverified,
  rustUnavailableFinding,
} = RE.rustEngineOps;
const RIO = RI.rustInspectOps;
const { withRustTree } = S.zmcSharedOps;

const runRustDriver = (
  input: {
    readonly file: string;
    readonly source: string;
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
    readonly parser: Parser | undefined;
    readonly refusal: string;
  },
  base: {
    readonly classifyNumericRaw: (
      raw: string,
      lang: "ts" | "rust",
      allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
    ) => S.ExprClass;
    readonly isRustCallee: (node: RustNode) => boolean;
  },
  makeHooks: (ctx: RE.RustDriverCtx) => RE.RustDriverHooks
): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const { file, parser, policy, refusal, source } = input;
  if (parser === undefined) return rustUnavailableFinding(file, refusal);
  return withRustTree(parser, source, (tree) => {
    const root = tree.rootNode;
    const findings: Array<C.ZeroMagicConstantFinding> = [];
    const emitted = new Set<string>();
    const settled = new Set<unknown>();
    const scopes = new ScopeStack();
    const names = collectRustNames({ policy, root });

    const valueOf = (name: string) => hooks.vo(name);
    const mutated = RA.rustMutatedNames(root);

    const pathCallProvenance = (
      target: RustNode,
      args: ReadonlyArray<RustNode>
    ): Provenance =>
      RE.resolveRustPathCall({
        args,
        names,
        onResolved: hooks.rs,
        provenanceOf: rc.provenanceOf,
        target,
        valueOf,
      });

    const isAllowedRustBase10Pow = (
      baseNode: RustNode | null,
      expNode: RustNode | null
    ): boolean => {
      const rootName = RE.rustBase10PowRoot({
        baseNode,
        classifyRustExpr: rc.classifyRustExpr,
        expNode,
      });
      return rootName !== undefined && hooks.pw(rootName);
    };

    const bindingKindForRustInit = (name: string, init: RustNode | null) =>
      hooks.bk(name, init);

    const inspectRustNode = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || !RA.RUST_LEXICAL_ITEMS.has(node.type)) {
        inspectRustSyntax(node, ctxName);
        return;
      }
      names.enter(node, scopes.depth());
      inspectRustSyntax(node, ctxName);
      names.leave();
    };

    const inspectRustAttribute = (
      item: RustNode,
      ctxName: string | undefined
    ) => RE.inspectRustAttr({ ctxName, inspectRustNode, item, names, settled });

    const inspectRustAttributes = (
      owner: RustNode | null,
      ctxName: string | undefined
    ) => RE.inspectRustAttrs({ ctxName, inspectRustAttribute, owner });

    const inspectRustSignature = (
      node: RustNode,
      ctxName: string | undefined
    ) => RE.inspectRustSig({ ctxName, inspectRustType, node });

    const inspectRustType = (
      node: RustNode | null,
      ctxName: string | undefined,
      inExpression: boolean
    ): void => {
      if (node === null) return;
      if (
        RE.inspectRustTypePrefix({
          ctxName,
          inExpression,
          inspectRustAttribute,
          inspectRustConstName,
          inspectRustNode,
          inspectRustType,
          node,
          rustGenericRole,
        })
      )
        return;
      if (node.type === "array_type")
        inspectRustType(
          node.childForFieldName("element"),
          ctxName,
          inExpression
        );
      if (hooks.ty(node, ctxName, inExpression)) return;
      rc.emit(
        node,
        "obfuscated-constant-expression",
        ctxName,
        `Unsupported const generic argument ${S.clipExpr(node.text)} in declared money/risk math path`
      );
    };

    const rc = makeRustClassifyHelpers({
      bindingKindForRustInit,
      classifyNumericRaw: base.classifyNumericRaw,
      emitted,
      file,
      findings,
      inspectRustNode,
      inspectRustType,
      isAllowedRustBase10Pow,
      mutated,
      names,
      pathCallProvenance,
      policy,
      scopes,
      settled,
      valueOf,
    });

    const bindRustParameter = (param: RustNode): void => {
      if (param.type === "self_parameter") {
        scopes.set("self", { kind: "dynamic", prov: "input" });
        return;
      }
      const typed = param.type === "parameter";
      const pattern = typed ? param.childForFieldName("pattern") : param;
      const type = typed ? param.childForFieldName("type") : null;
      rc.bindRustPattern(pattern, hooks.pp(type));
      rc.inspectRustPattern(pattern, undefined);
      inspectRustType(type, undefined, false);
    };

    const isUnboundRustItem = (name: string) => hooks.ub(name);

    const isExternalRustPath = (node: RustNode): boolean => {
      const segments = rustPathSegments(node);
      if (segments !== undefined) return names.isExternalValue(segments);
      const owner = rustChildren(node.childForFieldName("path"))[0];
      const name = unrawRust(node.childForFieldName("name")?.text ?? "");
      return (
        owner?.type !== "qualified_type" ||
        Arr.some(["type", "alias"], (field) =>
          hooks.qp(rustPathSegments(owner.childForFieldName(field)), name)
        )
      );
    };

    const inspectRustConstName = (
      node: RustNode,
      ctxName: string | undefined
    ): void => {
      const segments = rustPathSegments(node) ?? [];
      const direct = segments.length === 1 || segments[0] === "Self";
      const name = (direct ? segments.at(-1) : segments.at(-2)) ?? "";
      const kind = valueOf(name)?.kind;
      if (
        node.parent?.type === "type_arguments" &&
        kind !== "magic" &&
        kind !== "shadowed-config" &&
        !rc.isTypeOnlyGeneric(node.parent.parent) &&
        hooks.ec(segments)
      )
        rc.emitExternalRust(node, ctxName);
      RE.emitRustConstKind({ ctxName, emit: rc.emit, kind, node });
    };

    const inspectRustCallee = (
      fn: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (fn === null) return;
      if (fn.type === "generic_function") {
        inspectRustCallee(fn.childForFieldName("function"), ctxName);
        hooks.gc(fn, ctxName);
      } else if (
        fn.type !== "identifier" ||
        !rc.isUnverifiedRoot(unrawRust(fn.text))
      )
        inspectRustNode(fn, ctxName);
    };

    const prebindRustItems = (items: ReadonlyArray<RustNode>) =>
      RE.prebindRustItems({
        bindingKindForRustInit,
        classifyRustExpr: rc.classifyRustExpr,
        items,
        policy,
        provenanceOf: rc.provenanceOf,
        scopes,
      });

    const rustDeps: RI.RustInspectDeps = {
      bindRustParameter,
      bindRustPattern: rc.bindRustPattern,
      bindingKindForRustInit,
      classifyNumericRaw: base.classifyNumericRaw,
      classifyRustExpr: rc.classifyRustExpr,
      emit: rc.emit,
      inspectRustNode,
      inspectRustPattern: rc.inspectRustPattern,
      inspectRustSignature,
      inspectRustType,
      policy,
      prebindRustItems,
      provenanceOf: rc.provenanceOf,
      scopes,
      settled,
      valueOf,
    };

    const inspectRustSyntax = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || RA.RUST_SKIP_TYPES.has(node.type)) return;
      if (isRustAttribute(node)) {
        inspectRustAttribute(node, ctxName);
        return;
      }
      if (rustGenericRole(node.type) === "type") {
        inspectRustType(node, ctxName, true);
        return;
      }
      if (RIO.inspectRustDecl(rustDeps, node, ctxName)) return;
      if (RIO.inspectRustLiteral(rustDeps, node, ctxName)) return;
      if (node.type === "let_declaration") {
        const pattern = node.childForFieldName("pattern");
        const bound: Array<string> = [];
        rustPatternNames(pattern, bound);
        const val = node.childForFieldName("value");
        const type = node.childForFieldName("type");
        const nameHint = bound[0] ?? ctxName;
        inspectRustType(type, nameHint, false);
        inspectRustNode(val, nameHint);
        hooks.la(node, val, pattern, ctxName, () => {
          if (val !== null)
            RE.bindRustLetValue({
              bindRustPattern: rc.bindRustPattern,
              isTrustedRustType: rc.isTrustedRustType,
              pattern,
              provenanceOf: rc.provenanceOf,
              rustPlaceRoot: RA.rustPlaceRoot,
              type,
              val,
            });
        });
        rc.inspectRustPattern(pattern, nameHint);
        return;
      }
      if (node.type === "match_expression") {
        const value = node.childForFieldName("value");
        const prov = meetProvenance(["input", rc.provenanceOf(value)]);
        inspectRustNode(value, ctxName);
        for (const arm of rustChildren(node.childForFieldName("body"))) {
          if (arm.type !== "match_arm") continue;
          hooks.aa(arm, ctxName);
          RE.inspectRustMatchArm({
            arm,
            bindRustPattern: rc.bindRustPattern,
            ctxName,
            inspectRustNode,
            inspectRustPattern: rc.inspectRustPattern,
            prov,
            scopes,
          });
        }
        return;
      }
      if (node.type === "enum_item") {
        const nm = node.childForFieldName("name");
        const enumName = nm !== null ? unrawRust(nm.text) : ctxName;
        inspectRustSignature(node, enumName);
        const body = node.childForFieldName("body");
        if (body !== null)
          hooks.va(body, enumName, (variant) =>
            inspectRustEnumVariant(variant, enumName, inspectRustNode)
          );
        return;
      }
      if (node.type === "ordered_field_declaration_list") {
        for (const child of rustChildren(node))
          if (hooks.of(child)) inspectRustType(child, ctxName, false);
        return;
      }
      if (node.type === "unary_expression") {
        const op = RA.rustUnaryOp(node);
        const arg = rustChildren(node)[0] ?? null;
        if (
          op === "-" &&
          arg !== null &&
          (arg.type === "integer_literal" || arg.type === "float_literal")
        ) {
          hooks.nl(op, arg);
          RIO.inspectRustUnaryNegLiteral(rustDeps, node, ctxName);
          return;
        }
        RIO.inspectRustUnaryRest(rustDeps, node, op, arg, ctxName);
        return;
      }
      if (node.type === "binary_expression") {
        const op = RA.rustBinaryOp(node);
        const left = node.childForFieldName("left");
        const right = node.childForFieldName("right");
        if (hooks.bf(node, op, left, right, ctxName)) return;
        inspectRustNode(left, ctxName);
        inspectRustNode(right, ctxName);
        return;
      }
      if (node.type === "call_expression") {
        const fn = node.childForFieldName("function");
        const args = rustChildren(node.childForFieldName("arguments"));
        const target =
          fn !== null && fn.type === "generic_function"
            ? fn.childForFieldName("function")
            : fn;
        if (target !== null && target.type === "field_expression") {
          const recv = target.childForFieldName("value");
          const method = target.childForFieldName("field")?.text ?? "";
          const isPow =
            (method === "pow" || method === "checked_pow") &&
            args.length === 1 &&
            isAllowedRustBase10Pow(recv, args[0] ?? null);
          if (isPow) inspectRustNode(args[0] ?? null, ctxName);
          if (hooks.mc(node, recv, method, args, ctxName, isPow)) return;
          if (
            RIO.inspectRustFoldMethodCall(
              rustDeps,
              node,
              recv,
              method,
              args,
              ctxName
            )
          )
            return;
        } else if (target !== null && target.type === "scoped_identifier") {
          const fnName = target.childForFieldName("name")?.text ?? "";
          if (
            (fnName === "pow" || fnName === "checked_pow") &&
            args.length === 2 &&
            isAllowedRustBase10Pow(args[0] ?? null, args[1] ?? null)
          ) {
            inspectRustCallee(fn, ctxName);
            inspectRustNode(args[1] ?? null, ctxName);
            hooks.sp(fn, args, ctxName);
            return;
          }
          if (
            RIO.inspectRustScopedCallRest(rustDeps, node, fnName, args, ctxName)
          )
            return;
        }
        inspectRustCallee(fn, ctxName);
        for (const a of args) inspectRustNode(a, ctxName);
        return;
      }
      if (node.type === "field_expression") {
        const valueNode = node.childForFieldName("value");
        const fieldNode = node.childForFieldName("field");
        if (RIO.checkRustFieldBinding(rustDeps, node, valueNode, ctxName))
          return;
        inspectRustNode(valueNode, ctxName);
        hooks.fm(fieldNode, ctxName);
        return;
      }
      if (node.type === "scoped_identifier") {
        const pathNode = node.childForFieldName("path");
        const nameNode = node.childForFieldName("name");
        const pathText = pathNode?.text ?? "";
        const name = nameNode !== null ? unrawRust(nameNode.text) : "";
        const canExt =
          !base.isRustCallee(node) &&
          valueOf(pathText)?.kind !== "magic" &&
          valueOf(pathText)?.kind !== "shadowed-config";
        if (hooks.sc(node, pathNode, canExt, ctxName)) return;
        RIO.checkRustScopedBinding(rustDeps, node, pathText, name, ctxName);
        return;
      }
      if (node.type === "identifier") {
        const name = unrawRust(node.text);
        if (
          RE.emitRustIdentBinding({
            ctxName,
            emit: rc.emit,
            name,
            node,
            valueOf,
          })
        )
          return;
        const token = node.parent?.type === "token_tree";
        const path = token ? RA.rustTokenPath(node) : [name];
        const unvOk = isRustTokenIdentUnverified(node, name, valueOf, names);
        hooks.id(
          node,
          name,
          ctxName,
          unvOk,
          !base.isRustCallee(node),
          token,
          path
        );
        return;
      }
      if (node.type === "field_initializer") {
        const fieldName = node.childForFieldName("field")?.text;
        hooks.fi(node, ctxName);
        inspectRustNode(node.childForFieldName("value"), fieldName ?? ctxName);
        return;
      }
      for (const child of rustChildren(node)) inspectRustNode(child, ctxName);
    };

    const hooks = makeHooks({
      bindRustPattern: rc.bindRustPattern,
      classifyRustExpr: rc.classifyRustExpr,
      emit: rc.emit,
      emitExternalRust: rc.emitExternalRust,
      inspectRustAttribute,
      inspectRustAttributes,
      inspectRustCallee,
      inspectRustConstName,
      inspectRustNode,
      inspectRustType,
      isAllowedRustBase10Pow,
      isExternalRustPath,
      isTrustedRustType: rc.isTrustedRustType,
      isUnboundRustItem,
      isUnverifiedRoot: rc.isUnverifiedRoot,
      nameProvenance: rc.nameProvenance,
      names,
      policy,
      scopes,
      settled,
      valueOf,
    });

    if (hooks.ce(root)) {
      return rustParseErrorFinding(file, root);
    }

    prebindRustItems(rustChildren(root));
    for (const child of rustChildren(root)) inspectRustNode(child, undefined);
    auditSyntax({
      grammar: RUST_GRAMMAR,
      root,
      settled,
      ...RE.rustAuditHandlers(rc.emit),
    });
    return findings;
  });
};

export const rustDriverOps = { runRustDriver };
