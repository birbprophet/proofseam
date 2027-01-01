import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../../contract/index.ts";
import { rustChildren } from "../ast-walker.ts";
import {
  type Binding,
  type BindingKind,
  isLiveStateCall,
  isTrustedRoot,
  meetAll,
  meetProvenance,
  type Provenance,
  type RustNames,
  rustPathSegments,
  type ScopeStack,
  unrawRust,
} from "../zero-magic-provenance.ts";
import {
  isRustConstantName,
  isRustStringLit,
  RUST_COERCE_ASSOC,
  RUST_FOLD_METHODS,
  RUST_FOLD_OPS,
  RUST_TYPE_CONTAINERS,
  RUST_UNWRAPPERS,
  rustAstOps,
  rustBinaryOp,
  rustPlaceRoot,
  rustRootIdent,
  rustSpan,
  rustUnaryOp,
  unwrapRust,
} from "./rust-ast.ts";
import {
  clipExpr,
  type ExprClass,
  HEX_BIN_OCT_RE,
  LEADING_ZERO_INT_RE,
  SCI_RE,
  zmcSharedOps,
} from "./shared.ts";

const { rustPatternNames } = rustAstOps;
const { inferCategory, isCanonicalOne, isCanonicalZero } = zmcSharedOps;

interface RustClassifyDeps {
  readonly file: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly findings: Array<C.ZeroMagicConstantFinding>;
  readonly emitted: Set<string>;
  readonly settled: Set<unknown>;
  readonly scopes: ScopeStack;
  readonly names: RustNames;
  readonly mutated: ReadonlySet<string>;
  readonly classifyNumericRaw: (
    raw: string,
    lang: "ts" | "rust",
    allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
  ) => ExprClass;
  readonly valueOf: (name: string) => Binding | undefined;
  readonly pathCallProvenance: (
    target: RustNode,
    args: ReadonlyArray<RustNode>
  ) => Provenance;
  readonly bindingKindForRustInit: (
    name: string,
    init: RustNode | null
  ) => BindingKind;
  readonly isAllowedRustBase10Pow: (
    baseNode: RustNode | null,
    expNode: RustNode | null
  ) => boolean;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustType: (
    node: RustNode | null,
    ctxName: string | undefined,
    inExpression: boolean
  ) => void;
}

export const makeRustClassifyHelpers = (deps: RustClassifyDeps) => {
  const {
    classifyNumericRaw,
    emitted,
    file,
    findings,
    mutated,
    names,
    policy,
    scopes,
    settled,
  } = deps;

  const nameProvenance = (name: string): Provenance => {
    const binding = deps.valueOf(name);
    if (binding === undefined) {
      if (names.isTrusted([name])) return "verified";
      return names.isImported(name) ||
        names.hasUntrustedGlob() ||
        isTrustedRoot({ name, policy })
        ? "unverified"
        : "input";
    }
    if (binding.prov === "unset") return "unverified";
    return mutated.has(name)
      ? meetProvenance([binding.prov, "input"])
      : binding.prov;
  };

  const isUnverifiedRoot = (name: string): boolean =>
    isTrustedRoot({ name, policy }) && nameProvenance(name) === "unverified";

  const provenanceOf = (node: RustNode | null): Provenance => {
    const cur = unwrapRust(node);
    if (cur === null) return "input";
    switch (cur.type) {
      case "identifier":
        return nameProvenance(unrawRust(cur.text));
      case "field_expression":
        return provenanceOf(cur.childForFieldName("value"));
      case "await_expression":
        return provenanceOf(rustChildren(cur)[0] ?? null);
      case "index_expression":
      case "unary_expression":
      case "expression_statement":
        return meetProvenance([
          "input",
          provenanceOf(rustChildren(cur)[0] ?? null),
        ]);
      case "scoped_identifier":
        return names.isTrusted(rustPathSegments(cur) ?? [])
          ? "verified"
          : "unverified";
      case "call_expression": {
        const fn = cur.childForFieldName("function");
        const target =
          fn?.type === "generic_function"
            ? fn.childForFieldName("function")
            : fn;
        const args = rustChildren(cur.childForFieldName("arguments"));
        if (target === null) return "unverified";
        if (target.type !== "field_expression")
          return deps.pathCallProvenance(target, args);
        const receiver = target.childForFieldName("value");
        const method = target.childForFieldName("field")?.text ?? "";
        const prov = provenanceOf(receiver);
        const live = isLiveStateCall({
          path: [rustPlaceRoot(receiver) ?? "", method],
          policy,
        });
        return prov === "verified" && (RUST_UNWRAPPERS.has(method) || live)
          ? "verified"
          : meetProvenance(["input", prov]);
      }
      case "if_expression":
        return meetAll([
          provenanceOf(cur.childForFieldName("consequence")),
          provenanceOf(cur.childForFieldName("alternative")),
        ]);
      case "else_clause":
      case "block":
        return meetProvenance([
          "input",
          provenanceOf(rustChildren(cur).at(-1) ?? null),
        ]);
      case "match_expression":
        return meetAll(
          A.map(rustChildren(cur.childForFieldName("body")), (arm) =>
            provenanceOf(arm.childForFieldName("value"))
          )
        );
      case "field_initializer":
        return provenanceOf(cur.childForFieldName("value"));
      case "struct_expression":
        return provenanceOf(cur.childForFieldName("body"));
      case "array_expression":
      case "base_field_initializer":
      case "binary_expression":
      case "field_initializer_list":
      case "shorthand_field_initializer":
      case "tuple_expression":
        return meetAll(A.map(rustChildren(cur), provenanceOf));
      case "boolean_literal":
      case "break_expression":
      case "char_literal":
      case "closure_expression":
      case "continue_expression":
      case "field_identifier":
      case "float_literal":
      case "integer_literal":
      case "let_declaration":
      case "return_expression":
      case "self":
      case "string_literal":
      case "unit_expression":
        return "input";
      default:
        return "unverified";
    }
  };

  const isTrustedRustType = (node: RustNode | null): boolean => {
    if (node === null) return false;
    if (node.type === "reference_type")
      return isTrustedRustType(node.childForFieldName("type"));
    const segments = rustPathSegments(node);
    if (segments === undefined || node.type === "primitive_type") return false;
    const args = A.filter(
      rustChildren(node.childForFieldName("type_arguments")),
      (arg) => arg.type !== "lifetime"
    );
    const container =
      args.length > 0 &&
      segments.length === 1 &&
      RUST_TYPE_CONTAINERS.has(segments[0] ?? "") &&
      !names.isImported(segments[0] ?? "");
    return (
      (container || names.isTrusted(segments)) &&
      A.every(args, isTrustedRustType)
    );
  };

  const bindRustPattern = (
    pattern: RustNode | null,
    prov: Provenance,
    init?: RustNode | null
  ): void => {
    const bound: Array<string> = [];
    rustPatternNames(pattern, bound);
    for (const name of bound)
      scopes.set(name, {
        kind:
          init === undefined
            ? "dynamic"
            : deps.bindingKindForRustInit(name, init),
        prov,
      });
  };

  const inspectRustPattern = (
    node: RustNode | null,
    ctxName: string | undefined
  ): void => {
    if (node === null || node.type === "shorthand_field_identifier") return;
    if (node.type === "match_pattern") {
      inspectRustPattern(rustChildren(node)[0] ?? null, ctxName);
      deps.inspectRustNode(node.childForFieldName("condition"), ctxName);
      return;
    }
    if (Str.endsWith("_pattern")(node.type)) {
      const type = node.childForFieldName("type");
      for (const child of rustChildren(node))
        if (child.id === type?.id) deps.inspectRustType(child, ctxName, true);
        else inspectRustPattern(child, ctxName);
      return;
    }
    if (node.type !== "identifier" || isRustConstantName(unrawRust(node.text)))
      deps.inspectRustNode(node, ctxName);
  };

  const emit = (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ): void => {
    settled.add(node.id);
    const span = rustSpan(node);
    const expr = clipExpr(node.text);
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
      category: inferCategory(ctxName, expr),
      message,
    });
  };

  const emitExternalRust = (
    node: RustNode,
    ctxName: string | undefined
  ): void => {
    emit(
      node,
      "untrusted-config-source",
      ctxName ?? clipExpr(node.text),
      `Constant ${clipExpr(node.text)} comes from outside this file without governed module provenance`
    );
  };

  const isTypeOnlyGeneric = (owner: RustNode | null): boolean =>
    owner !== null &&
    owner.type !== "generic_function" &&
    names.takesOnlyTypes(rustPathSegments(owner) ?? []);

  const classifyRustExpr = (node: RustNode | null): ExprClass => {
    if (node === null) return { kind: "dynamic" };
    if (
      node.type === "parenthesized_expression" ||
      node.type === "type_cast_expression" ||
      node.type === "try_expression" ||
      node.type === "reference_expression"
    ) {
      const inner =
        node.type === "type_cast_expression" ||
        node.type === "reference_expression"
          ? node.childForFieldName("value")
          : (rustChildren(node)[0] ?? null);
      return classifyRustExpr(inner);
    }
    if (node.type === "integer_literal" || node.type === "float_literal") {
      return classifyNumericRaw(
        node.text,
        "rust",
        policy.allowedTrivialIdentities
      );
    }
    if (node.type === "unary_expression") {
      const op = rustUnaryOp(node);
      const arg = rustChildren(node)[0] ?? null;
      if (op === "-") {
        if (
          arg !== null &&
          (arg.type === "integer_literal" || arg.type === "float_literal")
        ) {
          if (
            HEX_BIN_OCT_RE.test(Str.trim(arg.text)) ||
            SCI_RE.test(Str.trim(arg.text)) ||
            LEADING_ZERO_INT_RE.test(Str.trim(arg.text)) ||
            isCanonicalZero(arg.text, "rust")
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (isCanonicalOne(arg.text, "rust")) {
            return policy.allowedTrivialIdentities.has("-1")
              ? { kind: "trivial", identity: "-1" }
              : { kind: "magic", code: "hardcoded-magic-constant" };
          }
          return { kind: "magic", code: "hardcoded-magic-constant" };
        }
        const inner = classifyRustExpr(arg);
        if (inner.kind === "trivial" || inner.kind === "magic")
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      if (op === "!") {
        const inner = classifyRustExpr(arg);
        if (inner.kind === "trivial" || inner.kind === "magic")
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      return { kind: "dynamic" };
    }
    if (node.type === "binary_expression") {
      const op = rustBinaryOp(node);
      if (RUST_FOLD_OPS.has(op)) {
        const l = classifyRustExpr(node.childForFieldName("left"));
        const r = classifyRustExpr(node.childForFieldName("right"));
        if (
          (l.kind === "trivial" || l.kind === "magic") &&
          (r.kind === "trivial" || r.kind === "magic")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      return { kind: "dynamic" };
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
        if (method === "parse" && isRustStringLit(recv))
          return { kind: "magic", code: "obfuscated-constant-expression" };
        if (
          method === "len" &&
          args.length === 0 &&
          (isRustStringLit(recv) ||
            unwrapRust(recv)?.type === "array_expression")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
        if (
          (method === "pow" || method === "checked_pow") &&
          args.length === 1 &&
          deps.isAllowedRustBase10Pow(recv, args[0] ?? null)
        )
          return { kind: "dynamic" };
        if (RUST_FOLD_METHODS.has(method) && args.length >= 1) {
          const rc = classifyRustExpr(recv);
          const allConst =
            (rc.kind === "trivial" || rc.kind === "magic") &&
            A.every(args, (a) => {
              const c = classifyRustExpr(a);
              return c.kind === "trivial" || c.kind === "magic";
            });
          if (allConst)
            return { kind: "magic", code: "obfuscated-constant-expression" };
        }
      } else if (target !== null && target.type === "scoped_identifier") {
        const fnName = target.childForFieldName("name")?.text ?? "";
        if (
          RUST_COERCE_ASSOC.has(fnName) &&
          args.length >= 1 &&
          isRustStringLit(args[0] ?? null)
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
        if (
          (fnName === "pow" || fnName === "checked_pow") &&
          args.length === 2 &&
          deps.isAllowedRustBase10Pow(args[0] ?? null, args[1] ?? null)
        )
          return { kind: "dynamic" };
        if (RUST_FOLD_METHODS.has(fnName) && args.length >= 2) {
          const allConst = A.every(args, (a) => {
            const c = classifyRustExpr(a);
            return c.kind === "trivial" || c.kind === "magic";
          });
          if (allConst)
            return { kind: "magic", code: "obfuscated-constant-expression" };
        }
      }
      return { kind: "dynamic" };
    }
    if (node.type === "identifier") {
      const name = unrawRust(node.text);
      const b = deps.valueOf(name)?.kind;
      if (b === "trivial") return { kind: "trivial", identity: "1" };
      if (b === "shadowed-config")
        return { kind: "magic", code: "untrusted-config-source" };
      if (b === "magic")
        return { kind: "magic", code: "aliased-magic-constant" };
      return { kind: "dynamic" };
    }
    if (node.type === "scoped_identifier") {
      const pathNode = node.childForFieldName("path");
      const nameNode = node.childForFieldName("name");
      const name = nameNode !== null ? unrawRust(nameNode.text) : "";
      const pathText = pathNode?.text ?? "";
      if (pathText === "Self" || pathText === "self") {
        const b = deps.valueOf(name)?.kind;
        if (b === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (b === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
      }
      const bPath = deps.valueOf(unrawRust(pathText))?.kind;
      if (bPath === "shadowed-config")
        return { kind: "magic", code: "untrusted-config-source" };
      if (bPath === "magic")
        return { kind: "magic", code: "aliased-magic-constant" };
      return { kind: "dynamic" };
    }
    if (node.type === "field_expression") {
      const rootName = rustRootIdent(node.childForFieldName("value"));
      if (rootName !== undefined) {
        const b = deps.valueOf(rootName)?.kind;
        if (b === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (b === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
      }
      return { kind: "dynamic" };
    }
    if (
      node.type === "struct_expression" ||
      node.type === "array_expression" ||
      node.type === "tuple_expression"
    ) {
      const hasMagic = (n: RustNode): boolean => {
        if (
          n.type === "integer_literal" ||
          n.type === "float_literal" ||
          n.type === "unary_expression" ||
          n.type === "binary_expression" ||
          n.type === "call_expression" ||
          n.type === "identifier"
        ) {
          const c = classifyRustExpr(n);
          return c.kind === "magic" || c.kind === "constant-container";
        }
        return A.some(rustChildren(n), hasMagic);
      };
      return hasMagic(node)
        ? { kind: "constant-container" }
        : { kind: "dynamic" };
    }
    return { kind: "dynamic" };
  };

  return {
    bindRustPattern,
    classifyRustExpr,
    emit,
    emitExternalRust,
    inspectRustPattern,
    isTrustedRustType,
    isTypeOnlyGeneric,
    isUnverifiedRoot,
    nameProvenance,
    provenanceOf,
  };
};
