import * as A from "effect/Array";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../../contract/index.ts";
import { rustChildren } from "../ast-walker.ts";
import {
  type Binding,
  type BindingKind,
  meetProvenance,
  type Provenance,
  type ScopeStack,
  unrawRust,
} from "../zero-magic-provenance.ts";
import {
  isRustStringLit,
  RUST_COERCE_ASSOC,
  RUST_FOLD_METHODS,
  rustAstOps,
  rustRootIdent,
} from "./rust-ast.ts";
import { clipExpr, type ExprClass } from "./shared.ts";

const { rustPatternNames } = rustAstOps;

export interface RustInspectDeps {
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly settled: Set<unknown>;
  readonly scopes: ScopeStack;
  readonly classifyNumericRaw: (
    raw: string,
    lang: "ts" | "rust",
    allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
  ) => ExprClass;
  readonly valueOf: (name: string) => Binding | undefined;
  readonly provenanceOf: (node: RustNode | null) => Provenance;
  readonly bindingKindForRustInit: (
    name: string,
    init: RustNode | null
  ) => BindingKind;
  readonly bindRustPattern: (
    pattern: RustNode | null,
    prov: Provenance,
    init?: RustNode | null
  ) => void;
  readonly bindRustParameter: (param: RustNode) => void;
  readonly classifyRustExpr: (node: RustNode | null) => ExprClass;
  readonly emit: (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void;
  readonly prebindRustItems: (items: ReadonlyArray<RustNode>) => void;
  readonly inspectRustPattern: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustType: (
    node: RustNode | null,
    ctxName: string | undefined,
    inExpression: boolean
  ) => void;
  readonly inspectRustSignature: (
    node: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
}

const inspectRustDecl = (
  deps: RustInspectDeps,
  node: RustNode,
  ctxName: string | undefined
): boolean => {
  if (node.type === "const_item" || node.type === "static_item") {
    const nm = node.childForFieldName("name");
    const name = nm !== null ? unrawRust(nm.text) : ctxName;
    const val = node.childForFieldName("value");
    deps.inspectRustType(node.childForFieldName("type"), name, false);
    deps.inspectRustNode(val, name);
    if (name !== undefined)
      deps.scopes.set(name, {
        kind: deps.bindingKindForRustInit(name, val),
        prov: deps.provenanceOf(val),
        item: true,
      });
    return true;
  }
  if (node.type === "assignment_expression") {
    const left = node.childForFieldName("left");
    const right = node.childForFieldName("right");
    const assigned: Array<string> = [];
    rustPatternNames(left, assigned);
    deps.inspectRustNode(right, assigned[0] ?? ctxName);
    for (const n of assigned)
      deps.scopes.assign(n, {
        kind: deps.bindingKindForRustInit(n, right),
        prov: deps.provenanceOf(right),
      });
    if (assigned.length === 0) deps.inspectRustNode(left, ctxName);
    return true;
  }
  if (
    node.type === "function_item" ||
    node.type === "function_signature_item"
  ) {
    const fnName = node.childForFieldName("name");
    const nextCtx = fnName !== null ? unrawRust(fnName.text) : ctxName;
    deps.scopes.push();
    for (const p of rustChildren(node.childForFieldName("parameters")))
      deps.bindRustParameter(p);
    deps.inspectRustSignature(node, nextCtx);
    deps.inspectRustNode(node.childForFieldName("body"), nextCtx);
    deps.scopes.pop();
    return true;
  }
  if (node.type === "closure_expression") {
    deps.scopes.push();
    for (const p of rustChildren(node.childForFieldName("parameters")))
      deps.bindRustParameter(p);
    deps.inspectRustSignature(node, ctxName);
    deps.inspectRustNode(node.childForFieldName("body"), ctxName);
    deps.scopes.pop();
    return true;
  }
  if (node.type === "if_expression" || node.type === "while_expression") {
    deps.scopes.push();
    deps.inspectRustNode(node.childForFieldName("condition"), ctxName);
    deps.inspectRustNode(
      node.childForFieldName("consequence") ?? node.childForFieldName("body"),
      ctxName
    );
    deps.scopes.pop();
    deps.inspectRustNode(node.childForFieldName("alternative"), ctxName);
    return true;
  }
  if (node.type === "let_condition") {
    const value = node.childForFieldName("value");
    const pattern = node.childForFieldName("pattern");
    deps.inspectRustNode(value, ctxName);
    deps.bindRustPattern(
      pattern,
      meetProvenance(["input", deps.provenanceOf(value)])
    );
    deps.inspectRustPattern(pattern, ctxName);
    return true;
  }
  if (node.type === "for_expression") {
    const value = node.childForFieldName("value");
    const pattern = node.childForFieldName("pattern");
    deps.inspectRustNode(value, ctxName);
    deps.scopes.push();
    deps.bindRustPattern(
      pattern,
      meetProvenance(["input", deps.provenanceOf(value)])
    );
    deps.inspectRustPattern(pattern, ctxName);
    deps.inspectRustNode(node.childForFieldName("body"), ctxName);
    deps.scopes.pop();
    return true;
  }
  if (node.type === "macro_invocation") {
    for (const child of rustChildren(node))
      if (child.type === "token_tree") deps.inspectRustNode(child, ctxName);
    return true;
  }
  if (node.type === "block" || node.type === "declaration_list") {
    deps.scopes.push();
    deps.prebindRustItems(rustChildren(node));
    for (const child of rustChildren(node))
      deps.inspectRustNode(child, ctxName);
    deps.scopes.pop();
    return true;
  }
  if (
    node.type === "mod_item" ||
    node.type === "impl_item" ||
    node.type === "trait_item" ||
    node.type === "struct_item" ||
    node.type === "union_item"
  ) {
    deps.inspectRustSignature(node, ctxName);
    deps.inspectRustNode(node.childForFieldName("body"), ctxName);
    return true;
  }
  if (node.type === "field_declaration") {
    deps.inspectRustType(node.childForFieldName("type"), ctxName, false);
    return true;
  }
  if (node.type === "type_item" || node.type === "associated_type") {
    deps.inspectRustSignature(node, ctxName);
    return true;
  }
  return false;
};

const inspectRustUnaryNegLiteral = (
  deps: RustInspectDeps,
  node: RustNode,
  ctxName: string | undefined
): void => {
  const cls = deps.classifyRustExpr(node);
  if (cls.kind === "magic") {
    deps.emit(
      node,
      cls.code,
      ctxName,
      cls.code === "obfuscated-constant-expression"
        ? `Obfuscated unary Rust numeric constant ${clipExpr(node.text)} in declared money/risk math path`
        : `Hardcoded negative Rust constant ${clipExpr(node.text)} in declared money/risk math path`
    );
  }
};

const inspectRustUnaryRest = (
  deps: RustInspectDeps,
  node: RustNode,
  op: string,
  arg: RustNode | null,
  ctxName: string | undefined
): void => {
  if (op === "-" || op === "!") {
    const cls = deps.classifyRustExpr(node);
    if (cls.kind === "magic") {
      deps.emit(
        node,
        cls.code,
        ctxName,
        `Obfuscated unary Rust constant expression ${clipExpr(node.text)} in declared money/risk math path`
      );
      return;
    }
  }
  deps.inspectRustNode(arg, ctxName);
};

const inspectRustLiteral = (
  deps: RustInspectDeps,
  node: RustNode,
  ctxName: string | undefined
): boolean => {
  if (node.type === "integer_literal" || node.type === "float_literal") {
    deps.settled.add(node.id);
    const cls = deps.classifyNumericRaw(
      node.text,
      "rust",
      deps.policy.allowedTrivialIdentities
    );
    if (cls.kind === "magic") {
      deps.emit(
        node,
        cls.code,
        ctxName,
        cls.code === "obfuscated-constant-expression"
          ? `Obfuscated Rust numeric literal ${clipExpr(node.text)} in declared money/risk math path`
          : `Hardcoded Rust numeric constant ${clipExpr(node.text)} in declared money/risk math path`
      );
    }
    return true;
  }
  return false;
};

const inspectRustFoldMethodCall = (
  deps: RustInspectDeps,
  node: RustNode,
  recv: RustNode | null,
  method: string,
  args: ReadonlyArray<RustNode>,
  ctxName: string | undefined
): boolean => {
  if (!RUST_FOLD_METHODS.has(method) || args.length < 1) return false;
  const rc = deps.classifyRustExpr(recv);
  const allConst =
    (rc.kind === "trivial" || rc.kind === "magic") &&
    A.every(args, (a) => {
      const c = deps.classifyRustExpr(a);
      return c.kind === "trivial" || c.kind === "magic";
    });
  if (!allConst) return false;
  deps.emit(
    node,
    "obfuscated-constant-expression",
    ctxName,
    `Constant-folded Rust call ${clipExpr(node.text)} in declared money/risk math path`
  );
  if (
    rc.kind === "magic" &&
    (rc.code === "untrusted-config-source" ||
      rc.code === "aliased-magic-constant")
  )
    deps.inspectRustNode(recv, ctxName);
  for (const a of args) {
    const c = deps.classifyRustExpr(a);
    if (
      c.kind === "magic" &&
      (c.code === "untrusted-config-source" ||
        c.code === "aliased-magic-constant")
    )
      deps.inspectRustNode(a, ctxName);
  }
  return true;
};

const inspectRustScopedCallRest = (
  deps: RustInspectDeps,
  node: RustNode,
  fnName: string,
  args: ReadonlyArray<RustNode>,
  ctxName: string | undefined
): boolean => {
  if (
    RUST_COERCE_ASSOC.has(fnName) &&
    args.length >= 1 &&
    isRustStringLit(args[0] ?? null)
  ) {
    deps.emit(
      node,
      "obfuscated-constant-expression",
      ctxName,
      `String-parsed numeric constant ${clipExpr(node.text)} in declared money/risk math path`
    );
    return true;
  }
  if (RUST_FOLD_METHODS.has(fnName) && args.length >= 2) {
    const allConst = A.every(args, (a) => {
      const c = deps.classifyRustExpr(a);
      return c.kind === "trivial" || c.kind === "magic";
    });
    if (allConst) {
      deps.emit(
        node,
        "obfuscated-constant-expression",
        ctxName,
        `Constant-folded Rust call ${clipExpr(node.text)} in declared money/risk math path`
      );
      for (const a of args) {
        const c = deps.classifyRustExpr(a);
        if (
          c.kind === "magic" &&
          (c.code === "untrusted-config-source" ||
            c.code === "aliased-magic-constant")
        )
          deps.inspectRustNode(a, ctxName);
      }
      return true;
    }
  }
  return false;
};

const checkRustFieldBinding = (
  deps: RustInspectDeps,
  node: RustNode,
  valueNode: RustNode | null,
  ctxName: string | undefined
): boolean => {
  const rootName = rustRootIdent(valueNode);
  if (rootName === undefined) return false;
  const b = deps.valueOf(rootName)?.kind;
  if (b === "shadowed-config") {
    deps.emit(
      node,
      "untrusted-config-source",
      ctxName ?? clipExpr(node.text),
      `Field read ${clipExpr(node.text)} from locally shadowed config/state binding`
    );
    return true;
  }
  if (b === "magic") {
    deps.emit(
      node,
      "aliased-magic-constant",
      ctxName ?? clipExpr(node.text),
      `Field read ${clipExpr(node.text)} from local magic-constant binding`
    );
    return true;
  }
  return false;
};

const checkRustScopedBinding = (
  deps: RustInspectDeps,
  node: RustNode,
  pathText: string,
  name: string,
  ctxName: string | undefined
): void => {
  if (pathText === "Self" || pathText === "self") {
    const b = deps.valueOf(name)?.kind;
    if (b === "shadowed-config") {
      deps.emit(
        node,
        "untrusted-config-source",
        ctxName ?? name,
        `Locally shadowed config/state binding ${clipExpr(node.text)}`
      );
      return;
    }
    if (b === "magic") {
      deps.emit(
        node,
        "aliased-magic-constant",
        ctxName ?? name,
        `Aliased magic constant ${clipExpr(node.text)} used in declared money/risk math path`
      );
      return;
    }
  }
  const bPath = deps.valueOf(unrawRust(pathText))?.kind;
  if (bPath === "shadowed-config") {
    deps.emit(
      node,
      "untrusted-config-source",
      ctxName ?? clipExpr(node.text),
      `Locally shadowed config/state binding ${clipExpr(node.text)}`
    );
    return;
  }
  if (bPath === "magic") {
    deps.emit(
      node,
      "aliased-magic-constant",
      ctxName ?? clipExpr(node.text),
      `Aliased magic constant ${clipExpr(node.text)} used in declared money/risk math path`
    );
  }
};

export const rustInspectOps = {
  checkRustFieldBinding,
  checkRustScopedBinding,
  inspectRustDecl,
  inspectRustFoldMethodCall,
  inspectRustLiteral,
  inspectRustScopedCallRest,
  inspectRustUnaryNegLiteral,
  inspectRustUnaryRest,
};
