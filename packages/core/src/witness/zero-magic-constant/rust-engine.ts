import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../../contract/index.ts";
import {
  isRustAttribute,
  rustAttributeValues,
  rustChildren,
} from "../ast-walker.ts";
import {
  type Binding,
  type BindingKind,
  isTrustedRoot,
  meetAll,
  meetProvenance,
  type Provenance,
  type RustNames,
  rustPathSegments,
  type ScopeStack,
  unrawRust,
} from "../zero-magic-provenance.ts";
import { RUST_VALUE_WRAPPERS, rustRootIdent, unwrapRust } from "./rust-ast.ts";
import { clipExpr, type ExprClass, RUST_BASE10_RE } from "./shared.ts";

interface RustItemDecl {
  readonly name: string;
  readonly init: RustNode | null;
}

const rustUnavailableFinding = (
  file: string,
  refusal: string
): ReadonlyArray<C.ZeroMagicConstantFinding> => [
  {
    category: "syntax-or-target",
    code: "analyzer-unavailable",
    file,
    message: `Rust analyzer unavailable, refusing ${file}: ${refusal}`,
  },
];

export const resolveRustPathCall = (deps: {
  readonly target: RustNode;
  readonly args: ReadonlyArray<RustNode>;
  readonly names: RustNames;
  readonly valueOf: (name: string) => Binding | undefined;
  readonly provenanceOf: (node: RustNode | null) => Provenance;
  readonly onResolved: (resolved: ReadonlyArray<string>) => Provenance;
}): Provenance => {
  const { args, names, onResolved, provenanceOf, target, valueOf } = deps;
  const segments = rustPathSegments(target);
  const first = segments?.[0];
  if (segments === undefined || first === undefined) return "unverified";
  const head = target.childForFieldName("path");
  if (
    head?.type === "primitive_type" ||
    /^(?:[iu](?:8|16|32|64|128|size)|f(?:32|64))$/u.test(first) ||
    (segments.length === 1 && RUST_VALUE_WRAPPERS.has(first))
  )
    return meetAll(A.map(args, provenanceOf));
  if (first === "Self") return "input";
  if (segments.length === 1) {
    const local = valueOf(first);
    if (local !== undefined) return meetProvenance(["input", local.prov]);
  }
  if (names.isLocal(segments)) return "input";
  const resolved = names.resolve(segments);
  if (resolved === undefined || !names.isTrustedCall(segments))
    return "unverified";
  return onResolved(resolved);
};

export const rustBase10PowRoot = (deps: {
  readonly baseNode: RustNode | null;
  readonly expNode: RustNode | null;
  readonly classifyRustExpr: (node: RustNode | null) => ExprClass;
}): string | undefined => {
  const base = unwrapRust(deps.baseNode);
  if (
    base === null ||
    (base.type !== "integer_literal" && base.type !== "float_literal") ||
    !RUST_BASE10_RE.test(Str.trim(base.text))
  )
    return undefined;
  if (deps.classifyRustExpr(deps.expNode).kind !== "dynamic") return undefined;
  return rustRootIdent(deps.expNode);
};

export const prebindRustItems = (deps: {
  readonly items: ReadonlyArray<RustNode>;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly scopes: ScopeStack;
  readonly classifyRustExpr: (node: RustNode | null) => ExprClass;
  readonly bindingKindForRustInit: (
    name: string,
    init: RustNode | null
  ) => BindingKind;
  readonly provenanceOf: (node: RustNode | null) => Provenance;
}): void => {
  const {
    bindingKindForRustInit,
    classifyRustExpr,
    items,
    policy,
    provenanceOf,
    scopes,
  } = deps;
  const constantBinding = (name: string): Binding => ({
    kind: isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic",
    prov: "input",
  });
  const decls: Array<RustItemDecl> = [];
  for (const item of items) {
    if (item.type === "const_item" || item.type === "static_item") {
      const nm = item.childForFieldName("name");
      if (nm !== null) {
        decls.push({
          init: item.childForFieldName("value"),
          name: unrawRust(nm.text),
        });
      }
    } else if (item.type === "enum_item") {
      const nm = item.childForFieldName("name");
      const body = item.childForFieldName("body");
      if (nm !== null && body !== null) {
        const hasMagic = A.some(rustChildren(body), (v) => {
          if (v.type !== "enum_variant") return false;
          const val = v.childForFieldName("value");
          return val !== null && classifyRustExpr(val).kind !== "trivial";
        });
        if (hasMagic) {
          const enumName = unrawRust(nm.text);
          scopes.set(enumName, constantBinding(enumName));
        }
      }
    } else if (item.type === "mod_item") {
      const nm = item.childForFieldName("name");
      const body = item.childForFieldName("body");
      if (nm !== null && body !== null) {
        const hasMagicConst = A.some(rustChildren(body), (c) => {
          if (c.type !== "const_item" && c.type !== "static_item") return false;
          const val = c.childForFieldName("value");
          return val !== null && classifyRustExpr(val).kind !== "trivial";
        });
        if (hasMagicConst) {
          const modName = unrawRust(nm.text);
          scopes.set(modName, constantBinding(modName));
        }
      }
    }
  }
  for (let pass = 0; pass < 16; pass += 1) {
    let changed = false;
    for (const { init, name } of decls)
      changed =
        scopes.set(name, {
          item: true,
          kind: bindingKindForRustInit(name, init),
          prov: provenanceOf(init),
        }) || changed;
    if (!changed) break;
  }
};

export const inspectRustAttr = (deps: {
  readonly item: RustNode;
  readonly ctxName: string | undefined;
  readonly settled: Set<unknown>;
  readonly names: RustNames;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
}): void => {
  deps.settled.add(deps.item.id);
  for (const value of rustAttributeValues({
    isShadowed: deps.names.isImported,
    item: deps.item,
  }))
    deps.inspectRustNode(value, deps.ctxName);
};

export const inspectRustAttrs = (deps: {
  readonly owner: RustNode | null;
  readonly ctxName: string | undefined;
  readonly inspectRustAttribute: (
    item: RustNode,
    ctxName: string | undefined
  ) => void;
}): void => {
  for (const child of rustChildren(deps.owner))
    if (isRustAttribute(child)) deps.inspectRustAttribute(child, deps.ctxName);
};

export const inspectRustSig = (deps: {
  readonly node: RustNode;
  readonly ctxName: string | undefined;
  readonly inspectRustType: (
    node: RustNode | null,
    ctxName: string | undefined,
    inExpression: boolean
  ) => void;
}): void => {
  for (const field of [
    "type_parameters",
    "return_type",
    "trait",
    "type",
    "bounds",
  ])
    deps.inspectRustType(
      deps.node.childForFieldName(field),
      deps.ctxName,
      false
    );
  for (const child of rustChildren(deps.node))
    if (child.type === "where_clause")
      deps.inspectRustType(child, deps.ctxName, false);
};

export const emitRustConstKind = (deps: {
  readonly node: RustNode;
  readonly kind: BindingKind | undefined;
  readonly ctxName: string | undefined;
  readonly emit: (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void;
}): void => {
  if (deps.kind === "magic")
    deps.emit(
      deps.node,
      "aliased-magic-constant",
      deps.ctxName,
      `Aliased magic constant ${clipExpr(deps.node.text)} used as a const generic argument`
    );
  else if (deps.kind === "shadowed-config")
    deps.emit(
      deps.node,
      "untrusted-config-source",
      deps.ctxName,
      `Locally shadowed config/state binding ${clipExpr(deps.node.text)} used as a const generic argument`
    );
};

export const emitRustIdentBinding = (deps: {
  readonly node: RustNode;
  readonly name: string;
  readonly ctxName: string | undefined;
  readonly valueOf: (name: string) => Binding | undefined;
  readonly emit: (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void;
}): boolean => {
  const b = deps.valueOf(deps.name)?.kind;
  if (b === "shadowed-config") {
    deps.emit(
      deps.node,
      "untrusted-config-source",
      deps.ctxName ?? deps.name,
      `Locally shadowed config/state binding ${deps.name} initialized from hardcoded constant`
    );
    return true;
  }
  if (b === "magic") {
    deps.emit(
      deps.node,
      "aliased-magic-constant",
      deps.ctxName ?? deps.name,
      `Aliased magic constant identifier ${deps.name} used in declared money/risk math path`
    );
    return true;
  }
  return false;
};

export const rustAuditHandlers = (
  emit: (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void
) => ({
  unhandled: (node: RustNode): void => {
    emit(
      node,
      "unparseable-source",
      undefined,
      `Unhandled Rust syntax ${node.type} in declared money/risk math path`
    );
  },
  unreached: (node: RustNode): void => {
    emit(
      node,
      "unparseable-source",
      undefined,
      `Numeric constant ${clipExpr(node.text)} sits in syntax the analyzer does not inspect`
    );
  },
});

export const bindRustLetValue = (deps: {
  readonly pattern: RustNode | null;
  readonly val: RustNode;
  readonly type: RustNode | null;
  readonly provenanceOf: (node: RustNode | null) => Provenance;
  readonly isTrustedRustType: (node: RustNode | null) => boolean;
  readonly bindRustPattern: (
    pattern: RustNode | null,
    prov: Provenance,
    init?: RustNode | null
  ) => void;
  readonly rustPlaceRoot: (node: RustNode | null) => string | undefined;
}): void => {
  const prov = deps.provenanceOf(deps.val);
  const place = deps.rustPlaceRoot(deps.val) !== undefined;
  deps.bindRustPattern(
    deps.pattern,
    place && prov !== "unverified" && deps.isTrustedRustType(deps.type)
      ? "verified"
      : prov,
    deps.val
  );
};

export const inspectRustMatchArm = (deps: {
  readonly arm: RustNode;
  readonly prov: Provenance;
  readonly ctxName: string | undefined;
  readonly scopes: ScopeStack;
  readonly bindRustPattern: (
    pattern: RustNode | null,
    prov: Provenance,
    init?: RustNode | null
  ) => void;
  readonly inspectRustPattern: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
}): void => {
  const pattern = deps.arm.childForFieldName("pattern");
  deps.scopes.push();
  deps.bindRustPattern(pattern, deps.prov);
  deps.inspectRustPattern(pattern, deps.ctxName);
  deps.inspectRustNode(deps.arm.childForFieldName("value"), deps.ctxName);
  deps.scopes.pop();
};

const inspectRustEnumVariant = (
  variant: RustNode,
  enumName: string | undefined,
  inspectRustNode: (node: RustNode | null, ctxName: string | undefined) => void
): void => {
  if (variant.type !== "enum_variant") return;
  inspectRustNode(variant.childForFieldName("body"), enumName);
  const vName = variant.childForFieldName("name");
  const val = variant.childForFieldName("value");
  if (val !== null)
    inspectRustNode(val, vName !== null ? unrawRust(vName.text) : enumName);
};

export const inspectRustTypePrefix = (deps: {
  readonly node: RustNode;
  readonly ctxName: string | undefined;
  readonly inExpression: boolean;
  readonly inspectRustAttribute: (
    item: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustConstName: (
    node: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustType: (
    node: RustNode | null,
    ctxName: string | undefined,
    inExpression: boolean
  ) => void;
  readonly rustGenericRole: (type: string) => string;
}): boolean => {
  const { ctxName, inExpression, node } = deps;
  if (isRustAttribute(node)) {
    deps.inspectRustAttribute(node, ctxName);
    return true;
  }
  const role = deps.rustGenericRole(node.type);
  if (role === "inert") return true;
  if (role === "constant") {
    deps.inspectRustNode(node, ctxName);
    return true;
  }
  if (node.type === "type_identifier") {
    deps.inspectRustConstName(node, ctxName);
    return true;
  }
  if (node.type === "scoped_identifier") {
    deps.inspectRustType(node.childForFieldName("path"), ctxName, inExpression);
    return true;
  }
  if (node.type === "const_parameter") {
    const name = node.childForFieldName("name");
    deps.inspectRustNode(
      node.childForFieldName("value"),
      name === null ? ctxName : unrawRust(name.text)
    );
    return true;
  }
  return false;
};

const isRustTokenIdentUnverified = (
  node: RustNode,
  name: string,
  valueOf: (n: string) => Binding | undefined,
  names: RustNames
): boolean =>
  node.parent?.type !== "token_tree" ||
  ((valueOf(name) !== undefined || names.isImported(name)) &&
    node.previousSibling?.text !== "." &&
    node.previousSibling?.text !== "::");

export interface RustDriverCtx {
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly scopes: ScopeStack;
  readonly settled: Set<unknown>;
  readonly names: RustNames;
  readonly bindRustPattern: (
    pattern: RustNode | null,
    prov: Provenance,
    init?: RustNode | null
  ) => void;
  readonly valueOf: (name: string) => Binding | undefined;
  readonly nameProvenance: (name: string) => Provenance;
  readonly isTrustedRustType: (node: RustNode | null) => boolean;
  readonly isUnverifiedRoot: (name: string) => boolean;
  readonly isUnboundRustItem: (name: string) => boolean;
  readonly isExternalRustPath: (node: RustNode) => boolean;
  readonly classifyRustExpr: (node: RustNode | null) => ExprClass;
  readonly emit: (
    node: RustNode,
    code: C.ZeroMagicConstantViolationCode,
    ctxName: string | undefined,
    message: string
  ) => void;
  readonly emitExternalRust: (
    node: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustAttribute: (
    item: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustAttributes: (
    owner: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustConstName: (
    node: RustNode,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustType: (
    node: RustNode | null,
    ctxName: string | undefined,
    inExpression: boolean
  ) => void;
  readonly inspectRustNode: (
    node: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly inspectRustCallee: (
    fn: RustNode | null,
    ctxName: string | undefined
  ) => void;
  readonly isAllowedRustBase10Pow: (
    baseNode: RustNode | null,
    expNode: RustNode | null
  ) => boolean;
}

export interface RustDriverHooks {
  readonly ce: (root: RustNode) => boolean;
  readonly vo: (name: string) => Binding | undefined;
  readonly bk: (name: string, init: RustNode | null) => BindingKind;
  readonly rs: (resolved: ReadonlyArray<string>) => Provenance;
  readonly pp: (type: RustNode | null) => Provenance;
  readonly ub: (name: string) => boolean;
  readonly qp: (
    part: ReadonlyArray<string> | undefined,
    name: string
  ) => boolean;
  readonly ec: (segments: ReadonlyArray<string>) => boolean;
  readonly pw: (rootName: string) => boolean;
  readonly gc: (fn: RustNode, ctxName: string | undefined) => void;
  readonly ty: (
    node: RustNode,
    ctxName: string | undefined,
    inExpression: boolean
  ) => boolean;
  readonly la: (
    node: RustNode,
    val: RustNode | null,
    pattern: RustNode | null,
    ctxName: string | undefined,
    onNonNull: () => void
  ) => void;
  readonly aa: (arm: RustNode, ctxName: string | undefined) => void;
  readonly va: (
    body: RustNode,
    enumName: string | undefined,
    onVariant: (variant: RustNode) => void
  ) => void;
  readonly of: (child: RustNode) => boolean;
  readonly nl: (op: string, arg: RustNode) => void;
  readonly bf: (
    node: RustNode,
    op: string,
    left: RustNode | null,
    right: RustNode | null,
    ctxName: string | undefined
  ) => boolean;
  readonly mc: (
    node: RustNode,
    recv: RustNode | null | undefined,
    method: string,
    args: ReadonlyArray<RustNode>,
    ctxName: string | undefined,
    isPow: boolean
  ) => boolean;
  readonly sp: (
    fn: RustNode | null,
    args: ReadonlyArray<RustNode>,
    ctxName: string | undefined
  ) => void;
  readonly fm: (
    fieldNode: RustNode | null | undefined,
    ctxName: string | undefined
  ) => void;
  readonly sc: (
    node: RustNode,
    pathNode: RustNode | null,
    canExt: boolean,
    ctxName: string | undefined
  ) => boolean;
  readonly id: (
    node: RustNode,
    name: string,
    ctxName: string | undefined,
    unvOk: boolean,
    canExternal: boolean,
    token: boolean,
    path: ReadonlyArray<string>
  ) => void;
  readonly fi: (node: RustNode, ctxName: string | undefined) => void;
}

export const rustEngineOps = {
  inspectRustEnumVariant,
  isRustTokenIdentUnverified,
  rustUnavailableFinding,
};
