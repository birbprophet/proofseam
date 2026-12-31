import * as A from "effect/Array";

import {
  type AstWalkControl,
  classifyWithPreset,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "./ast-walker.ts";
import * as X from "./obligation-syntax.ts";
import {
  type AstNode,
  type Effects,
  type FnVal,
  Marks,
  type State,
  type Val,
} from "./obligation-values.ts";

export interface EffectApiContext {
  readonly active: () => number;
  readonly quiet: () => number;
  readonly live: () => number;
  readonly setLive: (next: number) => void;
  readonly inlined: () => number;
  readonly setInlined: (next: number) => void;
  readonly maxInline: number;
  readonly stack: ReadonlyArray<AstNode>;
  readonly undef: Val;
  readonly effRan: Map<string, readonly [Val, Effects]>;
  readonly eff: (v: Val) => Val;
  readonly unknownCall: (st: State, parts: ReadonlyArray<Val>) => Val;
  readonly applyEffects: (st: State, effects: Effects) => void;
  readonly deferredState: (st: State, fnNode: AstNode) => State;
  readonly runFunction: (
    st: State,
    fn: FnVal,
    args: null | ReadonlyArray<Val>,
    predicate: boolean,
    self?: Val
  ) => ReadonlyArray<{ readonly value: Val; readonly state: State }>;
  readonly scoped: <T>(run: () => T) => readonly [T, Effects];
  readonly merged: (
    exits: ReadonlyArray<{ readonly value: Val; readonly state: State }>,
    deep: boolean
  ) => { readonly value: Val; readonly state: State } | undefined;
}

const runEffect = (
  ctx: EffectApiContext,
  st: State,
  fn: FnVal,
  self?: Val
): Val => {
  if (ctx.stack.includes(fn.node) || ctx.inlined() >= ctx.maxInline)
    return ctx.unknownCall(st, self === undefined ? [fn] : [self, fn]);
  const key = `${String(fn.id)}:${String(ctx.active() > 0)}:${String(ctx.quiet() > 0)}:${String(self?.id ?? 0)}`;
  const hit = ctx.effRan.get(key);
  if (hit !== undefined) {
    ctx.applyEffects(st, hit[1]);
    return ctx.eff(hit[0]);
  }
  const savedLive = ctx.live();
  const outerInlined = ctx.inlined();
  ctx.setInlined(0);
  const [exits, mine] = ctx.scoped(() =>
    ctx.runFunction(ctx.deferredState(st, fn.node), fn, [], false, self)
  );
  ctx.setInlined(outerInlined);
  ctx.setLive(savedLive);
  ctx.applyEffects(st, mine);
  const out = ctx.merged(exits, false);
  const value = out === undefined ? ctx.undef : out.value;
  ctx.effRan.set(key, [value, mine]);
  return ctx.eff(value);
};

export const applyEffectApi = (input: {
  readonly ctx: EffectApiContext;
  readonly st: State;
  readonly path: string;
  readonly vals: ReadonlyArray<Val>;
  readonly first: Val;
}): Val | undefined => {
  const { ctx, first, path, st, vals } = input;
  if (path === "Effect.succeed" && vals.length >= 1) return ctx.eff(first);
  if (path === "Effect.sync" && first.tag === "fn")
    return runEffect(ctx, st, first);
  if (path === "Effect.gen") {
    const hasSelf = vals.length >= 2 && vals[1]?.tag === "fn";
    const genFn = hasSelf ? vals[1] : first;
    const self = hasSelf ? first : undefined;
    if (genFn !== undefined && genFn.tag === "fn")
      return runEffect(ctx, st, genFn, self);
    return ctx.unknownCall(st, vals);
  }
  return undefined;
};

export const evalYieldValue = (input: {
  readonly delegate: boolean;
  readonly arg: Val;
  readonly st: State;
  readonly optionsOf: (v: Val) => ReadonlyArray<Val>;
  readonly either: (vals: ReadonlyArray<Val>) => Val;
  readonly fresh: () => Val;
  readonly unknownCall: (st: State, parts: ReadonlyArray<Val>) => Val;
  readonly invalidate: (st: State, lost: boolean) => void;
}): Val => {
  const {
    arg,
    delegate,
    either,
    fresh,
    invalidate,
    optionsOf,
    st,
    unknownCall,
  } = input;
  if (!delegate) return unknownCall(st, [arg]);
  const opts = optionsOf(arg);
  if (!A.some(opts, (o) => o.tag === "eff")) return unknownCall(st, [arg]);
  const unwrapped = A.map(opts, (o) => (o.tag === "eff" ? o.value : fresh()));
  if (A.some(opts, (o) => o.tag !== "eff")) unknownCall(st, [arg]);
  else invalidate(st, false);
  return either(unwrapped);
};

export const spreadChoiceObject = (input: {
  readonly st: State;
  readonly from: Val;
  readonly out: Val;
  readonly maxVariants: number;
  readonly baseFields: ReadonlyArray<readonly [string, Val]>;
  readonly baseComplete: boolean;
  readonly baseClean: boolean;
  readonly cloneState: (st: State) => State;
  readonly newObject: (
    st: State,
    fields: ReadonlyArray<readonly [string, Val]>,
    complete: boolean
  ) => Val;
  readonly copyFields: (st: State, into: Val, from: Val) => void;
  readonly evalRest: (st: State, copy: Val) => Val;
  readonly joinStates: (a: State, b: State) => readonly [State, Val];
  readonly adopt: (st: State, from: State) => void;
  readonly either: (vals: ReadonlyArray<Val>) => Val;
}): Val | undefined => {
  const { from, st } = input;
  if (
    !input.baseClean ||
    from.tag !== "choice" ||
    from.options.length > input.maxVariants ||
    !A.every(
      from.options,
      (o) => o.tag === "obj" && st.heap.get(o) !== undefined
    )
  )
    return undefined;
  const variants: Array<Val> = [];
  const states: Array<State> = [];
  for (const option of from.options) {
    const s = input.cloneState(st);
    const copy = input.newObject(s, input.baseFields, input.baseComplete);
    input.copyFields(s, copy, option);
    variants.push(input.evalRest(s, copy));
    states.push(s);
  }
  const [firstState, ...restStates] = states;
  if (firstState !== undefined) {
    let acc = firstState;
    for (const next of restStates) [acc] = input.joinStates(acc, next);
    input.adopt(st, acc);
  }
  return input.either(variants);
};

export const hasTapeArgIn = (input: {
  readonly active: number;
  readonly args: ReadonlyArray<Val> | null;
  readonly isTapeSpec: (v: Val) => boolean;
}): boolean =>
  input.active === 0 &&
  input.args !== null &&
  A.some(input.args, input.isTapeSpec);

export const canTriggerObligation = (program: AstNode): boolean =>
  X.findUnhandledObligationNodes(program).length > 0 ||
  (X.hasObligationTrigger(program) &&
    (X.mentions({ program, names: X.TRIGGERS }) || X.statesTape(program)));

const CONSOLE_LOG_METHODS = new Set([
  "log",
  "warn",
  "info",
  "debug",
  "error",
  "trace",
  "dir",
  "table",
  "group",
  "groupCollapsed",
  "groupEnd",
  "time",
  "timeLog",
  "timeEnd",
  "count",
  "countReset",
  "clear",
]);

const GLOBAL_ROOTS = new Set(["globalThis", "window", "self"]);

export const consoleLogRoot = (input: {
  readonly call: AstNode;
  readonly key: string;
}): string | null => {
  if (!CONSOLE_LOG_METHODS.has(input.key)) return null;
  const callee = X.unwrap(input.call["callee"]);
  if (!X.isNode(callee) || X.typeOf(callee) !== "MemberExpression") return null;
  const obj = X.unwrap(callee["object"]);
  if (!X.isNode(obj)) return null;
  if (X.typeOf(obj) === "Identifier" && X.textOf(obj, "name") === "console")
    return "console";
  if (X.typeOf(obj) === "MemberExpression" && X.staticKey(obj) === "console") {
    const root = X.unwrap(obj["object"]);
    if (X.isNode(root) && X.typeOf(root) === "Identifier") {
      const name = X.textOf(root, "name");
      if (GLOBAL_ROOTS.has(name)) return name;
    }
  }
  return null;
};

export type ConvertAction = "skip" | "keep-live" | "coerce-state" | "hook";

export const convertAction = (input: {
  readonly st: State;
  readonly vals: ReadonlyArray<Val>;
  readonly shaped: ReadonlySet<Val>;
  readonly mayCoerce: boolean;
  readonly mayHook?: boolean | undefined;
  readonly sourcesOf: (v: Val) => ReadonlyArray<Val>;
  readonly isRoaming: (v: Val) => boolean;
  readonly charge: (work: number) => void;
}): ConvertAction => {
  let coerceState = false;
  for (const val of input.vals) {
    const kind = coercionKind({
      st: input.st,
      val,
      shaped: input.shaped,
      sourcesOf: input.sourcesOf,
      charge: input.charge,
      isRoaming: input.isRoaming,
      mayCoerce: input.mayCoerce,
      mayHook: input.mayHook,
    });
    if (kind === "hook") return "hook";
    if (kind === "coerce-state") coerceState = true;
  }
  if (coerceState) return "coerce-state";
  if (!input.mayCoerce && A.every(input.vals, input.isRoaming)) return "skip";
  return "keep-live";
};

const coercionKind = (input: {
  readonly st: State;
  readonly val: Val;
  readonly shaped: ReadonlySet<Val>;
  readonly sourcesOf: (v: Val) => ReadonlyArray<Val>;
  readonly charge: (work: number) => void;
  readonly isRoaming?: ((v: Val) => boolean) | undefined;
  readonly mayCoerce?: boolean | undefined;
  readonly mayHook?: boolean | undefined;
}): "none" | "coerce-state" | "hook" => {
  const seen = new Set<Val>();
  const visit = (v: Val, depth: number): "none" | "coerce-state" | "hook" => {
    if (depth > 8 || seen.has(v)) return "none";
    seen.add(v);
    input.charge(1);
    if (v.tag === "obj") {
      const cell = input.st.heap.get(v);
      if (
        cell === undefined ||
        !cell.complete ||
        input.shaped.has(v) ||
        cell.fields.has("toString") ||
        cell.fields.has("valueOf") ||
        (v.isArray && cell.fields.has("join"))
      )
        return "hook";
      if (!v.isArray) return "none";
      let out: "none" | "coerce-state" = "none";
      for (const item of cell.fields.values()) {
        const res = visit(item, depth + 1);
        if (res === "hook") return "hook";
        if (res === "coerce-state") out = "coerce-state";
      }
      return out;
    }
    if (v.tag === "fn") {
      const cell = input.st.heap.get(v);
      if (cell === undefined)
        return input.mayCoerce === true ? "coerce-state" : "none";
      return !cell.complete ||
        input.shaped.has(v) ||
        cell.fields.has("toString") ||
        cell.fields.has("valueOf")
        ? "hook"
        : "none";
    }
    let out: "none" | "coerce-state" =
      input.mayCoerce === true &&
      (v.tag === "opaque" || input.isRoaming?.(v) === true)
        ? "coerce-state"
        : "none";
    if (v.tag === "opaque" && input.mayHook === true) return "hook";
    for (const part of input.sourcesOf(v)) {
      const res = visit(part, depth + 1);
      if (res === "hook") return "hook";
      if (res === "coerce-state") out = "coerce-state";
    }
    return out;
  };
  return visit(input.val, 0);
};

const FORBIDDEN_FORWARDED_KEYS = new Set(["gen", "prop", "__proto__"]);
const COERCION_KEYS = [
  "valueOf",
  "toString",
  "toPrimitive",
  "join",
  "__proto__",
  "__defineGetter__",
  "__defineSetter__",
] as const;

export const hasAnyCoercionKey = (index: {
  readonly mayHold: (key: string) => boolean;
  readonly hasAccessor: (key: string | null) => boolean;
}): boolean =>
  index.hasAccessor(null) || A.some(COERCION_KEYS, (k) => index.mayHold(k));

export const hasCallableCoercionHook = (index: {
  readonly mayHookKey: (key: string) => boolean;
  readonly hasAccessor: (key: string | null) => boolean;
}): boolean =>
  index.hasAccessor(null) || A.some(COERCION_KEYS, (k) => index.mayHookKey(k));

const isOwnArgumentsScope = (type: string): boolean =>
  type === "FunctionDeclaration" ||
  type === "FunctionExpression" ||
  type === "ObjectMethod" ||
  type === "ClassMethod";

const ARGUMENTS_WALKER_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    "BreakStatement",
    "ClassMethod",
    "ContinueStatement",
    "ExportSpecifier",
    "FunctionDeclaration",
    "FunctionExpression",
    "Identifier",
    "ImportDefaultSpecifier",
    "ImportNamespaceSpecifier",
    "ImportSpecifier",
    "LabeledStatement",
    "MemberExpression",
    "MethodDefinition",
    "ObjectMethod",
    "Property",
    "PropertyDefinition",
  ],
  preset: TS_JS_WALKER_PRESET,
});

const usesArguments = (root: AstNode): boolean => {
  let found = false;
  const scan = (node: unknown): boolean => {
    if (found || !X.isNode(node)) return found;
    const result = walkAst({
      adapter: X.OBLIGATION_RUNTIME_ADAPTER,
      classification: ARGUMENTS_WALKER_CLASSIFICATION,
      onHandled: (cur): AstWalkControl => {
        if (found) return "stop";
        const type = X.typeOf(cur);
        if (cur !== root && isOwnArgumentsScope(type)) {
          if (cur["computed"] === true && scan(cur["key"])) found = true;
          return "stop";
        }
        if (type === "Identifier") {
          if (X.textOf(cur, "name") === "arguments") found = true;
          return "stop";
        }
        if (type === "MemberExpression" && cur["computed"] !== true) {
          if (scan(cur["object"])) found = true;
          return "stop";
        }
        if (
          (type === "Property" ||
            type === "PropertyDefinition" ||
            type === "MethodDefinition") &&
          cur["computed"] !== true &&
          cur["shorthand"] !== true
        ) {
          if (scan(cur["value"])) found = true;
          return "stop";
        }
        if (type === "LabeledStatement") {
          if (scan(cur["body"])) found = true;
          return "stop";
        }
        if (
          type === "BreakStatement" ||
          type === "ContinueStatement" ||
          type === "ImportSpecifier" ||
          type === "ImportDefaultSpecifier" ||
          type === "ImportNamespaceSpecifier" ||
          type === "ExportSpecifier"
        )
          return "stop";
        return "continue";
      },
      root: node,
    });
    if (!result.ok) found = true;
    return found;
  };
  return scan(root);
};

const blockLexicalNames = (
  statements: ReadonlyArray<unknown>
): ReadonlyArray<string> => {
  const names: Array<string> = [];
  for (const raw of statements) {
    if (!X.isNode(raw)) continue;
    const type = X.typeOf(raw);
    if (type === "VariableDeclaration" && raw["kind"] !== "var") {
      for (const d of X.nodesOf(raw, "declarations"))
        if (X.isNode(d)) names.push(...X.patternNames(d["id"]));
    } else if (type === "ClassDeclaration" || type === "FunctionDeclaration") {
      names.push(...X.patternNames(raw["id"]));
    }
  }
  return names;
};

const collectReferencedNames = (
  program: AstNode
): { readonly refs: ReadonlySet<string>; readonly hasUnhandled: boolean } => {
  const refs = new Set<string>();
  let hasUnhandled = false;
  const extend = (
    shadowed: ReadonlySet<string>,
    names: ReadonlyArray<string>
  ): ReadonlySet<string> => {
    if (names.length === 0) return shadowed;
    const next = new Set(shadowed);
    for (const name of names) if (name !== "") next.add(name);
    return next;
  };
  const visitPattern = (raw: unknown, shadowed: ReadonlySet<string>): void => {
    if (!X.isNode(raw)) return;
    const node = X.unwrap(raw);
    if (!X.isNode(node)) return;
    if (!X.isClassifiedObligationNode(node)) {
      hasUnhandled = true;
      return;
    }
    const type = X.typeOf(node);
    if (type === "Identifier") return;
    if (type === "AssignmentPattern") {
      visitPattern(node["left"], shadowed);
      visit(node["right"], shadowed);
      return;
    }
    if (type === "RestElement") {
      visitPattern(node["argument"], shadowed);
      return;
    }
    if (type === "TSParameterProperty") {
      visitPattern(node["parameter"], shadowed);
      return;
    }
    if (type === "ArrayPattern") {
      for (const el of X.nodesOf(node, "elements")) visitPattern(el, shadowed);
      return;
    }
    if (type === "ObjectPattern") {
      for (const prop of X.nodesOf(node, "properties")) {
        if (!X.isNode(prop)) continue;
        if (!X.isClassifiedObligationNode(prop)) {
          hasUnhandled = true;
          continue;
        }
        if (prop["computed"] === true) visit(prop["key"], shadowed);
        visitPattern(prop["value"] ?? prop["argument"], shadowed);
      }
      return;
    }
    visit(node, shadowed);
  };
  const visit = (
    raw: unknown,
    shadowed: ReadonlySet<string>,
    shadowSelfId = true
  ): void => {
    if (A.isArray(raw)) {
      for (const item of raw) visit(item, shadowed);
      return;
    }
    if (!X.isNode(raw)) return;
    const node = raw;
    if (!X.isClassifiedObligationNode(node)) {
      hasUnhandled = true;
      return;
    }
    const type = X.typeOf(node);
    if (type === "Identifier") {
      const name = X.textOf(node, "name");
      if (!shadowed.has(name)) refs.add(name);
      return;
    }
    if (type === "MemberExpression" && node["computed"] !== true) {
      visit(node["object"], shadowed);
      return;
    }
    if (
      (type === "Property" ||
        type === "PropertyDefinition" ||
        type === "MethodDefinition") &&
      node["computed"] !== true &&
      node["shorthand"] !== true
    ) {
      visit(node["value"], shadowed);
      return;
    }
    if (
      type === "ImportSpecifier" ||
      type === "ImportDefaultSpecifier" ||
      type === "ImportNamespaceSpecifier"
    )
      return;
    if (type === "ExportSpecifier") {
      visit(node["local"], shadowed);
      return;
    }
    if (type === "ExportNamedDeclaration") {
      const decl = X.unwrap(node["declaration"]);
      if (X.isNode(decl) && X.typeOf(decl) === "FunctionDeclaration") {
        visit(decl, shadowed, false);
      } else if (X.isNode(decl) && X.typeOf(decl) === "VariableDeclaration") {
        for (const d of X.nodesOf(decl, "declarations")) {
          if (!X.isNode(d)) continue;
          visitPattern(d["id"], shadowed);
          const init = X.unwrap(d["init"]);
          visit(init, shadowed, !(X.isNode(init) && X.isFunction(init)));
        }
      } else {
        visit(decl, shadowed);
      }
      for (const spec of X.nodesOf(node, "specifiers")) visit(spec, shadowed);
      return;
    }
    if (type === "ExportDefaultDeclaration") {
      const decl = X.unwrap(node["declaration"]);
      visit(decl, shadowed, !(X.isNode(decl) && X.isFunction(decl)));
      return;
    }
    if (type === "VariableDeclarator") {
      visitPattern(node["id"], shadowed);
      visit(node["init"], shadowed);
      return;
    }
    if (X.isFunction(node)) {
      const selfNames =
        shadowSelfId && type === "FunctionExpression"
          ? X.patternNames(node["id"])
          : [];
      const inner = extend(shadowed, [
        ...selfNames,
        ...A.flatMap(X.nodesOf(node, "params"), X.patternNames),
        ...(X.isNode(node["body"]) ? X.hoistedVars(node["body"]) : []),
      ]);
      for (const p of X.nodesOf(node, "params")) visitPattern(p, inner);
      visit(node["body"], inner);
      return;
    }
    if (type === "ClassDeclaration" || type === "ClassExpression") {
      const inner =
        type === "ClassExpression"
          ? extend(shadowed, X.patternNames(node["id"]))
          : shadowed;
      visit(node["superClass"], inner);
      visit(node["body"], inner);
      return;
    }
    if (type === "BlockStatement") {
      const inner = extend(
        shadowed,
        blockLexicalNames(X.nodesOf(node, "body"))
      );
      for (const stmt of X.nodesOf(node, "body")) visit(stmt, inner);
      return;
    }
    if (type === "CatchClause") {
      const inner = extend(shadowed, X.patternNames(node["param"]));
      visitPattern(node["param"], inner);
      visit(node["body"], inner);
      return;
    }
    if (
      type === "ForStatement" ||
      type === "ForInStatement" ||
      type === "ForOfStatement"
    ) {
      const init = type === "ForStatement" ? node["init"] : node["left"];
      const names: Array<string> = [];
      if (
        X.isNode(init) &&
        X.typeOf(init) === "VariableDeclaration" &&
        init["kind"] !== "var"
      ) {
        for (const d of X.nodesOf(init, "declarations"))
          if (X.isNode(d)) names.push(...X.patternNames(d["id"]));
      }
      const inner = extend(shadowed, names);
      for (const child of X.childrenOf(node)) visit(child, inner);
      return;
    }
    if (type === "LabeledStatement") {
      visit(node["body"], shadowed);
      return;
    }
    if (type === "BreakStatement" || type === "ContinueStatement") return;
    for (const child of X.childrenOf(node)) visit(child, shadowed);
  };
  visit(program, new Set());
  return { refs, hasUnhandled };
};

export const collectExportedFunctions = (
  program: AstNode
): ReadonlySet<AstNode> => {
  const { refs, hasUnhandled } = collectReferencedNames(program);
  if (hasUnhandled) return new Set();
  const out = new Set<AstNode>();
  const addIfUnreferenced = (
    fn: AstNode,
    names: ReadonlyArray<string>
  ): void => {
    if (usesArguments(fn)) return;
    if (A.some(names, (n) => n !== "" && refs.has(n))) return;
    out.add(fn);
  };
  const recordDecl = (decl: unknown): void => {
    if (!X.isNode(decl)) return;
    const type = X.typeOf(decl);
    if (type === "FunctionDeclaration") {
      addIfUnreferenced(decl, X.patternNames(decl["id"]));
      return;
    }
    if (type !== "VariableDeclaration") return;
    for (const d of X.nodesOf(decl, "declarations")) {
      if (!X.isNode(d)) continue;
      const init = X.unwrap(d["init"]);
      if (!X.isFunction(init)) continue;
      addIfUnreferenced(init, [
        ...X.patternNames(d["id"]),
        ...X.patternNames(init["id"]),
      ]);
    }
  };
  for (const raw of X.nodesOf(program, "body")) {
    if (!X.isNode(raw)) continue;
    const type = X.typeOf(raw);
    if (type === "ExportNamedDeclaration") recordDecl(raw["declaration"]);
    else if (type === "ExportDefaultDeclaration") {
      const decl = X.unwrap(raw["declaration"]);
      if (X.isFunction(decl))
        addIfUnreferenced(decl, X.patternNames(decl["id"]));
    }
  }
  return out;
};

const isForwardedTapeSpec = (input: {
  readonly arg: unknown;
  readonly fnNode: AstNode;
  readonly forwardedParams: ReadonlyMap<Val, AstNode>;
  readonly outcomes: ReadonlyMap<AstNode, Val>;
}): boolean => {
  if (input.forwardedParams.size === 0) return false;
  const spec = X.unwrap(input.arg);
  if (!X.isNode(spec) || X.typeOf(spec) !== "ObjectExpression") return false;
  let spreadCount = 0;
  for (const p of X.nodesOf(spec, "properties")) {
    if (!X.isNode(p)) return false;
    const type = X.typeOf(p);
    if (type === "SpreadElement") {
      const inner = X.unwrap(p["argument"]);
      const val = X.isNode(inner) ? input.outcomes.get(inner) : undefined;
      if (val === undefined || input.forwardedParams.get(val) !== input.fnNode)
        return false;
      spreadCount += 1;
      continue;
    }
    if (type !== "Property" || p["computed"] === true) return false;
    const key = X.staticKey(p);
    if (key === null || FORBIDDEN_FORWARDED_KEYS.has(key)) return false;
  }
  return spreadCount > 0;
};

export const applyImport = (input: {
  readonly st: State;
  readonly node: AstNode;
  readonly resolveApi: (source: string, name: string) => string | null;
  readonly bindApi: (local: string, path: string | null) => void;
}): void => {
  const from = X.textOf(input.node["source"], "value");
  for (const s of X.nodesOf(input.node, "specifiers")) {
    if (!X.isNode(s)) continue;
    const type = X.typeOf(s);
    let name = X.textOf(s["imported"], "name");
    if (type === "ImportNamespaceSpecifier") name = "*";
    else if (type === "ImportDefaultSpecifier") name = "default";
    else if (name === "") name = X.textOf(s["imported"], "value");
    const path = input.resolveApi(from, name);
    for (const local of X.patternNames(s["local"])) input.bindApi(local, path);
  }
};

export const runHoist = (input: {
  readonly st: State;
  readonly statements: ReadonlyArray<unknown>;
  readonly declareName: (name: string) => void;
  readonly declareFn: (name: string, node: AstNode) => void;
}): void => {
  for (const name of X.declaredNames(input.statements)) input.declareName(name);
  for (const raw of input.statements) {
    const s =
      X.isNode(raw) && X.isNode(raw["declaration"]) ? raw["declaration"] : raw;
    if (!X.isNode(s) || X.typeOf(s) !== "FunctionDeclaration") continue;
    for (const name of X.patternNames(s["id"])) input.declareFn(name, s);
  }
};

export const runBlock = (input: {
  readonly st: State;
  readonly statements: ReadonlyArray<unknown>;
  readonly hoist: () => void;
  readonly deadBranch: (node: unknown) => void;
  readonly exec: (node: unknown) => void;
}): void => {
  input.hoist();
  for (const s of input.statements) {
    if (input.st.dead) {
      if (X.typeOf(s) !== "FunctionDeclaration") input.deadBranch(s);
      continue;
    }
    input.exec(s);
  }
};

export const runSwitch = (input: {
  readonly st: State;
  readonly node: AstNode;
  readonly evaluate: (s: State, expr: unknown) => void;
  readonly hoist: (statements: ReadonlyArray<unknown>) => void;
  readonly cloneState: (s: State) => State;
  readonly scoped: <T>(run: () => T) => readonly [T, Effects];
  readonly joinStates: (a: State, b: State) => readonly [State, Val];
  readonly exec: (s: State, stmt: unknown) => void;
  readonly havoc: (s: State, node: AstNode, mine: Effects) => void;
}): void => {
  const {
    cloneState,
    evaluate,
    exec,
    havoc,
    hoist,
    joinStates,
    node,
    scoped,
    st,
  } = input;
  const cases = A.filter(X.nodesOf(node, "cases"), X.isNode);
  hoist(A.flatMap(cases, (c) => X.nodesOf(c, "consequent")));
  const entry = cloneState(st);
  let through: State = { ...cloneState(st), dead: true };
  let open = !A.some(cases, (c) => !X.isNode(c["test"]));
  const [, mine] = scoped(() => {
    for (const c of cases) {
      const from = cloneState(entry);
      if (X.isNode(c["test"])) evaluate(from, c["test"]);
      const [start] = joinStates(from, through);
      through = cloneState(start);
      for (const s of X.nodesOf(c, "consequent"))
        if (!through.dead) exec(through, s);
      open ||= X.breaksOut(c);
    }
  });
  havoc(st, node, mine);
  st.dead = !open && through.dead;
};

export const joinEffects = (input: {
  readonly a: Effects;
  readonly b: Effects;
}): Effects => {
  const cells = new Marks(input.a.cells);
  cells.addAll(input.b.cells);
  return {
    cells,
    roams: input.a.roams || input.b.roams,
    wandered: input.a.wandered === true || input.b.wandered === true,
  };
};

export const isPlainRoam = (input: {
  readonly effects: Effects;
  readonly st: State;
}): boolean => {
  if (input.effects.wandered === true) input.st.wandered = true;
  return (
    input.effects.roams &&
    input.effects.wandered !== true &&
    input.st.wandered !== true
  );
};

export const isRegexOverridePossible = (input: {
  readonly strange: boolean;
  readonly shapedSize: number;
  readonly mayWriteMember: (key: string) => boolean;
  readonly mayAccessProto: boolean;
  readonly mayHold: (key: string) => boolean;
  readonly hasAccessor: (key: string | null) => boolean;
}): boolean =>
  input.strange ||
  input.shapedSize > 0 ||
  input.hasAccessor("exec") ||
  input.hasAccessor("test") ||
  input.mayWriteMember("exec") ||
  input.mayWriteMember("test") ||
  (input.mayAccessProto && (input.mayHold("exec") || input.mayHold("test")));

export const tryRegexLiteralExec = (input: {
  readonly call: AstNode;
  readonly key: string;
  readonly spread: boolean;
  readonly mayOverride: boolean;
  readonly onCoerce: () => void;
  readonly result: () => Val;
}): Val | undefined => {
  if (input.spread || input.mayOverride) return undefined;
  const callee = X.unwrap(input.call["callee"]);
  if (!X.isNode(callee) || X.typeOf(callee) !== "MemberExpression")
    return undefined;
  const obj = X.unwrap(callee["object"]);
  if (
    !X.isNode(obj) ||
    X.typeOf(obj) !== "Literal" ||
    obj["regex"] === undefined
  )
    return undefined;
  input.onCoerce();
  return input.result();
};

export const isActiveForwardedTape = (input: {
  readonly isTape: boolean;
  readonly itemCount: number;
  readonly arg: unknown;
  readonly activeExportedFn: AstNode | null;
  readonly topFn: AstNode | undefined;
  readonly forwardedParams: ReadonlyMap<Val, AstNode>;
  readonly outcomes: ReadonlyMap<AstNode, Val>;
}): boolean =>
  input.isTape &&
  input.itemCount === 1 &&
  input.activeExportedFn !== null &&
  input.topFn === input.activeExportedFn &&
  isForwardedTapeSpec({
    arg: input.arg,
    fnNode: input.activeExportedFn,
    forwardedParams: input.forwardedParams,
    outcomes: input.outcomes,
  });
