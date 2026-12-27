import * as A from "effect/Array";

import * as X from "./obligation-syntax.ts";
import type {
  AstNode,
  Effects,
  FnVal,
  State,
  Val,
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
  X.hasObligationTrigger(program) &&
  (X.mentions({ program, names: X.TRIGGERS }) || X.statesTape(program));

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

export const hasCoercionHook = (input: {
  readonly st: State;
  readonly val: Val;
  readonly shaped: ReadonlySet<Val>;
  readonly sourcesOf: (v: Val) => ReadonlyArray<Val>;
  readonly charge: (work: number) => void;
}): boolean => {
  const seen = new Set<Val>();
  const visit = (v: Val, depth: number): boolean => {
    if (depth > 8 || seen.has(v)) return false;
    seen.add(v);
    input.charge(1);
    if (v.tag === "obj") {
      const cell = input.st.heap.get(v);
      if (
        cell === undefined ||
        !cell.complete ||
        input.shaped.has(v) ||
        cell.fields.has("toString") ||
        cell.fields.has("valueOf")
      )
        return true;
      if (!v.isArray) return false;
      for (const item of cell.fields.values()) {
        if (visit(item, depth + 1)) return true;
      }
      return false;
    }
    for (const part of input.sourcesOf(v)) {
      if (visit(part, depth + 1)) return true;
    }
    return false;
  };
  return visit(input.val, 0);
};
