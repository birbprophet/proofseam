import * as A from "effect/Array";

import {
  consoleLogRoot,
  isRegexOverridePossible,
  spreadChoiceObject,
  tryRegexLiteralExec,
} from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import type { AstNode, State, Val } from "../obligation-values.ts";
import {
  type Env,
  type Item,
  type Runtime,
  sharedConst,
  sharedOps,
} from "./shared.ts";

const { ARITY, MATCHERS, MAX_VARIANTS, OBLIGATIONS } = sharedConst;
const { adopt, isComputed, lookup } = sharedOps;

const create = (rt: Runtime) => {
  const {
    applyApi,
    cellOf,
    cloneState,
    fresh,
    index,
    lit,
    record,
    shaped,
    undef,
    values,
    within,
  } = rt;
  const applyNamed: Runtime["applyNamed"] = (...args) => rt.applyNamed(...args);
  const arrayOf: Runtime["arrayOf"] = (...args) => rt.arrayOf(...args);
  const callOpaque: Runtime["callOpaque"] = (...args) => rt.callOpaque(...args);
  const cellFields: Runtime["cellFields"] = (...args) => rt.cellFields(...args);
  const convert: Runtime["convert"] = (...args) => rt.convert(...args);
  const copyFields: Runtime["copyFields"] = (...args) => rt.copyFields(...args);
  const escape: Runtime["escape"] = (...args) => rt.escape(...args);
  const evalItems: Runtime["evalItems"] = (...args) => rt.evalItems(...args);
  const evaluate: Runtime["evaluate"] = (...args) => rt.evaluate(...args);
  const exec: Runtime["exec"] = (...args) => rt.exec(...args);
  const forget: Runtime["forget"] = (...args) => rt.forget(...args);
  const inline: Runtime["inline"] = (...args) => rt.inline(...args);
  const isStated: Runtime["isStated"] = (...args) => rt.isStated(...args);
  const joinStates: Runtime["joinStates"] = (...args) => rt.joinStates(...args);
  const judge: Runtime["judge"] = (...args) => rt.judge(...args);
  const memberKey: Runtime["memberKey"] = (...args) => rt.memberKey(...args);
  const newObject: Runtime["newObject"] = (...args) => rt.newObject(...args);
  const observe: Runtime["observe"] = (...args) => rt.observe(...args);
  const read: Runtime["read"] = (...args) => rt.read(...args);
  const runWrapper: Runtime["runWrapper"] = (...args) => rt.runWrapper(...args);
  const unknownCall: Runtime["unknownCall"] = (...args) =>
    rt.unknownCall(...args);
  const variantsOf: Runtime["variantsOf"] = (...args) => rt.variantsOf(...args);
  const write: Runtime["write"] = (...args) => rt.write(...args);

  const isTapeSpec = (st: State, spec: Val): boolean => {
    if (spec.tag === "choice")
      return A.some(spec.options, (o) => isTapeSpec(st, o));
    if (spec.tag !== "obj") return false;
    const fields = cellFields(st, spec);
    const [gen, run] = [fields.get("gen"), fields.get("prop")];
    return (
      gen !== undefined &&
      run !== undefined &&
      (values.isTracked(gen) || values.isTracked(run)) &&
      run.tag !== "lit" &&
      run.tag !== "obj"
    );
  };
  const mayObligate = (v: Val): boolean =>
    v.tag === "api" && OBLIGATIONS.has(v.path);
  const tentatively = (st: State, n: AstNode, run: () => Val): Val => {
    if (!X.isOptional(n)) return run();
    const skipped = cloneState(st);
    const v = run();
    const [joined, out] = joinStates(st, skipped, v, undef);
    adopt(st, joined);
    return out;
  };
  const evalCallee = (
    st: State,
    env: Env,
    raw: unknown
  ): { readonly base?: Val; readonly key: string; readonly target: Val } => {
    const callee = X.unwrap(raw);
    if (X.isNode(callee) && X.typeOf(callee) === "MemberExpression") {
      const base = evaluate(st, env, callee["object"]);
      const key = memberKey(st, env, callee);
      return { base, key, target: read(st, base, key) };
    }
    const target = evaluate(st, env, callee);
    const named = X.typeOf(callee) === "Identifier";
    return { key: named ? X.textOf(callee, "name") : "", target };
  };
  const isSafeArrayMethod = (st: State, base: Val, key: string): boolean => {
    if (
      base.tag !== "obj" ||
      !base.isArray ||
      shaped.has(base) ||
      rt.strange ||
      index.mayAccessProto ||
      index.hasAccessor(key) ||
      index.hasAccessor("length") ||
      index.mayWriteMember(key) ||
      index.mayHold(key)
    )
      return false;
    const cell = st.heap.get(base);
    const held = cell?.fields.get(key);
    return (
      cell !== undefined &&
      cell.patched !== true &&
      (held === undefined || (held.tag === "opaque" && held.was === undefined))
    );
  };
  const arrayLengthDelta = (
    current: number,
    key: string,
    items: ReadonlyArray<Item>
  ): number => {
    if (key === "push" || key === "unshift") {
      const added = A.filter(items, (item) => !item.open).length;
      return current + added;
    }
    if (key === "pop" || key === "shift") return Math.max(0, current - 1);
    if (key === "splice") {
      const [start, count, ...rest] = items;
      if (start === undefined || start.open) return 0;
      const added =
        count !== undefined && !count.open
          ? A.filter(rest, (item) => !item.open).length
          : 0;
      if (count === undefined || count.open) return 0;
      const raw = count.value;
      if (raw.tag === "lit" && typeof raw.value === "number") {
        if (raw.value === Number.POSITIVE_INFINITY) return added;
        const deleted = Number.isFinite(raw.value)
          ? Math.max(0, Math.trunc(raw.value))
          : 0;
        return Math.max(added, current - deleted + added);
      }
      return added;
    }
    return current;
  };
  const evalTagged = (st: State, env: Env, n: AstNode): Val => {
    const { base, target } = evalCallee(st, env, n["tag"]);
    const parts = X.nodesOf(n["quasi"], "expressions");
    const vals = [fresh(), ...A.map(parts, (e) => evaluate(st, env, e))];
    if (st.dead) return undef;
    if (target.tag === "fn") return inline(st, env, target, vals, n, base);
    return callOpaque(st, target, base, vals);
  };
  const evalCall = (st: State, env: Env, call: AstNode): Val => {
    const { base, key, target } = evalCallee(st, env, call["callee"]);
    const items = evalItems(st, env, X.nodesOf(call, "arguments"));
    const vals = A.map(items, (item) => item.value);
    const spread = A.some(items, (item) => item.open);
    if (st.dead) return undef;
    if (base?.tag === "expect") {
      const matcher = MATCHERS.get(key);
      if (matcher === undefined) {
        rt.live += 1;
        return unknownCall(st, vals);
      }
      if (spread) record("unresolved", call);
      if (ARITY[matcher] > 1 && !isStated(items, 1))
        return unknownCall(st, vals);
      judge(
        st,
        matcher,
        call,
        [base.node, ...A.map(items, (item) => item.node)],
        [base.subject, ...vals],
        base.negated
      );
      if (matcher === "deep")
        for (const v of [base.subject, ...vals]) observe(st, v, true);
      return undef;
    }
    if (target.tag === "api") {
      const out = applyApi(st, env, target.path, call, items);
      if (out !== undefined) return out;
    }
    if (target.tag === "fn")
      return inline(st, env, target, spread ? null : vals, call, base);
    const named = spread ? undefined : applyNamed(st, key, base, call, vals);
    if (named !== undefined) return named;
    within(() => runWrapper(st, call, items));
    if (key === "exec" || key === "test") {
      const regexOut = tryRegexLiteralExec({
        call,
        key,
        spread,
        mayOverride: isRegexOverridePossible({
          strange: rt.strange,
          shapedSize: shaped.size,
          mayWriteMember: index.mayWriteMember,
          mayAccessProto: index.mayAccessProto,
          mayHold: index.mayHold,
          hasAccessor: index.hasAccessor,
        }),
        onCoerce: () => convert(st, ...vals),
        result: fresh,
      });
      if (regexOut !== undefined) return regexOut;
    }
    if (target.tag === "choice" && A.some(target.options, mayObligate))
      within(() => record("unresolved", call));
    const logRoot = consoleLogRoot({ call, key });
    if (logRoot !== null && lookup(env.scope, logRoot) === undefined) {
      const savedLive = rt.live;
      const out = callOpaque(st, target, base, vals);
      rt.live = savedLive;
      return out;
    }
    if (base !== undefined && base.tag === "obj" && base.isArray) {
      const safe = isSafeArrayMethod(st, base, key);
      if (safe && !spread && (key === "map" || key === "filter")) {
        const cell = st.heap.get(base);
        if (
          cell?.complete === true &&
          cell.fields.get("length") === lit(0) &&
          cell.fields.size < 2 &&
          !cell.hides
        )
          return arrayOf(st, []);
      }
      if (
        key === "push" ||
        key === "unshift" ||
        key === "pop" ||
        key === "shift" ||
        key === "splice"
      ) {
        const cell = cellOf(st, base);
        if (safe) {
          const next = arrayLengthDelta(cell.grown ?? 0, key, items);
          cell.grown = next;
          if (next > 0) rt.anyGrown = true;
        } else if (key === "pop" || key === "shift" || key === "splice")
          cell.grown = 0;
      }
    }
    return callOpaque(st, target, base, vals);
  };

  const evalObject = (
    st: State,
    env: Env,
    node: AstNode,
    start = 0,
    out = newObject(st, [], true)
  ): Val => {
    const props = X.nodesOf(node, "properties");
    for (let i = start; i < props.length; i += 1) {
      const p = props[i];
      if (!X.isNode(p)) continue;
      if (X.typeOf(p) === "SpreadElement") {
        const from = evaluate(st, env, p["argument"]);
        if (from.tag === "choice") {
          const baseCell = cellOf(st, out);
          const branched = spreadChoiceObject({
            st,
            from,
            out,
            maxVariants: MAX_VARIANTS,
            baseFields: [...baseCell.fields],
            baseComplete: baseCell.complete,
            baseClean:
              baseCell.complete &&
              baseCell.unsure.size === 0 &&
              !baseCell.jumbled &&
              baseCell.traps.size === 0 &&
              !baseCell.hides &&
              !baseCell.roams &&
              !baseCell.escaped,
            cloneState,
            newObject,
            copyFields: (s, into, src) => copyFields(s, env, into, src),
            evalRest: (s, copy) => evalObject(s, env, node, i + 1, copy),
            joinStates,
            adopt,
            either: values.either,
          });
          if (branched !== undefined) return branched;
        }
        copyFields(st, env, out, from);
        continue;
      }
      const key = memberKey(st, env, p);
      const v = evaluate(st, env, p["value"]);
      const cell = cellOf(st, out);
      const held = cell.fields.get(key);
      if (held?.tag === "volatile") cell.fields.set(key, undef);
      if (p["kind"] === "get" || p["kind"] === "set") {
        const bodies = held?.tag === "volatile" ? held.bodies : [];
        if (isComputed(key)) forget(cell, key);
        cell.fields.set(key, values.volatile([...bodies, v]));
        cell.traps = new Set([...cell.traps, v]);
      } else write(st, out, key, v);
    }
    return out;
  };
  const evalArray = (st: State, env: Env, node: AstNode): Val => {
    const items = evalItems(st, env, X.nodesOf(node, "elements"));
    return values.either(
      A.map(variantsOf(items), (variant) => {
        if (A.some(variant, (item) => item.open)) {
          for (const item of variant) escape(st, item.value);
          return newObject(st, [], false, true);
        }
        return newObject(
          st,
          [
            ...A.map(variant, (item, i) => [String(i), item.value] as const),
            ["length", lit(variant.length)],
          ],
          true,
          true
        );
      })
    );
  };
  return {
    evalArray,
    evalCall,
    evalObject,
    evalTagged,
    isTapeSpec,
    tentatively,
  };
};

export const callOps = { create };
