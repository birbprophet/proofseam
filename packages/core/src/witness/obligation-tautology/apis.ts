import * as A from "effect/Array";
import * as Str from "effect/String";

import { isActiveForwardedTape } from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import type { AstNode, State, Val } from "../obligation-values.ts";
import {
  type Env,
  type Item,
  type Runtime,
  sharedConst,
  sharedOps,
} from "./shared.ts";

const { MAX_ELEMENTS, MAX_VARIANTS, PROPERTIES, TAPES } = sharedConst;
const { adopt, ownEntries } = sharedOps;

const create = (rt: Runtime) => {
  const {
    cellOf,
    charge,
    cloneState,
    forwardedParams,
    fresh,
    lit,
    markShaped,
    operands,
    outcomes,
    record,
    runPredicate,
    stack,
    touch,
    undef,
    values,
  } = rt;
  const access: Runtime["access"] = (...args) => rt.access(...args);
  const convert: Runtime["convert"] = (...args) => rt.convert(...args);
  const deepSame: Runtime["deepSame"] = (...args) => rt.deepSame(...args);
  const evaluate: Runtime["evaluate"] = (...args) => rt.evaluate(...args);
  const hide: Runtime["hide"] = (...args) => rt.hide(...args);
  const isLocal: Runtime["isLocal"] = (...args) => rt.isLocal(...args);
  const isTapeSpec: Runtime["isTapeSpec"] = (...args) => rt.isTapeSpec(...args);
  const joinStates: Runtime["joinStates"] = (...args) => rt.joinStates(...args);
  const literalChecks: Runtime["literalChecks"] = (...args) =>
    rt.literalChecks(...args);
  const mayAct: Runtime["mayAct"] = (...args) => rt.mayAct(...args);
  const observe: Runtime["observe"] = (...args) => rt.observe(...args);
  const read: Runtime["read"] = (...args) => rt.read(...args);
  const runModel: Runtime["runModel"] = (...args) => rt.runModel(...args);
  const runTape: Runtime["runTape"] = (...args) => rt.runTape(...args);
  const unknownCall: Runtime["unknownCall"] = (...args) =>
    rt.unknownCall(...args);
  const write: Runtime["write"] = (...args) => rt.write(...args);

  const elementsOf = (st: State, v: Val): ReadonlyArray<Val> | undefined => {
    if (v.tag !== "obj" || !v.isArray) return undefined;
    const cell = st.heap.get(v);
    const size =
      cell?.complete === true ? cell.fields.get("length") : undefined;
    if (size?.tag !== "lit" || typeof size.value !== "number") return undefined;
    if (size.value > MAX_ELEMENTS) return undefined;
    return A.makeBy(size.value, (i) => read(st, v, String(i))).slice(
      0,
      size.value
    );
  };
  const spreadItems = (
    st: State,
    raw: AstNode,
    value: Val
  ): ReadonlyArray<Item> => {
    const known = elementsOf(st, value);
    return known === undefined
      ? [{ node: raw, value, open: true }]
      : A.map(known, (v) => {
          const node: AstNode = { ...raw };
          outcomes.set(node, v);
          return { node, value: v, open: false };
        });
  };
  const evalItems = (
    st: State,
    env: Env,
    items: ReadonlyArray<unknown>
  ): ReadonlyArray<Item> =>
    A.flatMap(items, (raw): ReadonlyArray<Item> => {
      if (X.typeOf(raw) !== "SpreadElement" || !X.isNode(raw))
        return [{ node: raw, value: evaluate(st, env, raw), open: false }];
      const inner = X.unwrap(raw["argument"]);
      if (X.typeOf(inner) === "ArrayExpression")
        return evalItems(st, env, X.nodesOf(inner, "elements"));
      const value = evaluate(st, env, inner);
      if (value.tag !== "choice") return spreadItems(st, raw, value);
      const ways = A.map(value.options, (o) => spreadItems(st, raw, o));
      return [{ node: raw, value, open: true, ways }];
    });
  const variantsOf = (
    items: ReadonlyArray<Item>
  ): ReadonlyArray<ReadonlyArray<Item>> => {
    let out: ReadonlyArray<ReadonlyArray<Item>> = [[]];
    for (const item of items) {
      const options = item.ways ?? [];
      const splits =
        options.length > 0 && out.length * options.length <= MAX_VARIANTS;
      const ways = splits ? options : [[item]];
      out = A.flatMap(out, (head) => A.map(ways, (way) => [...head, ...way]));
    }
    return out;
  };
  const isStated = (items: ReadonlyArray<Item>, count: number): boolean =>
    items.length === 0 || A.every(items.slice(0, count), (item) => !item.open);
  const isCallable = (v: Val): boolean =>
    A.some(values.optionsOf(v), (o) => o.tag === "fn" || o.tag === "wrapped");
  const explicitIn = (
    st: State,
    path: string,
    items: ReadonlyArray<Item>
  ): ReadonlyArray<Item> =>
    A.filter(items, ({ open, value }) => {
      if (open) return false;
      if (TAPES.has(path)) return isTapeSpec(st, value);
      return (
        isCallable(value) ||
        (X.EXPLORERS.has(path) &&
          A.some(values.optionsOf(value), (o) => o.tag === "obj"))
      );
    });
  const runObligation = (
    st: State,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): void => {
    if (
      isActiveForwardedTape({
        isTape: TAPES.has(path),
        itemCount: items.length,
        arg: items[0]?.node,
        activeExportedFn: rt.activeExportedFn,
        topFn: stack.at(-1),
        forwardedParams,
        outcomes,
      })
    )
      return;
    const stated = X.EXPLORERS.has(path) && literalChecks(call);
    for (const variant of variantsOf(items)) {
      if (A.some(variant, (item) => item.open)) record("unresolved", call);
      const item = PROPERTIES.has(path) ? variant.at(-1) : variant[0];
      const slots =
        item?.open === true ? explicitIn(st, path, variant) : [item];
      for (const slot of slots) {
        const value = slot?.value ?? undef;
        if (TAPES.has(path)) runTape(st, value, call);
        else if (X.EXPLORERS.has(path)) runModel(st, value, call, stated);
        else runPredicate(st, value, null, true, call);
      }
    }
  };
  const runWrapper = (
    st: State,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): void => {
    const anywhere = A.some(items, (item) => item.open);
    const found = A.map(variantsOf(items), (variant) => ({
      open: A.some(variant, (item) => item.open),
      specs: A.filter(anywhere ? variant : variant.slice(0, 1), (item) =>
        isTapeSpec(st, item.value)
      ),
    }));
    if (!A.some(found, ({ specs }) => specs.length > 0)) return;
    for (const { open, specs } of found) {
      if (open) record("unresolved", call);
      for (const spec of specs) runTape(st, spec.value, call);
    }
  };
  const reshape = (st: State, before: State, target: Val) => {
    const [cell, old] = [cellOf(st, target), before.heap.get(target)];
    if (old !== undefined) {
      cell.former = new Map([...old.former, ...old.fields]);
      cell.wasComplete = old.complete || old.wasComplete;
    }
    cell.fields.clear();
    cell.complete = false;
    markShaped(st, target);
    cell.roams = isLocal(target);
    touch(target, true);
  };
  const copyFields = (st: State, env: Env, into: Val, from: Val) => {
    observe(st, from, false);
    if (from.tag === "lit") {
      const text = typeof from.value === "string" ? from.value : "";
      charge(text.length);
      for (let i = 0; i < text.length; i += 1)
        write(st, into, String(i), lit(Str.slice(i, i + 1)(text)));
      return;
    }
    const { heap } = st;
    const held = heap.get(from);
    if (from.tag !== "obj" || held === undefined) {
      write(st, into, null, fresh(undefined, mayAct(from)));
      hide(cellOf(st, into), from);
      if (into.tag === "obj" && into.isArray) cellOf(st, into).patched = true;
      return;
    }
    let cell = held;
    const refresh = () => {
      cell = heap.get(from) ?? held;
    };
    const entries = A.filter(
      ownEntries(cell.fields),
      ([k]) => !(from.isArray && k === "length")
    );
    const resizes =
      into.tag === "obj" &&
      into.isArray &&
      !from.isArray &&
      !cell.complete &&
      !cell.fields.has("length");
    const target = { roams: false, hides: false };
    if (!cell.complete) {
      write(st, into, null, fresh(undefined, cell.hides));
      target.roams = true;
      refresh();
      target.hides ||= cell.hides;
      const current = cellOf(st, into);
      current.roams = target.roams;
      current.hides ||= target.hides;
      if (into.tag === "obj" && into.isArray) current.patched = true;
    }
    const effects = () => {
      refresh();
      if (!cell.jumbled && cell.complete) return;
      access(st, into, cellOf(st, into).traps);
      access(st, from, cell.traps);
      refresh();
      if (into.tag === "obj" && into.isArray && cell.fields.has("length"))
        convert(st, read(st, from, "length"));
      refresh();
    };
    effects();
    for (const [k] of entries) {
      const v = read(st, from, k);
      if (!cellOf(st, from).unsure.has(k)) {
        write(st, into, k, v);
        continue;
      }
      const skipped = cloneState(st);
      write(st, into, k, v);
      adopt(st, joinStates(st, skipped)[0]);
    }
    effects();
    if (cell.jumbled) cellOf(st, into).jumbled = true;
    if (resizes) write(st, into, null, fresh());
  };
  const applyNamed = (
    st: State,
    name: string,
    base: Val | undefined,
    call: AstNode,
    vals: ReadonlyArray<Val>
  ): Val | undefined => {
    const pair: readonly [Val | undefined, Val | undefined] =
      vals.length === 2 ? [vals[0], vals[1]] : [base, vals[0]];
    if (name === "eq" || name === "Eq" || name === "equals") {
      const [a, b] = pair;
      if (a === undefined || b === undefined || vals.length > 2)
        return undefined;
      operands.set(call, [a, b]);
      const same = deepSame(st, a, b);
      for (const v of [a, b]) observe(st, v, true);
      if (same) return lit(true);
      if (!deepSame(st, a, b, true)) return undefined;
      unknownCall(st, [a, b]);
      return fresh(lit(true));
    }
    if ((name === "Implies" || name === "implies") && pair[0] && pair[1]) {
      const v = values.logical("or", values.not(pair[0]), pair[1]);
      return values.truth(v) === true && values.isBoolean(v)
        ? lit(true)
        : undefined;
    }
    return undefined;
  };
  const callOpaque = (
    st: State,
    target: Val,
    base: Val | undefined,
    vals: ReadonlyArray<Val>
  ): Val =>
    unknownCall(st, [target, ...(base === undefined ? [] : [base]), ...vals]);
  return {
    applyNamed,
    callOpaque,
    copyFields,
    elementsOf,
    evalItems,
    isCallable,
    isStated,
    reshape,
    runObligation,
    runWrapper,
    variantsOf,
  };
};

export const apiOps = { create };
