import * as A from "effect/Array";
import * as S from "effect/Schema";

export const EffectTag = S.Literals([
  "pure",
  "floatArith",
  "unsafeCode",
  "ambientIO",
  "uninspected",
]);
export type EffectTag = typeof EffectTag.Type;
const isEffectTag = S.is(EffectTag);

export type ImportGraph =
  | ReadonlyMap<string, ReadonlyArray<string>>
  | ReadonlyArray<readonly [string, ReadonlyArray<string>]>;
export type EffectTags =
  | ReadonlyMap<string, EffectTag>
  | ReadonlyArray<readonly [string, EffectTag]>;

export interface SeamDepsInput {
  readonly graph: ImportGraph;
  readonly allowlist: ReadonlyArray<string>;
  readonly tags: EffectTags;
  readonly roots: ReadonlyArray<string>;
}

const tagLookup = (tags: EffectTags) => {
  const table = new Map<string, EffectTag>();
  for (const [m, t] of tags) {
    const norm: EffectTag = isEffectTag(t) ? t : "uninspected";
    const prev = table.get(m);
    if (prev === undefined) table.set(m, norm);
    else if (prev !== norm) table.set(m, "uninspected");
  }
  return (m: string): EffectTag => table.get(m) ?? "uninspected";
};

const explore = (graph: ImportGraph, roots: ReadonlyArray<string>) => {
  const adj = new Map<string, Array<string>>();
  for (const [m, deps] of graph) adj.set(m, [...(adj.get(m) ?? []), ...deps]);
  const parent = new Map<string, string | undefined>();
  const order: Array<string> = [];
  for (const r of roots)
    if (!parent.has(r)) {
      parent.set(r, undefined);
      order.push(r);
    }
  for (let i = 0; i < order.length; i += 1) {
    const a = order[i] ?? "";
    for (const m of adj.get(a) ?? [])
      if (!parent.has(m)) {
        parent.set(m, a);
        order.push(m);
      }
  }
  const pathTo = (m: string): ReadonlyArray<string> => {
    const chain: Array<string> = [];
    for (let x: string | undefined = m; x !== undefined; x = parent.get(x))
      chain.push(x);
    return chain.reverse();
  };
  return { order, pathTo };
};

export const evaluateSeamDependencies = (input: SeamDepsInput) => {
  const { order, pathTo } = explore(input.graph, input.roots);
  const allow = new Set(input.allowlist);
  const tagOf = tagLookup(input.tags);
  const violations = A.flatMap(order, (m) => {
    const tag = tagOf(m);
    return allow.has(m) || tag === "pure"
      ? []
      : [{ module: m, tag, path: pathTo(m) }];
  });
  return { passed: violations.length === 0, reachable: order, violations };
};
