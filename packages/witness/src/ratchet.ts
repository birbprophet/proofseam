import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as S from "effect/Schema";

const strict = { onExcessProperty: "error" } as const;
const NameList = S.Array(S.String);

export const RatchetGateVerdict = S.Struct({
  passed: S.Boolean,
  newUnsealed: NameList,
  sealedSinceBaseline: NameList,
  nextBaseline: NameList,
});
export type RatchetGateVerdict = typeof RatchetGateVerdict.Type;
export const decodeRatchetGateVerdict = (input: unknown) =>
  S.decodeUnknownResult(RatchetGateVerdict)(input, strict);

export const EffectTag = S.Literals([
  "pure",
  "floatArith",
  "unsafeCode",
  "ambientIO",
  "uninspected",
]);
export type EffectTag = typeof EffectTag.Type;
const isEffectTag = S.is(EffectTag);

export const SeamDepsViolation = S.Struct({
  module: S.String,
  tag: EffectTag,
  path: NameList,
});
export type SeamDepsViolation = typeof SeamDepsViolation.Type;

export const SeamDepsVerdict = S.Struct({
  passed: S.Boolean,
  reachable: NameList,
  violations: S.Array(SeamDepsViolation),
});
export type SeamDepsVerdict = typeof SeamDepsVerdict.Type;
export const decodeSeamDepsVerdict = (input: unknown) =>
  S.decodeUnknownResult(SeamDepsVerdict)(input, strict);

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

const uniq = (xs: Iterable<string>): Array<string> => [...new Set(xs)];

type Names = ReadonlyArray<string>;

export const ratchetUpdate: {
  (currentUnsealed: Names): (baseline: Names) => Names;
  (baseline: Names, currentUnsealed: Names): Names;
} = dual(2, (baseline: Names, currentUnsealed: Names): Names => {
  const live = new Set(currentUnsealed);
  return A.filter(baseline, (f) => live.has(f));
});

export const evaluateRatchetGate: {
  (currentUnsealed: Names): (baseline: Names) => RatchetGateVerdict;
  (baseline: Names, currentUnsealed: Names): RatchetGateVerdict;
} = dual(2, (baseline: Names, currentUnsealed: Names): RatchetGateVerdict => {
  const known = new Set(baseline);
  const live = new Set(currentUnsealed);
  const newUnsealed = uniq(A.filter(currentUnsealed, (f) => !known.has(f)));
  return {
    passed: newUnsealed.length === 0,
    newUnsealed,
    sealedSinceBaseline: uniq(A.filter(baseline, (f) => !live.has(f))),
    nextBaseline: ratchetUpdate(baseline, currentUnsealed),
  };
});

const adjacency = (
  graph: ImportGraph
): ReadonlyMap<string, ReadonlyArray<string>> => {
  const out = new Map<string, Array<string>>();
  for (const [m, deps] of graph) out.set(m, [...(out.get(m) ?? []), ...deps]);
  return out;
};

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
  const adj = adjacency(graph);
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

export const reachableModules: {
  (roots: Names): (graph: ImportGraph) => Names;
  (graph: ImportGraph, roots: Names): Names;
} = dual(
  2,
  (graph: ImportGraph, roots: Names): Names => explore(graph, roots).order
);

export const evaluateSeamDependencies = (
  input: SeamDepsInput
): SeamDepsVerdict => {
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
