import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import { dual } from "effect/Function";

const MAX_CYCLE_HOPS = 16;

export const formatImportCycle = (labels: ReadonlyArray<string>): string => {
  if (labels.length <= MAX_CYCLE_HOPS + 1)
    return `Lean import cycle: ${A.join(labels, " -> ")}`;
  const head = labels.slice(0, MAX_CYCLE_HOPS);
  const omitted = labels.length - MAX_CYCLE_HOPS - 1;
  const end = labels[labels.length - 1] ?? "";
  return `Lean import cycle: ${A.join(head, " -> ")} -> ... (+${String(omitted)} more) -> ${end}`;
};

export const computeDagWaves: {
  (
    depsOf: (m: string) => ReadonlyArray<string>
  ): (modules: ReadonlyArray<string>) => ReadonlyArray<ReadonlyArray<string>>;
  (
    modules: ReadonlyArray<string>,
    depsOf: (m: string) => ReadonlyArray<string>
  ): ReadonlyArray<ReadonlyArray<string>>;
} = dual(
  2,
  (
    modules: ReadonlyArray<string>,
    depsOf: (m: string) => ReadonlyArray<string>
  ): ReadonlyArray<ReadonlyArray<string>> => {
    const msSet = new Set(modules);
    const depth = new Map<string, number>();
    const st = new Set<string>();
    const get = (m: string): number => {
      const hit = depth.get(m);
      if (hit !== undefined) return hit;
      if (st.has(m)) {
        const path = [...st];
        const idx = path.indexOf(m);
        const cyc = [...path.slice(idx < 0 ? 0 : idx), m];
        throw new Error(formatImportCycle(cyc));
      }
      st.add(m);
      let d0 = 0;
      for (const k of depsOf(m)) {
        if (!msSet.has(k)) continue;
        d0 = Math.max(d0, get(k) + 1);
      }
      st.delete(m);
      depth.set(m, d0);
      return d0;
    };
    for (const m of modules) get(m);
    const grouped = new Map<number, Array<string>>();
    for (const m of modules) {
      const w = depth.get(m) ?? 0;
      const cur = grouped.get(w);
      if (cur) cur.push(m);
      else grouped.set(w, [m]);
    }
    const top = A.reduce([...grouped.keys()], -1, (a, b) => (b > a ? b : a));
    return top < 0 ? [] : A.makeBy(top + 1, (i) => grouped.get(i) ?? []);
  }
);

export interface DagNode<K extends string = string> {
  readonly id: K;
  readonly label?: string;
  readonly deps: ReadonlyArray<K>;
}

const validateDagAcyclic = <K extends string>(
  nodes: ReadonlyArray<DagNode<K>>
): void => {
  const byId = new Map<string, DagNode<K>>();
  for (const n of nodes) {
    if (byId.has(n.id)) throw new Error(`Duplicate DAG node id: ${n.id}`);
    byId.set(n.id, n);
  }
  const done = new Set<string>();
  const st = new Set<string>();
  const visit = (id: string): void => {
    if (done.has(id)) return;
    if (st.has(id)) {
      const path = [...st];
      const idx = path.indexOf(id);
      const cyc = [...path.slice(idx < 0 ? 0 : idx), id];
      const labels = A.map(cyc, (k) => byId.get(k)?.label ?? k);
      throw new Error(formatImportCycle(labels));
    }
    st.add(id);
    const node = byId.get(id);
    if (node) {
      for (const d of node.deps) {
        if (!byId.has(d)) continue;
        visit(d);
      }
    }
    st.delete(id);
    done.add(id);
  };
  for (const n of nodes) visit(n.id);
};

export const scheduleDag = <N extends DagNode, Err, R = never>(input: {
  readonly nodes: ReadonlyArray<N>;
  readonly run: (node: N) => E.Effect<void, Err, R>;
  readonly onCycle: (message: string) => Err;
}): E.Effect<void, Err, R> =>
  E.gen(function* () {
    const { nodes, run, onCycle } = input;
    yield* E.try({
      try: () => validateDagAcyclic(nodes),
      catch: (e) => onCycle(e instanceof Error ? e.message : String(e)),
    });
    if (nodes.length === 0) return;
    const defs = new Map<string, Def.Deferred<void, Err>>();
    for (const n of nodes) defs.set(n.id, Def.makeUnsafe<void, Err>());
    yield* E.forEach(
      nodes,
      (n) => {
        const self = defs.get(n.id);
        const depDefs = A.flatMap(A.dedupe(n.deps), (d) => {
          const dep = defs.get(d);
          return dep !== undefined ? [dep] : [];
        });
        const work = E.forEach(depDefs, Def.await, {
          concurrency: 1,
          discard: true,
        }).pipe(E.andThen(run(n)));
        return self
          ? work.pipe(E.onExit((exit) => Def.done(self, exit)))
          : work;
      },
      { concurrency: nodes.length, discard: true }
    );
  });
