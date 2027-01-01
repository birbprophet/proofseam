import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  ex,
  j,
  parseImports,
  type SArr,
  type SMap,
  type SrcFn,
} from "./core.ts";
import {
  formatImportCycle,
  isImportOnlyLean,
  matchesSpecRoot as msr,
  moduleDeclaresSpecRoot as mdsr,
} from "./dx.ts";

export const modRel = (m: string) => A.join(Str.split(".")(m), p.sep);
const modOL = (d: string, m: string) => `${j(d, modRel(m))}.olean`;

export const buildPlan = ({
  b,
  h,
  p,
  e,
  roots,
}: {
  readonly b: SMap;
  readonly h: SMap;
  readonly p: SMap;
  readonly e: boolean;
  readonly roots?: SArr | undefined;
}) => {
  const all = A.sort(Order.String)(A.dedupe([...b.keys(), ...h.keys()]));
  const ch = new Set(A.filter(all, (m) => b.get(m) !== h.get(m)));
  const bSrc = (m: string) => b.get(m) ?? p.get(m);
  const hSrc = (m: string) => h.get(m) ?? p.get(m);
  const ic = new Map<string, Array<string>>();
  const rev = new Map<string, Array<string>>();
  const im = (src?: string) => {
    if (!src) return [];
    let r = ic.get(src);
    if (!r) ic.set(src, (r = parseImports(src)));
    return r;
  };
  for (const m of all)
    for (const imp of A.dedupe([...im(b.get(m)), ...im(h.get(m))]))
      rev.set(imp, [...(rev.get(imp) ?? []), m]);
  const topo = (f: SrcFn, rs: Iterable<string>) => {
    const [v, st, o] = [new Set<string>(), new Set<string>(), [] as string[]];
    const go = (m: string) => {
      if (st.has(m)) {
        const path = [...st];
        const idx = path.indexOf(m);
        throw new Error(formatImportCycle([...path.slice(idx), m]));
      }
      const src = v.has(m) ? undefined : f(m);
      if (src === undefined) return;
      st.add(m);
      for (const d of im(src)) go(d);
      st.delete(m);
      v.add(m);
      o.push(m);
    };
    for (const m of A.sort(Order.String)([...rs])) go(m);
    return o;
  };
  const walk = (
    starts: Iterable<string>,
    step: (x: string) => Iterable<string>
  ) => {
    const seen = new Set<string>();
    const q = [...starts];
    for (let i = 0; i < q.length; i += 1) {
      const x = q[i] ?? "";
      if (seen.has(x)) continue;
      seen.add(x);
      for (const d of step(x)) if (!seen.has(d)) q.push(d);
    }
    return seen;
  };
  const closureFrom = (starts: SArr, f: SrcFn) =>
    walk(starts, (x) => {
      const src = f(x);
      return src === undefined ? [] : im(src);
    });
  const newlyReachable = (m: string) => {
    const bs = new Set(im(bSrc(m)));
    return closureFrom(
      A.filter(im(hSrc(m)), (x) => !bs.has(x)),
      hSrc
    );
  };
  const hasHeadCycle = (m: string) => {
    const seen = new Map<string, number>();
    let cyc = false;
    const go = (x: string) => {
      if (cyc) return;
      const s = seen.get(x);
      if (s === 1) {
        cyc = true;
        return;
      }
      if (s === 2) return;
      const src = hSrc(x);
      if (src === undefined) return;
      seen.set(x, 1);
      for (const d of im(src)) go(d);
      seen.set(x, 2);
    };
    go(m);
    return cyc;
  };
  const deletedRetained = (ms: Iterable<string>) =>
    A.some(
      [...ms],
      (v) =>
        bSrc(v) !== undefined &&
        A.some(
          im(bSrc(v)),
          (imp) => bSrc(imp) !== undefined && hSrc(imp) === undefined
        )
    );
  const isPrunableBarrel = (m: string) => {
    const bs = bSrc(m);
    const hs = hSrc(m);
    if (bs === undefined || hs === undefined) return false;
    if (!isImportOnlyLean(bs) || !isImportOnlyLean(hs)) return false;
    const bsImps = im(bs);
    const hsImps = im(hs);
    const hi = new Set(hsImps);
    if (!A.every(bsImps, (x) => hi.has(x))) return false;
    if (hasHeadCycle(m)) return false;
    const nr = newlyReachable(m);
    if (deletedRetained([m, ...nr])) return false;
    if (A.some([...nr], (t) => hSrc(t) === undefined)) return false;
    const baseReach = closureFrom(bsImps, bSrc);
    const isHeadBarrel = (t: string) => {
      const s = hSrc(t);
      return s !== undefined && isImportOnlyLean(s);
    };
    return !A.some(
      [...nr],
      (t) =>
        t !== m &&
        bSrc(t) !== undefined &&
        !ch.has(t) &&
        !baseReach.has(t) &&
        !isHeadBarrel(t)
    );
  };
  const tg0 = new Set<string>();
  const nrAll = new Set<string>();
  if (e || ch.size === 0) for (const m of all) tg0.add(m);
  else
    walk(ch, (m) => {
      const [bs0, hs0] = [bSrc(m), hSrc(m)];
      if (
        ch.has(m) &&
        ((bs0 !== undefined && hs0 !== undefined) ||
          (bs0 !== undefined && isImportOnlyLean(bs0)) ||
          (hs0 !== undefined && isImportOnlyLean(hs0)))
      ) {
        const baseReach = closureFrom(im(bSrc(m)), bSrc);
        for (const t of newlyReachable(m))
          if (
            !baseReach.has(t) &&
            (bSrc(t) !== undefined || hSrc(t) !== undefined)
          )
            nrAll.add(t);
      }
      const prunable = isPrunableBarrel(m);
      if (!prunable) tg0.add(m);
      return [...(prunable ? newlyReachable(m) : []), ...(rev.get(m) ?? [])];
    });
  const scoped =
    !(all.length === 1 && all[0] === "_PSMod") && (roots?.length ?? 0) > 0;
  const hr = (m: string) =>
    mdsr(bSrc(m) ?? "", roots ?? []) || mdsr(hSrc(m) ?? "", roots ?? []);
  const tg = scoped
    ? new Set(A.filter([...tg0], (n) => msr({ name: n, roots }) || hr(n)))
    : tg0;
  const [bO, hO, di] = [topo(bSrc, tg), topo(hSrc, tg), new Set<string>(ch)];
  const both = A.dedupe([...bO, ...hO]);
  for (const m of both) if (bSrc(m) !== hSrc(m)) di.add(m);
  for (const t of nrAll) di.add(t);
  for (let fix = true; fix;) {
    fix = false;
    for (const m of both)
      if (
        !di.has(m) &&
        A.some([...im(bSrc(m)), ...im(hSrc(m))], (x) => di.has(x))
      ) {
        di.add(m);
        fix = true;
      }
  }
  const fl = (xs: SArr, z: Set<string>) => A.filter(xs, (m) => z.has(m));
  const sh = A.filter(both, (m) => !di.has(m));
  const [bOSet, hOSet] = [new Set(bO), new Set(hO)];
  return {
    sh,
    bD: fl(bO, di),
    hD: fl(hO, di),
    bR: A.dedupe([...fl(bO, tg), ...A.filter(sh, (m) => !bOSet.has(m))]),
    hR: A.dedupe([...fl(hO, tg), ...A.filter(sh, (m) => !hOSet.has(m))]),
    bSrc,
    hSrc,
    im,
  };
};

export interface AmbPlan {
  readonly sh: ReadonlyArray<string>;
  readonly bD: ReadonlyArray<string>;
  readonly hD: ReadonlyArray<string>;
  readonly bSrc: (m: string) => string | undefined;
  readonly hSrc: (m: string) => string | undefined;
  readonly im: (src?: string) => ReadonlyArray<string>;
}

export interface FindAmbInput {
  readonly plan: AmbPlan;
  readonly deps: ReadonlyArray<string>;
  readonly readFile?: (path: string) => Uint8Array;
}

export const findAmb = ({
  plan: pl,
  deps,
  readFile = (path) => fs.readFileSync(path),
}: FindAmbInput): string => {
  if (deps.length === 0) return "";
  const local = new Set([...pl.sh, ...pl.bD, ...pl.hD]);
  const need = new Set<string>();
  const hits = (m: string) => A.filter(deps, (d) => ex(modOL(d, m)));
  for (const m of local) {
    const hs = hits(m);
    if (hs.length > 0)
      return `Ambiguous module ${m}: project source conflicts with ${A.join(hs, ", ")}`;
    if (deps.length > 1)
      for (const imp of A.dedupe([...pl.im(pl.bSrc(m)), ...pl.im(pl.hSrc(m))]))
        if (!local.has(imp)) need.add(imp);
  }
  if (deps.length <= 1) return "";
  const hashOf = (x: string, m: string) =>
    createHash("sha256")
      .update(readFile(modOL(x, m)))
      .digest("hex");
  for (const m of A.sort(Order.String)([...need])) {
    const hs = hits(m);
    const [firstDir, ...restDirs] = hs;
    if (firstDir === undefined || restDirs.length === 0) continue;
    const first = hashOf(firstDir, m);
    for (const x of restDirs) {
      if (hashOf(x, m) !== first)
        return `Ambiguous module ${m}: distinct outputs at ${A.join(hs, ", ")}`;
    }
  }
  return "";
};
