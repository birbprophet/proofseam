import { createHash, randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type DeclFinding,
  dedupeP,
  err,
  ex,
  GateHit,
  inPath,
  j,
  leanThreadArgs,
  parseImports,
  Raw,
  rm,
  type SArr,
  type SbX,
  type SMap,
  type SrcFn,
  sync,
  type WitnessError,
  wr,
} from "./core.ts";
import {
  type DagNode,
  formatImportCycle,
  isImportOnlyLean,
  matchesSpecRoot as msr,
  moduleDeclaresSpecRoot as mdsr,
  scheduleDag,
} from "./dx.ts";
import { type Ctx, resolveDeps, runSb } from "./runtime.ts";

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

const modRel = (m: string) => A.join(Str.split(".")(m), p.sep);
const modOL = (d: string, m: string) => `${j(d, modRel(m))}.olean`;
const SH_EXTS = [
  ".olean",
  ".olean.server",
  ".olean.private",
  ".ilean",
  ".ir",
  ".ir.sig",
];

const copyModArts = (srcDir: string, dstDir: string, m: string) =>
  sync(() => {
    const rel = modRel(m);
    let hasOlean = false;
    for (const ext of SH_EXTS) {
      const src = `${j(srcDir, rel)}${ext}`;
      if (
        !ex(src) ||
        !fs.lstatSync(src).isFile() ||
        !inPath({ root: srcDir, x: src })
      )
        continue;
      const dst = `${j(dstDir, rel)}${ext}`;
      fs.mkdirSync(p.dirname(dst), { recursive: true });
      fs.copyFileSync(src, dst);
      if (ext === ".olean") hasOlean = true;
    }
    if (!hasOlean) throw new Error(`Missing compiled artifact for ${m}`);
  });

const rootPkg = (m: string) => Str.split(".")(m)[0];
const linkModArts = (srcDir: string, dstDir: string, m: string) =>
  sync(() => {
    const rel = modRel(m);
    for (const ext of SH_EXTS) {
      const src = `${j(srcDir, rel)}${ext}`;
      if (
        !ex(src) ||
        !fs.lstatSync(src).isFile() ||
        !inPath({ root: srcDir, x: src })
      )
        continue;
      const dst = `${j(dstDir, rel)}${ext}`;
      fs.mkdirSync(p.dirname(dst), { recursive: true });
      fs.linkSync(src, dst);
    }
  });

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

export const gateFinding = (g: GateHit): DeclFinding => ({
  name: "_PSMod",
  declKind: "axiom",
  kind: "SILENT_WEAKENING",
  direction: "weaker",
  coveringTheorems: [],
  unfoldedDeps: [],
  detail: `forbidden elaboration escape ${g.token} in ${g.side} ${g.mod}:${String(g.line)}`,
  unmentioned: false,
  origin: "direct",
});

const GATE_BAD_RE = /^(BAD|PARSE|ELAB):(\d+):(.*)$/;
const gateResult = (
  n: string,
  side: string,
  mod: string,
  out: string
): E.Effect<void, WitnessError | GateHit> => {
  const pre = `${n}:GATE:`;
  const ls = A.filter(Str.split("\n")(out), Str.startsWith(pre));
  const rest = ls.length === 1 ? Str.slice(pre.length)(ls[0] ?? "") : "";
  if (rest === "OK") return E.void;
  const bad = GATE_BAD_RE.exec(rest);
  if (bad === null) return E.fail(err(`Invalid gate output for ${mod}`));
  const [line, token] = [Number(bad[2]), bad[3] ?? ""];
  if (bad[1] === "PARSE")
    return E.fail(err(`Lean parse error in ${side} ${mod}:${String(line)}`));
  if (bad[1] === "ELAB")
    return E.fail(
      err(`Lean failed (compile ${mod}): ${String(line)}: ${token}`)
    );
  return E.fail(GateHit.make({ side, mod, line, token }));
};

const PURE_MOD_NAME_RE = /^[A-Za-z_][A-Za-z0-9_]*$/;
const IMPURE_SRC_RE =
  /#|include_str|run_cmd|\belab\b|\bmacro\b|\bsyntax\b|\bextern\b|\bunsafe\b|implemented_by|set_option|\bopen\s+Lean\b/u;
type ModArtEntry = readonly [string, Uint8Array];
const PURE_CACHE_MAX = 512;
const pureModCache = new Map<string, ReadonlyArray<ModArtEntry>>();
const pureModInflight = new Map<
  string,
  Def.Deferred<ReadonlyArray<ModArtEntry>, WitnessError | GateHit>
>();

const readModArts = (
  srcDir: string,
  m: string
): E.Effect<ReadonlyArray<ModArtEntry>, WitnessError> =>
  sync(() => {
    const rel = modRel(m);
    const out: Array<ModArtEntry> = [];
    let hasOlean = false;
    for (const ext of SH_EXTS) {
      const src = `${j(srcDir, rel)}${ext}`;
      if (
        !ex(src) ||
        !fs.lstatSync(src).isFile() ||
        !inPath({ root: srcDir, x: src })
      )
        continue;
      out.push([ext, new Uint8Array(fs.readFileSync(src))]);
      if (ext === ".olean") hasOlean = true;
    }
    if (!hasOlean) throw new Error(`Missing compiled artifact for ${m}`);
    return out;
  });

const writeModArts = (
  dstDir: string,
  m: string,
  arts: ReadonlyArray<ModArtEntry>
): E.Effect<void, WitnessError> =>
  E.forEach(
    arts,
    ([ext, bytes]) => {
      const dst = `${j(dstDir, modRel(m))}${ext}`;
      const tmp = `${dst}.${randomBytes(4).toString("hex")}.tmp`;
      return E.acquireUseRelease(
        sync(() => {
          fs.mkdirSync(p.dirname(dst), { recursive: true });
          return fs.openSync(tmp, "w");
        }),
        (fd) => sync(() => fs.writeSync(fd, bytes)),
        (fd) => E.sync(() => fs.closeSync(fd))
      ).pipe(E.andThen(sync(() => fs.renameSync(tmp, dst))));
    },
    { concurrency: 1, discard: true }
  );

const encodeAxioms = S.encodeSync(S.fromJsonString(S.Array(S.String)));

export const runLean = ({
  allowAxioms = [],
  c,
  pl,
  o,
  sr,
}: {
  readonly c: Ctx;
  readonly pl: ReturnType<typeof buildPlan>;
  readonly o: boolean;
  readonly sr?: SArr | undefined;
  readonly allowAxioms?: SArr | undefined;
}) => {
  const [rt, drv, , , li] = c;
  const opts = li.opts;
  let st = "";
  return E.gen(function* () {
    st = yield* sync(() => fs.mkdtempSync(j(rt.rC, "r-")));
    const [uD, bD, hD, lD, dD] = [
      j(st, "u"),
      j(st, "b"),
      j(st, "h"),
      j(st, "l"),
      j(st, "d"),
    ];
    yield* sync(() => A.forEach([uD, bD, hD, lD, dD], (d) => fs.mkdirSync(d)));
    const sideOf = new Map([
      [uD, "shared"],
      [bD, "base"],
    ]);
    const depRo = yield* resolveDeps({ ctx: c, lD });
    const amb = yield* sync(() => findAmb({ plan: pl, deps: depRo }));
    if (amb) return yield* err(amb);
    const lpOf = (hs: SArr) =>
      A.join(dedupeP([...hs, ...depRo, j(rt.sr, "lib/lean")]), p.delimiter);
    const pureKey = (m: string, src: string): string | undefined => {
      if (
        c[3] !== undefined ||
        depRo.length > 0 ||
        pl.im(src).length > 0 ||
        !PURE_MOD_NAME_RE.test(m) ||
        IMPURE_SRC_RE.test(src)
      )
        return undefined;
      return createHash("sha256")
        .update(`${rt.sr}\0${A.join(opts, "\0")}\0${m}\0${src}`)
        .digest("hex");
    };
    const compDirect = (
      d: string,
      m: string,
      src: string,
      ro: SArr,
      lp: SArr,
      singleThread: boolean
    ) => {
      const rel = modRel(m);
      return E.acquireUseRelease(
        sync(() => fs.mkdtempSync(j(st, "m-"))),
        (wM) => {
          const lf = `${j(wM, rel)}.lean`;
          const of = `${j(wM, rel)}.olean`;
          const a = leanThreadArgs(singleThread ? 1 : rt.jobs, [
            "-DwarningAsError=false",
            ...opts,
            "-R",
            wM,
            "-o",
            of,
            lf,
          ]);
          const e = { ...rt.env, LEAN_PATH: lpOf(lp) };
          const gn = randomBytes(8).toString("hex");
          const side = sideOf.get(d) ?? "head";
          const ga = ["gate", gn, lf, m, ...opts];
          const sbX: SbX = [[d, ...ro], "", 60_000];
          return wr({ f: lf, c: src }).pipe(
            E.andThen(
              runSb({
                ctx: c,
                ca: [drv, ga],
                wD: wM,
                env0: e,
                phase: `gate ${m}`,
                x: sbX,
              })
            ),
            E.flatMap((out) => gateResult(gn, side, m, out)),
            E.andThen(
              runSb({
                ctx: c,
                ca: [rt.q("lean"), a],
                wD: wM,
                env0: e,
                phase: `compile ${m}`,
                x: sbX,
              })
            ),
            E.andThen(copyModArts(wM, d, m))
          );
        },
        (wM) => E.sync(() => rm(wM))
      );
    };
    const comp = (
      d: string,
      m: string,
      src: string,
      ro: SArr,
      lp: SArr,
      singleThread: boolean
    ): E.Effect<void, WitnessError | GateHit> => {
      const key = pureKey(m, src);
      if (key === undefined) return compDirect(d, m, src, ro, lp, singleThread);
      const hit = pureModCache.get(key);
      if (hit !== undefined) return writeModArts(d, m, hit);
      const inflight = pureModInflight.get(key);
      if (inflight !== undefined)
        return Def.await(inflight).pipe(
          E.flatMap((arts) => writeModArts(d, m, arts))
        );
      const def = Def.makeUnsafe<
        ReadonlyArray<ModArtEntry>,
        WitnessError | GateHit
      >();
      pureModInflight.set(key, def);
      const runBuild = compDirect(d, m, src, ro, lp, singleThread).pipe(
        E.andThen(readModArts(d, m)),
        E.tap((arts) =>
          E.sync(() => {
            if (pureModCache.size >= PURE_CACHE_MAX) pureModCache.clear();
            pureModCache.set(key, arts);
          })
        ),
        E.ensuring(
          E.sync(() => {
            pureModInflight.delete(key);
          })
        )
      );
      return Def.into(runBuild, def).pipe(E.andThen(Def.await(def)), E.asVoid);
    };
    type CompTask = DagNode & {
      readonly dir: string;
      readonly mod: string;
      readonly src: string;
      readonly ro: SArr;
      readonly lp: SArr;
    };
    const shSet = new Set(pl.sh);
    const bDSet = new Set(pl.bD);
    const hDSet = new Set(pl.hD);
    const bDirtyPkgs = new Set(A.map(pl.bD, rootPkg));
    const hDirtyPkgs = new Set(A.map(pl.hD, rootPkg));
    const tasks: Array<CompTask> = [];
    for (const m of pl.sh) {
      const src = pl.bSrc(m) ?? pl.hSrc(m) ?? "";
      tasks.push({
        id: `u:${m}`,
        label: m,
        deps: A.flatMap(pl.im(src), (d) => (shSet.has(d) ? [`u:${d}`] : [])),
        dir: uD,
        mod: m,
        src,
        ro: depRo,
        lp: [uD],
      });
    }
    const pushSide = (
      tag: "b" | "h",
      d: string,
      r: SArr,
      ms: SArr,
      mSet: ReadonlySet<string>,
      f: SrcFn
    ) => {
      if (r.length === 0) {
        tasks.push({
          id: `${tag}:_PSMod`,
          label: "_PSMod",
          deps: [],
          dir: d,
          mod: "_PSMod",
          src: "",
          ro: depRo,
          lp: [d],
        });
        return;
      }
      const ro = [uD, ...depRo];
      const lp = [d, uD];
      for (const m of ms) {
        const src = f(m) ?? "";
        tasks.push({
          id: `${tag}:${m}`,
          label: m,
          deps: A.flatMap(pl.im(src), (dep) => {
            if (mSet.has(dep)) return [`${tag}:${dep}`];
            if (shSet.has(dep)) return [`u:${dep}`];
            return [];
          }),
          dir: d,
          mod: m,
          src,
          ro,
          lp,
        });
      }
    };
    pushSide("b", bD, pl.bR, pl.bD, bDSet, pl.bSrc);
    pushSide("h", hD, pl.hR, pl.hD, hDSet, pl.hSrc);
    const singleThread = rt.vitest || tasks.length > 1;
    yield* scheduleDag({
      nodes: tasks,
      run: (t) =>
        comp(t.dir, t.mod, t.src, t.ro, t.lp, singleThread).pipe(
          E.andThen(
            t.dir === uD
              ? E.gen(function* () {
                  const pkg = rootPkg(t.mod);
                  if (pl.bR.length > 0 && bDirtyPkgs.has(pkg))
                    yield* linkModArts(uD, bD, t.mod);
                  if (pl.hR.length > 0 && hDirtyPkgs.has(pkg))
                    yield* linkModArts(uD, hD, t.mod);
                })
              : E.void
          )
        ),
      onCycle: err,
    });
    const bMs = pl.bR.length === 0 ? ["_PSMod"] : pl.bR;
    const hMs = pl.hR.length === 0 ? ["_PSMod"] : pl.hR;
    const sMs = sr && sr.length > 0 ? A.join(sr, ",") : "";
    const n = randomBytes(8).toString("hex");
    const si = `${n}\n${A.join(bMs, ",")}\n${A.join(hMs, ",")}\n${sMs}\n${encodeAxioms(allowAxioms)}\n`;
    const eD = { ...rt.env, LEAN_PATH: lpOf([uD]) };
    const av = o ? ["--hashes", bD, hD] : [bD, hD];
    const out = yield* runSb({
      ctx: c,
      ca: [drv, av],
      wD: dD,
      env0: eD,
      phase: "driver",
      x: [[bD, hD, uD, ...depRo], si, 180_000],
    });
    const lns = A.filter(Str.split("\n")(out), Str.startsWith(`PSW:${n}:`));
    if (lns.length !== 1) return yield* err("Invalid witness output");
    const dec = S.decodeEffect(S.fromJsonString(Raw));
    const raw = Str.slice(5 + n.length)(lns[0] ?? "");
    return yield* dec(raw).pipe(E.mapError((e) => err(String(e))));
  }).pipe(E.ensuring(E.sync(() => (st ? rm(st) : undefined))));
};
