import { createHash, randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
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
  Raw,
  rm,
  type SArr,
  type SbX,
  type SrcFn,
  sync,
  type WitnessError,
  wr,
} from "./core.ts";
import { type DagNode, scheduleDag } from "./dx.ts";
import {
  type AmbPlan,
  buildPlan,
  findAmb,
  type FindAmbInput,
  modRel,
} from "./plan-graph.ts";
import { type Ctx, resolveDeps, runSb } from "./runtime.ts";

export { type AmbPlan, buildPlan, findAmb, type FindAmbInput };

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
const decodeRaw = S.decodeEffect(S.fromJsonString(Raw));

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
      singleThread: boolean,
      key: string | undefined
    ): E.Effect<void, WitnessError | GateHit> => {
      if (key === undefined) return compDirect(d, m, src, ro, lp, singleThread);
      const hit = pureModCache.get(key);
      if (hit !== undefined) return writeModArts(d, m, hit);
      const inflight = pureModInflight.get(key);
      if (inflight !== undefined)
        return Def.await(inflight).pipe(
          E.flatMap((arts) => writeModArts(d, m, arts)),
          E.catchTag("GateHit", () =>
            compDirect(d, m, src, ro, lp, singleThread)
          )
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
    const taskById = new Map(A.map(tasks, (t) => [t.id, t] as const));
    const keyOf = new Map<string, string | undefined>();
    const visiting = new Set<string>();
    const depTaskId = (dir: string, dep: string): string | undefined => {
      if (dir === uD) return shSet.has(dep) ? `u:${dep}` : undefined;
      if (dir === bD) {
        if (bDSet.has(dep)) return `b:${dep}`;
        return shSet.has(dep) ? `u:${dep}` : undefined;
      }
      if (hDSet.has(dep)) return `h:${dep}`;
      return shSet.has(dep) ? `u:${dep}` : undefined;
    };
    const resolvePureKey = (id: string): string | undefined => {
      if (keyOf.has(id)) return keyOf.get(id);
      if (visiting.has(id)) return undefined;
      const t = taskById.get(id);
      if (
        t === undefined ||
        c[3] !== undefined ||
        depRo.length > 0 ||
        !PURE_MOD_NAME_RE.test(t.mod) ||
        IMPURE_SRC_RE.test(t.src)
      ) {
        keyOf.set(id, undefined);
        return undefined;
      }
      visiting.add(id);
      const depParts: Array<string> = [];
      let allPure = true;
      for (const dep of pl.im(t.src)) {
        const depId = depTaskId(t.dir, dep);
        const depKey = depId === undefined ? undefined : resolvePureKey(depId);
        if (depKey === undefined) {
          allPure = false;
          break;
        }
        depParts.push(`${dep}=${depKey}`);
      }
      visiting.delete(id);
      if (!allPure) {
        keyOf.set(id, undefined);
        return undefined;
      }
      const h = createHash("sha256");
      for (const part of [rt.sr, drv, ...opts, t.mod, t.src, ...depParts]) {
        h.update(String(part.length));
        h.update("\0");
        h.update(part);
        h.update("\0");
      }
      const key = h.digest("hex");
      keyOf.set(id, key);
      return key;
    };
    const singleThread = rt.vitest || tasks.length > 1;
    yield* scheduleDag({
      nodes: tasks,
      run: (t) =>
        comp(
          t.dir,
          t.mod,
          t.src,
          t.ro,
          t.lp,
          singleThread,
          resolvePureKey(t.id)
        ).pipe(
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
    const raw = Str.slice(5 + n.length)(lns[0] ?? "");
    return yield* decodeRaw(raw).pipe(E.mapError((e) => err(String(e))));
  }).pipe(E.ensuring(E.sync(() => (st ? rm(st) : undefined))));
};
