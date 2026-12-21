import * as fs from "node:fs";
import path, { join as j } from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { sha256Digest, WellFormedString as W } from "../contract/index.ts";
import {
  type CrateDiagnostic,
  makeCrateDiagnostic,
} from "./rust-diagnostics.ts";
import { resolveInsideWorkspace as inWs } from "./rust-guard.ts";

export type SArr = ReadonlyArray<string>;
export type RecS = Record<string, string>;
export type OptS = string | undefined;
export type OptN = number | undefined;
type PDep = { readonly name: string; readonly relPath: string };

const { fail: f, isFailure: bad, succeed: ok } = Result;
export const ls = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });

const PK =
  /^(?:name|version|edition|publish|description|license|license-file|authors|rust-version|resolver|repository|homepage|documentation|readme|keywords|categories)$/u;
export const CRE = /^[a-z][a-z0-9_-]{0,63}$/u;
const PRE = /^=\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$/u;
export const Id = W.check(T.isPattern(CRE));
const Pin = W.check(T.isPattern(PRE));

export const noB = (v: string) => !S.includes("\\")(v) && !path.isAbsolute(v);
export const noUp = (v: string) => noB(v) && !A.contains(S.split("/")(v), "..");

export const AllowedNoStdDep = T.Struct({ name: Id, exactVersion: Pin });
export type AllowedNoStdDep = typeof AllowedNoStdDep.Type;

export const normC = (s: string) => S.replace(/-/gu, "_")(s);
export const dup = (xs: SArr) => new Set(xs).size !== xs.length;
export const normR = (p: string) =>
  S.replace(/\/+$/u, "")(path.posix.normalize(p));
export const relP = (i: { readonly from: string; readonly to: string }) =>
  normR(path.relative(i.from, i.to));
export const byK = <K extends string>(k: K) =>
  Order.mapInput(Order.String, (x: Readonly<Record<K, string>>) => x[k]);
export const hashL = (xs: SArr) => sha256Digest(A.join(xs, ""));
export const findCh = (i: {
  readonly src: string;
  readonly ch: string;
  readonly start: number;
}) => {
  for (let k = i.start; k < i.src.length; k += 1)
    if (i.src[k] === i.ch) return k;
  return -1;
};

type TomlRec = Record<string, unknown>;
export type TT = {
  readonly s: Record<string, TomlRec>;
  readonly d: Record<string, RecS>;
};
type OB = boolean | undefined;
type TO = {
  readonly ws?: OB;
  readonly mixed?: OB;
  readonly dev?: OB;
  readonly lazy?: OB;
};

export const isTomlObj = (v: unknown): v is TomlRec =>
  typeof v === "object" && v !== null && !A.isArray(v) && !(v instanceof Date);
export const isStrArr = (v: unknown): v is SArr =>
  A.isArray(v) && A.every(v, (x) => typeof x === "string");
const isWsInherit = (v: unknown): boolean =>
  isTomlObj(v) && R.keys(v).length === 1 && v["workspace"] === true;

const parseTomlDoc = (toml: string): TomlRec | undefined => {
  if (/"""|'''/u.test(toml)) return undefined;
  const parsed = Result.try(() => Toml.parse(toml));
  return bad(parsed) ? undefined : parsed.success;
};

const pDepObj = (v: unknown, ws: boolean): RecS | undefined => {
  if (typeof v === "string") return PRE.test(v) ? { version: v } : undefined;
  if (!isTomlObj(v)) return undefined;
  const t: RecS = {};
  for (const [k, raw] of R.toEntries(v)) {
    if (k === "version" || k === "path") {
      if (typeof raw !== "string") return undefined;
      t[k] = raw;
    } else if (k === "workspace" && raw === true) t[k] = "true";
    else if (k === "default-features" && raw === false) t[k] = "false";
    else return undefined;
  }
  const vp = "version" in t || "path" in t;
  return ("workspace" in t ? !ws && !vp : vp) ? t : undefined;
};

const collectDeps = (
  raw: unknown,
  ws: boolean,
  lazy: boolean,
  out: Record<string, RecS>
): OptS => {
  if (!isTomlObj(raw)) return "Toml";
  for (const [k, v] of R.toEntries(raw)) {
    const lz = lazy && ws ? { "": "" } : undefined;
    const r = pDepObj(v, ws) ?? lz;
    if (!r || k in out) return k;
    out[k] = r;
  }
  return undefined;
};

const badTargetKey = (raw: unknown): OptS => {
  if (!isTomlObj(raw)) return "Toml";
  for (const [t, tv] of R.toEntries(raw)) {
    if (isTomlObj(tv)) {
      const sub = R.keys(tv)[0];
      if (sub !== undefined) return `target.${t}.${sub}`;
    }
    return `target.${t}`;
  }
  return "target";
};

const badPatchKey = (raw: unknown): string => {
  if (isTomlObj(raw)) {
    const sub = R.keys(raw)[0];
    if (sub !== undefined) return `patch.${sub}`;
  }
  return "patch";
};

const validateProfile = (raw: unknown): raw is TomlRec => {
  if (!isTomlObj(raw)) return false;
  for (const prof of R.values(raw)) {
    if (!isTomlObj(prof)) return false;
    for (const [k, v] of R.toEntries(prof)) {
      if (k === "build-override") {
        if (!isTomlObj(v)) return false;
      } else if (k === "package") {
        if (!isTomlObj(v)) return false;
        for (const pv of R.values(v)) if (!isTomlObj(pv)) return false;
      }
    }
  }
  return true;
};

const validateLints = (raw: unknown): raw is TomlRec => {
  if (!isTomlObj(raw)) return false;
  for (const [k, v] of R.toEntries(raw)) {
    if (k === "rust" || k === "clippy") {
      if (!isTomlObj(v)) return false;
    } else if (isTomlObj(v)) return false;
  }
  return true;
};

export const pToml = (i: {
  readonly toml: string;
  readonly opts?: TO;
}): TT | string => {
  const o = i.opts ?? {};
  const doc = parseTomlDoc(i.toml);
  if (doc === undefined) return "Toml";
  const [s, d]: [Record<string, TomlRec>, Record<string, RecS>] = [{}, {}];
  const ws = o.ws === true;
  const mixed = o.mixed === true;
  const devOk = (o.dev === true || o.lazy === true) && (!ws || mixed);
  const allowCrate = !ws || mixed;
  const allowWs = ws || mixed;
  for (const [k, v] of R.toEntries(doc)) {
    if (k === "package" || k === "lib" || k === "features") {
      if (!allowCrate) return k;
      if (!isTomlObj(v)) return "Toml";
      s[k] = v;
    } else if (k === "dependencies") {
      if (!allowCrate) return k;
      if (ws) {
        if (!isTomlObj(v)) return "Toml";
        s["dependencies"] = v;
      } else {
        const err = collectDeps(v, false, false, d);
        if (err !== undefined) return err;
      }
    } else if (k === "dev-dependencies") {
      if (!devOk) return k;
    } else if (k === "test" || k === "example") {
      if (!devOk || !A.isArray(v)) return k;
    } else if (k === "lints") {
      if (!validateLints(v)) return "Toml";
      s["lints"] = v;
    } else if (k === "profile") {
      if (!validateProfile(v)) return "Toml";
      s["profile"] = v;
    } else if (k === "workspace") {
      if (!allowWs) return k;
      if (!isTomlObj(v)) return "Toml";
      const wScalar: TomlRec = {};
      for (const [wk, wv] of R.toEntries(v)) {
        if (wk === "package") {
          if (!isTomlObj(wv)) return "Toml";
          s["workspace.package"] = wv;
        } else if (wk === "dependencies") {
          if (ws) {
            const err = collectDeps(wv, true, o.lazy === true, d);
            if (err !== undefined) return err;
          } else {
            if (!isTomlObj(wv)) return "Toml";
            s["workspace.dependencies"] = wv;
          }
        } else if (wk === "lints") {
          if (!validateLints(wv)) return "Toml";
          s["workspace.lints"] = wv;
        } else if (isTomlObj(wv)) return `workspace.${wk}`;
        else wScalar[wk] = wv;
      }
      s["workspace"] = wScalar;
    } else if (k === "patch") return badPatchKey(v);
    else if (k === "target") return badTargetKey(v) ?? k;
    else return k;
  }
  return { s, d };
};

const badK = (o: TomlRec, re: RegExp) => A.some(R.keys(o), (k) => !re.test(k));
const pkgE = (p: TomlRec, wp: TomlRec | undefined): OptS => {
  for (const [k, v] of R.toEntries(p)) {
    const inh = isWsInherit(v);
    if (!PK.test(k)) return undefined;
    if (inh) {
      if (k === "name" || wp?.[k] === undefined) return undefined;
    } else if (isTomlObj(v)) return undefined;
  }
  const ed = p["edition"];
  const val = isWsInherit(ed) ? wp?.["edition"] : ed;
  return typeof val === "string" ? val : undefined;
};

interface CargoTomlRules {
  readonly expectedCrateName: string;
  readonly expectedEdition: "2021" | "2024";
  readonly allowedPathDeps: ReadonlyArray<PDep>;
  readonly allowedWorkspacePathDeps?: ReadonlyArray<PDep>;
  readonly allowedExternalDeps: ReadonlyArray<AllowedNoStdDep>;
  readonly allowedFeatures?: SArr | undefined;
}

export const validateParsedCargoToml = (input: {
  readonly crateToml: TT;
  readonly workspaceToml: TT | null;
  readonly rules: CargoTomlRules;
}): Result.Result<{ readonly deps: SArr }, string> => {
  const { crateToml: c, workspaceToml: w, rules: i } = input;
  const { allowedExternalDeps: ae, allowedPathDeps: ap } = i;
  const [p, lb, ft] = [c.s["package"], c.s["lib"], c.s["features"] ?? {}];
  if (!p || p["name"] !== i.expectedCrateName) return f("Pkg");
  const ed = pkgE(p, w?.s["workspace.package"]);
  if (ed !== i.expectedEdition) return f("Pkg");
  for (const [fk, fv] of R.toEntries(ft)) {
    const okF = A.some(i.allowedFeatures ?? [], (x) => x === fk);
    if (!okF || !isStrArr(fv) || A.some(fv, (x) => !R.has(ft, x))) return f(fk);
  }
  const rawCt = lb?.["crate-type"];
  let ct: SArr | undefined;
  if (rawCt === undefined) ct = ["lib"];
  else if (isStrArr(rawCt)) ct = rawCt;
  const badC = !ct || ct.length === 0 || A.some(ct, (x) => !/^r?lib$/u.test(x));
  if (lb && (badC || badK(lb, /^(?:name|crate-type|doctest|test)$/u)))
    return f("Lib");
  const out: Array<string> = [];
  for (const [n, raw] of R.toEntries(c.d)) {
    const fw = raw["workspace"] === "true";
    const sp = fw ? w?.d[n] : raw;
    if (!sp || "" in sp || n === "std") return f(n);
    if ("path" in sp) {
      const rp = sp["path"] ?? "";
      const ps = fw ? (i.allowedWorkspacePathDeps ?? []) : ap;
      const nr = normR(rp);
      const esc = !rp || !noB(rp) || (fw && S.startsWith("..")(nr));
      if (esc || !A.some(ps, (d) => d.name === n && normR(d.relPath) === nr))
        return f(n);
    }
    if ("version" in sp || !("path" in sp)) {
      const v = sp["version"] ?? "";
      const okE = (d: AllowedNoStdDep) => d.name === n && d.exactVersion === v;
      if (!PRE.test(v) || !A.some(ae, okE)) return f(n);
    }
    out.push(normC(n));
  }
  return ok({ deps: A.sort(A.dedupe(out), Order.String) });
};

export const validateCrateCargoToml = (
  i: CargoTomlRules & {
    readonly toml: string;
    readonly workspaceToml?: string;
    readonly mixedWorkspace?: boolean;
    readonly mixedCrate?: boolean;
    readonly allowDevSections?: boolean | undefined;
    readonly lazyWorkspace?: boolean | undefined;
  }
): Result.Result<{ readonly deps: SArr }, string> => {
  const { workspaceToml: wt, allowDevSections: dev, lazyWorkspace: lazy } = i;
  const c = pToml({ toml: i.toml, opts: { mixed: i.mixedCrate, dev } });
  const w =
    wt !== undefined
      ? pToml({
          toml: wt,
          opts: { ws: true, mixed: i.mixedWorkspace, dev, lazy },
        })
      : null;
  if (typeof c === "string") return f(c);
  if (typeof w === "string") return f(w);
  return validateParsedCargoToml({ crateToml: c, workspaceToml: w, rules: i });
};

export const noSym = (i: { readonly root: string; readonly rel: string }) => {
  if (S.includes("\\")(i.rel)) return false;
  let c = i.root;
  for (const s of S.split("/")(i.rel))
    if (s && s !== "." && ls((c = j(c, s)))?.isSymbolicLink()) return false;
  return true;
};

export const ns = (i: { readonly root: string; readonly target: string }) =>
  noSym({ root: i.root, rel: path.relative(i.root, i.target) });

const RDF =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readS = (i: {
  readonly root: string;
  readonly path: string;
  readonly maxBytes?: number;
}): OptS => {
  const m = i.maxBytes ?? 262_144;
  if (!ns({ root: i.root, target: i.path })) return undefined;
  let fd: number | undefined;
  try {
    fd = fs.openSync(i.path, RDF);
    const s = fs.fstatSync(fd);
    return s.isFile() && s.size <= m ? fs.readFileSync(fd, "utf8") : undefined;
  } catch {
    return undefined;
  } finally {
    if (fd !== undefined) fs.closeSync(fd);
  }
};

const MAXC = 256;
const localDep = (root: string, base: string, rp: OptS): OptS => {
  if (!rp || !noB(rp) || S.includes("\0")(rp)) return undefined;
  let c = base;
  for (const s of S.split("/")(rp)) {
    if (s === "" || s === ".") continue;
    c = s === ".." ? path.dirname(c) : j(c, s);
    const r = path.relative(root, c);
    const up = r === ".." || S.startsWith(`..${path.sep}`)(r);
    if (up || path.isAbsolute(r)) return undefined;
    if (s !== ".." && ls(c)?.isSymbolicLink()) return undefined;
  }
  return relP({ from: root, to: c });
};

export const subsetWs = (i: {
  readonly wsToml: OptS | null;
  readonly dev: boolean;
}) =>
  typeof i.wsToml === "string"
    ? pToml({
        toml: i.wsToml,
        opts: { ws: true, mixed: true, dev: i.dev, lazy: true },
      })
    : undefined;

export const wsDeps = (wp: TT | string | undefined): Record<string, RecS> =>
  typeof wp === "object" ? wp.d : {};

export const pathDeps = (i: {
  readonly root: string;
  readonly dir: string;
  readonly pd: TT | string | undefined;
  readonly wd: Record<string, RecS>;
}): Result.Result<SArr, string> => {
  const out: Array<string> = [];
  if (typeof i.pd !== "object") return ok(out);
  for (const [n, raw] of R.toEntries(i.pd.d)) {
    const fw = raw["workspace"] === "true";
    const sp = fw ? i.wd[n] : raw;
    if (sp === undefined || !("path" in sp)) continue;
    const hit = localDep(i.root, fw ? i.root : i.dir, sp["path"]);
    if (hit === undefined) return f(n);
    out.push(hit);
  }
  return ok(out);
};

export const grow = (i: {
  readonly queue: Array<string>;
  readonly queued: Set<string>;
  readonly hits: SArr;
}): OptS => {
  for (const h of i.hits) {
    if (i.queued.has(h)) continue;
    if (i.queue.length >= MAXC) return "Workspace";
    i.queued.add(h);
    i.queue.push(h);
  }
  return undefined;
};

export const resolveLocalPathDepClosure = (i: {
  readonly workspaceRoot: string;
  readonly crateRoot: string;
  readonly excludeCfgTest?: boolean | undefined;
}): Result.Result<SArr, string> => {
  const real = Result.try(() => fs.realpathSync(i.workspaceRoot));
  if (bad(real)) return f("Workspace");
  const [root, dev] = [real.success, i.excludeCfgTest === true];
  const wd = wsDeps(
    subsetWs({
      wsToml: readS({ root, path: j(root, "Cargo.toml"), maxBytes: 1_048_576 }),
      dev,
    })
  );
  const q = [normR(i.crateRoot)];
  const qd = new Set(q);
  for (const rel of q) {
    const safe = noB(rel) && noSym({ root, rel });
    const at = rel === "." ? root : inWs({ root, relPath: rel });
    const dir = safe ? at : undefined;
    const toml =
      dir === undefined
        ? undefined
        : readS({ root, path: j(dir, "Cargo.toml") });
    if (dir === undefined || toml === undefined) return f(rel);
    const mixed = dir === root;
    const hits = pathDeps({
      root,
      dir,
      pd: pToml({ toml, opts: { dev, mixed } }),
      wd,
    });
    if (bad(hits)) return hits;
    const e = grow({ queue: q, queued: qd, hits: hits.success });
    if (e !== undefined) return f(e);
  }
  return ok(A.sort(q, Order.String));
};

export interface CrateValidationFailure {
  readonly legacyReason: string;
  readonly diagnostic: CrateDiagnostic;
}

export const vf = (i: {
  readonly legacyReason: string;
  readonly diagnostic: CrateDiagnostic;
}): Result.Result<never, CrateValidationFailure> => f(i);

export const crateRelJoin = (i: {
  readonly base: string;
  readonly tail: string;
}) => (i.base === "." ? i.tail : `${i.base}/${i.tail}`);

export const cargoFailureDiag = (i: {
  readonly err: string;
  readonly tomlPath: string;
  readonly parsed: TT | undefined;
}): CrateDiagnostic => {
  const { err, tomlPath, parsed } = i;
  if (err === "Pkg")
    return makeCrateDiagnostic({
      code: "CRATE_INVALID_CARGO_TOML",
      severity: "error",
      category: "manifest",
      path: tomlPath,
      fieldPath: "package",
      message: `Invalid [package] metadata or mismatched crate name/edition in ${tomlPath}`,
      hint: "Ensure [package] name and edition match the manifest and avoid inheriting package.name from workspace.",
    });
  if (err === "Lib")
    return makeCrateDiagnostic({
      code: "CRATE_INVALID_CARGO_TOML",
      severity: "error",
      category: "manifest",
      path: tomlPath,
      fieldPath: "lib",
      message: `Disallowed [lib] configuration in ${tomlPath}`,
      hint: "Restrict [lib] crate-type to lib/rlib and avoid proc-macro or custom path overrides.",
    });
  if (err === "Toml")
    return makeCrateDiagnostic({
      code: "CRATE_INVALID_CARGO_TOML",
      severity: "error",
      category: "manifest",
      path: tomlPath,
      message: `Malformed Cargo.toml syntax in ${tomlPath}`,
      hint: "Use single-line strings and valid TOML table headers in Cargo.toml.",
    });
  if (
    err === "bin" ||
    err === "dev-dependencies" ||
    err === "build-dependencies" ||
    err === "replace" ||
    S.startsWith("patch.")(err) ||
    S.startsWith("target.")(err)
  )
    return makeCrateDiagnostic({
      code:
        err === "bin" ? "CRATE_DISALLOWED_ENTRY" : "CRATE_INVALID_CARGO_TOML",
      severity: "error",
      category: "manifest",
      path: tomlPath,
      symbol: err,
      message: `Disallowed Cargo.toml section [${err}] in ${tomlPath}`,
      hint:
        err === "dev-dependencies"
          ? "Enable excludeCfgTest to ignore [dev-dependencies], or remove dev-only entries."
          : "Remove disallowed binary, patch, replace, target, or build-dependency sections from verified crates.",
    });
  if (parsed !== undefined && R.has(parsed.s["features"] ?? {}, err))
    return makeCrateDiagnostic({
      code: "CRATE_FEATURE_REJECTED",
      severity: "error",
      category: "manifest",
      path: tomlPath,
      symbol: err,
      message: `Unlisted or invalid Cargo feature "${err}" in ${tomlPath}`,
      hint: "Allowlist the feature in allowedFeatures and avoid enabling external dependency features.",
    });
  return makeCrateDiagnostic({
    code: "CRATE_DEPENDENCY_REJECTED",
    severity: "error",
    category: "manifest",
    path: tomlPath,
    symbol: err,
    message: `Disallowed or unpinned Cargo dependency "${err}" in ${tomlPath}`,
    hint: "Pin external no_std dependencies with exact =X.Y.Z versions in allowedNoStdDeps or keep path deps within retained workspace members.",
  });
};

export const cargoTomlString = (i: {
  readonly toml: string;
  readonly section: string;
  readonly key: string;
}): OptS => {
  const parsed = Result.try(() => Toml.parse(i.toml));
  if (bad(parsed)) return undefined;
  let cur: unknown = parsed.success;
  for (const seg of S.split(".")(i.section)) {
    if (!isTomlObj(cur)) return undefined;
    cur = cur[seg];
  }
  if (!isTomlObj(cur)) return undefined;
  const v = cur[i.key];
  return typeof v === "string" ? v : undefined;
};
