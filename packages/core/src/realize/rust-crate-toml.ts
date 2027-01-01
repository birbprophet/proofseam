import * as fs from "node:fs";
import path, { join as j } from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import {
  type AllowedCrateType,
  type AllowedNoStdDep,
  ExactCrateVersion,
  RustCrateIdent,
  sha256Digest,
} from "../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import { lst, OPEN_FLAGS, within } from "./proc.ts";
import { codeDiag, type CrateDiagnostic } from "./rust-diagnostics.ts";
import { resolveInsideWorkspace as inWs } from "./rust-guard.ts";

export type SArr = ReadonlyArray<string>;
export type RecS = Record<string, string>;
export type OptS = string | undefined;
export type OptN = number | undefined;
type PDep = {
  readonly name: string;
  readonly relPath: string;
  readonly features: SArr;
};
type TomlVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | Date
  | ReadonlyArray<TomlVal>
  | { readonly [key: string]: TomlVal };
type TomlRec = Record<string, TomlVal>;
export type TT = {
  readonly s: Record<string, TomlRec>;
  readonly d: Record<string, RecS>;
  readonly dev: Record<string, RecS>;
};
type TO = {
  readonly ws?: boolean | undefined;
  readonly mixed?: boolean | undefined;
  readonly dev?: boolean | undefined;
  readonly lazy?: boolean | undefined;
};

const { fail: f, isFailure: bad, succeed: ok } = Res;
const PK =
  /^(?:name|version|edition|publish|description|license|license-file|authors|rust-version|resolver|repository|homepage|documentation|readme|keywords|categories)$/u;
const isCrateIdent = T.is(RustCrateIdent);
const isExactVersion = T.is(ExactCrateVersion);

export const noB = (v: string) => !S.includes("\\")(v) && !path.isAbsolute(v);
export const noUp = (v: string) => noB(v) && !A.contains(S.split("/")(v), "..");
export const normC = (s: string) => S.replace(/-/gu, "_")(s);
export const dup = (xs: SArr) => new Set(xs).size !== xs.length;
export const normR = (p: string) =>
  S.replace(/\/+$/u, "")(path.posix.normalize(p));
const relP = (from: string, to: string) => normR(path.relative(from, to));
export const hashL = (xs: SArr) => sha256Digest(A.join(xs, ""));
const findCh = (src: string, ch: string, start: number) => {
  for (let i = start; i < src.length; i++) if (src[i] === ch) return i;
  return -1;
};
const crateRelJoin = (base: string, tail: string) =>
  base === "." ? tail : `${base}/${tail}`;
export const isTomlObj = (v: unknown): v is TomlRec =>
  typeof v === "object" && v !== null && !A.isArray(v) && !(v instanceof Date);
export const isStrArr = (v: unknown): v is SArr =>
  A.isArray(v) && A.every(v, (x) => typeof x === "string");
const isWsInh = (v: unknown) =>
  isTomlObj(v) && R.keys(v).length === 1 && v["workspace"] === true;

const depFeatures = (t: RecS): SArr =>
  A.filter(S.split(",")(t["features"] ?? ""), (x) => x !== "");

const pDepObj = (v: unknown, ws: boolean): RecS | undefined => {
  if (typeof v === "string")
    return isExactVersion(v) ? { version: v } : undefined;
  if (!isTomlObj(v)) return undefined;
  const t: RecS = {};
  for (const [k, raw] of R.toEntries(v)) {
    if ((k === "version" || k === "path") && typeof raw === "string")
      t[k] = raw;
    else if (k === "features" && isStrArr(raw) && A.every(raw, isCrateIdent))
      t[k] = A.join(A.dedupe(raw), ",");
    else if (
      (k === "workspace" && raw === true) ||
      (k === "default-features" && raw === false)
    )
      t[k] = String(raw);
    else return undefined;
  }
  const vp = "version" in t || "path" in t;
  const valid = "workspace" in t ? !ws && !vp : vp;
  return valid ? t : undefined;
};

const collectDeps = (
  raw: unknown,
  ws: boolean,
  lazy: boolean,
  out: Record<string, RecS>
): OptS => {
  if (!isTomlObj(raw)) return "Toml";
  for (const [k, v] of R.toEntries(raw)) {
    const r = pDepObj(v, ws) ?? (lazy && ws ? { "": "" } : undefined);
    if (!r || k in out) return k;
    out[k] = r;
  }
  return undefined;
};

const depEntries = (t: TT) => [
  ...A.map(R.toEntries(t.d), ([n, dep]) => [n, dep, false] as const),
  ...A.map(R.toEntries(t.dev), ([n, dep]) => [n, dep, true] as const),
];

const okProf = (raw: unknown): raw is TomlRec =>
  isTomlObj(raw) &&
  A.every(
    R.values(raw),
    (p) =>
      isTomlObj(p) &&
      A.every(R.toEntries(p), ([k, v]) => {
        if (k === "build-override") return isTomlObj(v);
        return (
          k !== "package" || (isTomlObj(v) && A.every(R.values(v), isTomlObj))
        );
      })
  );

const okLints = (raw: unknown): raw is TomlRec =>
  isTomlObj(raw) &&
  A.every(R.toEntries(raw), ([k, v]) =>
    k === "rust" || k === "clippy" ? isTomlObj(v) : !isTomlObj(v)
  );

const badKey = (label: string, raw: unknown, deep: boolean): string => {
  if (!isTomlObj(raw)) return deep ? "Toml" : label;
  const sub = R.keys(raw)[0];
  if (sub === undefined) return label;
  const sub2 = deep && isTomlObj(raw[sub]) ? R.keys(raw[sub])[0] : undefined;
  return sub2 === undefined ? `${label}.${sub}` : `${label}.${sub}.${sub2}`;
};

const pToml = (toml: string, o: TO = {}): TT | string => {
  if (/"""|'''/u.test(toml)) return "Toml";
  const parsed = Res.try(() => Toml.parse(toml));
  if (bad(parsed)) return "Toml";
  const s = new Map<string, TomlRec>();
  const d: Record<string, RecS> = {};
  const dev: Record<string, RecS> = {};
  const [ws, mix] = [o.ws === true, o.mixed === true];
  const devOk = (o.dev === true || o.lazy === true) && (!ws || mix);
  for (const [k, v] of R.toEntries(parsed.success)) {
    if (k === "package" || k === "lib" || k === "features") {
      if (ws && !mix) return k;
      if (!isTomlObj(v)) return "Toml";
      s.set(k, v);
    } else if (k === "dependencies") {
      if (ws && !mix) return k;
      if (ws) {
        if (!isTomlObj(v)) return "Toml";
        s.set(k, v);
      } else {
        const e = collectDeps(v, false, false, d);
        if (e !== undefined) return e;
      }
    } else if (k === "dev-dependencies") {
      if (!devOk) return k;
      const e = ws ? undefined : collectDeps(v, false, false, dev);
      if (e !== undefined) return e;
    } else if (k === "test" || k === "example") {
      if (!devOk || !A.isArray(v)) return k;
    } else if (k === "lints") {
      if (!okLints(v)) return "Toml";
      s.set(k, v);
    } else if (k === "profile") {
      if (!okProf(v)) return "Toml";
      s.set(k, v);
    } else if (k === "workspace") {
      if (!ws && !mix) return k;
      if (!isTomlObj(v)) return "Toml";
      const wSc = new Map<string, TomlVal>();
      for (const [wk, wv] of R.toEntries(v)) {
        if (wk === "package" || (wk === "dependencies" && !ws)) {
          if (!isTomlObj(wv)) return "Toml";
          s.set(`workspace.${wk}`, wv);
        } else if (wk === "dependencies") {
          const e = collectDeps(wv, true, o.lazy === true, d);
          if (e !== undefined) return e;
        } else if (wk === "lints") {
          if (!okLints(wv)) return "Toml";
          s.set(`workspace.${wk}`, wv);
        } else if (isTomlObj(wv)) return `workspace.${wk}`;
        else wSc.set(wk, wv);
      }
      s.set(k, R.fromEntries(wSc));
    } else if (k === "patch" || k === "target")
      return badKey(k, v, k === "target");
    else return k;
  }
  return { s: R.fromEntries(s), d, dev };
};

const pkgEd = (p: TomlRec, wp: TomlRec | undefined): OptS => {
  for (const [k, v] of R.toEntries(p)) {
    if (!PK.test(k)) return undefined;
    if (isWsInh(v) ? k === "name" || wp?.[k] === undefined : isTomlObj(v))
      return undefined;
  }
  const val = isWsInh(p["edition"]) ? wp?.["edition"] : p["edition"];
  return typeof val === "string" ? val : undefined;
};

interface ProductionDeps {
  readonly deps: SArr;
  readonly devOnly: SArr;
}

interface CargoTomlRules {
  readonly expectedCrateName: string;
  readonly expectedEdition: "2021" | "2024";
  readonly allowedPathDeps: ReadonlyArray<PDep>;
  readonly allowedWorkspacePathDeps?: ReadonlyArray<PDep>;
  readonly allowedExternalDeps: ReadonlyArray<AllowedNoStdDep>;
  readonly allowedFeatures?: SArr | undefined;
  readonly allowedCrateTypes?: ReadonlyArray<AllowedCrateType> | undefined;
}

const okCrateTypes = (
  ct: SArr | undefined,
  allowed: ReadonlyArray<AllowedCrateType>
): boolean =>
  ct !== undefined &&
  A.some(ct, (x) => /^r?lib$/u.test(x)) &&
  A.every(
    ct,
    (x) => /^r?lib$/u.test(x) || A.some(allowed, (allow) => allow === x)
  );

const validateParsedCargoToml = (
  c: TT,
  w: TT | null,
  i: CargoTomlRules
): Res.Result<ProductionDeps, string> => {
  const [p, lb, ft] = [c.s["package"], c.s["lib"], c.s["features"] ?? {}];
  if (
    !p ||
    p["name"] !== i.expectedCrateName ||
    pkgEd(p, w?.s["workspace.package"]) !== i.expectedEdition
  )
    return f("Pkg");
  for (const [fk, fv] of R.toEntries(ft))
    if (
      !A.contains(i.allowedFeatures ?? [], fk) ||
      !isStrArr(fv) ||
      A.some(fv, (x) => !R.has(ft, x))
    )
      return f(fk);
  const rawCt = lb?.["crate-type"];
  let ct: SArr | undefined;
  if (rawCt === undefined) ct = ["lib"];
  else if (isStrArr(rawCt)) ct = rawCt;
  if (
    lb &&
    (!okCrateTypes(ct, i.allowedCrateTypes ?? []) ||
      A.some(R.keys(lb), (k) => !/^(?:name|crate-type|doctest|test)$/u.test(k)))
  )
    return f("Lib");
  const out: Array<string> = [];
  const dev: Array<string> = [];
  for (const [n, raw, isDev] of depEntries(c)) {
    const fw = raw["workspace"] === "true";
    const sp = fw ? w?.d[n] : raw;
    if (!sp || "" in sp || n === "std") return f(n);
    const wanted = A.dedupe([...depFeatures(sp), ...depFeatures(raw)]);
    if (wanted.length > 0 && !("path" in sp)) return f(n);
    if ("path" in sp) {
      const rp = sp["path"] ?? "";
      const ps = fw ? (i.allowedWorkspacePathDeps ?? []) : i.allowedPathDeps;
      const nr = normR(rp);
      if (
        !rp ||
        !noB(rp) ||
        (fw && S.startsWith("..")(nr)) ||
        !A.some(ps, (d) => d.name === n && normR(d.relPath) === nr)
      )
        return f(n);
      const declared = A.flatMap(ps, (d) => (d.name === n ? d.features : []));
      const refused = A.findFirst(
        wanted,
        (x) =>
          !A.contains(i.allowedFeatures ?? [], x) || !A.contains(declared, x)
      );
      if (refused._tag === "Some") return f(`${n}/${refused.value}`);
    }
    if ("version" in sp || !("path" in sp)) {
      const v = sp["version"] ?? "";
      if (
        !isExactVersion(v) ||
        !A.some(
          i.allowedExternalDeps,
          (d) => d.name === n && d.exactVersion === v
        )
      )
        return f(n);
    }
    if (
      !("path" in sp) &&
      sp["default-features"] !== "false" &&
      !A.contains(i.allowedFeatures ?? [], `${n}/default`)
    )
      return f(`${n}/default`);
    (isDev ? dev : out).push(normC(n));
  }
  return ok({
    deps: A.sort(A.dedupe(out), Order.String),
    devOnly: A.filter(A.dedupe(dev), (n) => !A.contains(out, n)),
  });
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
): Res.Result<ProductionDeps, string> => {
  const c = pToml(i.toml, { mixed: i.mixedCrate, dev: i.allowDevSections });
  const w =
    i.workspaceToml === undefined
      ? null
      : pToml(i.workspaceToml, {
          ws: true,
          mixed: i.mixedWorkspace,
          dev: i.allowDevSections,
          lazy: i.lazyWorkspace,
        });
  if (typeof c === "string") return f(c);
  return typeof w === "string" ? f(w) : validateParsedCargoToml(c, w, i);
};

const noSym = (root: string, rel: string) => {
  if (S.includes("\\")(rel)) return false;
  let c = root;
  for (const s of S.split("/")(rel))
    if (s && s !== "." && lst((c = j(c, s)))?.isSymbolicLink()) return false;
  return true;
};
const ns = (root: string, target: string) =>
  noSym(root, path.relative(root, target));
const readS = (root: string, p: string, maxBytes = 262_144): OptS => {
  if (!ns(root, p)) return undefined;
  let fd: number | undefined;
  try {
    fd = fs.openSync(p, OPEN_FLAGS);
    const s = fs.fstatSync(fd);
    return s.isFile() && s.size <= maxBytes ? readUtf8Strict(fd) : undefined;
  } catch {
    return undefined;
  } finally {
    if (fd !== undefined) fs.closeSync(fd);
  }
};

const localDep = (root: string, base: string, rp: OptS): OptS => {
  if (!rp || !noB(rp) || S.includes("\0")(rp)) return undefined;
  let c = base;
  for (const s of S.split("/")(rp)) {
    if (s === "" || s === ".") continue;
    c = s === ".." ? path.dirname(c) : j(c, s);
    if (!within(root, c) || (s !== ".." && lst(c)?.isSymbolicLink()))
      return undefined;
  }
  return relP(root, c);
};
const subsetWs = (wsToml: OptS | null, dev: boolean) =>
  typeof wsToml === "string"
    ? pToml(wsToml, { ws: true, mixed: true, dev, lazy: true })
    : undefined;
export const wsDeps = (wp: TT | string | undefined): Record<string, RecS> =>
  typeof wp === "object" ? wp.d : {};

const pathDeps = (
  root: string,
  dir: string,
  pd: TT | string | undefined,
  wd: Record<string, RecS>
): Res.Result<SArr, string> => {
  const out: Array<string> = [];
  if (typeof pd !== "object") return ok(out);
  for (const [n, raw] of depEntries(pd)) {
    const fw = raw["workspace"] === "true";
    const sp = fw ? wd[n] : raw;
    if (sp === undefined) return f(n);
    if (!("path" in sp)) continue;
    const hit = localDep(root, fw ? root : dir, sp["path"]);
    if (hit === undefined) return f(n);
    out.push(hit);
  }
  return ok(out);
};

const grow = (queue: Array<string>, queued: Set<string>, hits: SArr): OptS => {
  for (const h of hits) {
    if (queued.has(h)) continue;
    if (queue.length >= 256) return "Workspace";
    queued.add(h);
    queue.push(h);
  }
  return undefined;
};

export const resolveLocalPathDepClosure = (i: {
  readonly workspaceRoot: string;
  readonly crateRoot: string;
  readonly excludeCfgTest?: boolean | undefined;
}): Res.Result<SArr, string> => {
  const real = Res.try(() => unlinkedPath(i.workspaceRoot));
  if (bad(real)) return f("Workspace");
  const [root, dev] = [real.success, i.excludeCfgTest === true];
  const manifest = j(root, "Cargo.toml");
  const entry = Res.try(() => lst(manifest));
  if (bad(entry)) return f("Workspace");
  const text =
    entry.success === undefined ? undefined : readS(root, manifest, 1_048_576);
  if (entry.success !== undefined && text === undefined) return f("Workspace");
  const wd = wsDeps(subsetWs(text, dev));
  const q = [normR(i.crateRoot)];
  const qd = new Set(q);
  for (const rel of q) {
    let dir: OptS;
    if (noB(rel) && noSym(root, rel))
      dir = rel === "." ? root : inWs({ root, relPath: rel });
    const toml =
      dir === undefined ? undefined : readS(root, j(dir, "Cargo.toml"));
    if (dir === undefined || toml === undefined) return f(rel);
    const hits = pathDeps(
      root,
      dir,
      pToml(toml, { dev, mixed: dir === root }),
      wd
    );
    if (bad(hits)) return hits;
    const e = grow(q, qd, hits.success);
    if (e !== undefined) return f(e);
  }
  return ok(A.sort(q, Order.String));
};

export interface CrateValidationFailure {
  readonly legacyReason: string;
  readonly diagnostic: CrateDiagnostic;
}
const vf = (
  legacyReason: string,
  diagnostic: CrateDiagnostic
): Res.Result<never, CrateValidationFailure> => f({ legacyReason, diagnostic });

const cargoFailureDiag = (
  err: string,
  p: string,
  parsed: TT | undefined
): CrateDiagnostic => {
  if (err === "Pkg")
    return codeDiag({
      code: "CRATE_INVALID_CARGO_TOML",
      path: p,
      fieldPath: "package",
      message: `Invalid [package] metadata or mismatched crate name/edition in ${p}`,
    });
  if (err === "Lib")
    return codeDiag({
      code: "CRATE_INVALID_CARGO_TOML",
      path: p,
      fieldPath: "lib",
      message: `Disallowed [lib] configuration in ${p}`,
    });
  if (err === "Toml")
    return codeDiag({
      code: "CRATE_INVALID_CARGO_TOML",
      path: p,
      message: `Malformed Cargo.toml syntax in ${p}`,
    });
  if (
    /^(?:bin|dev-dependencies|build-dependencies|replace|patch\.|target\.)/u.test(
      err
    )
  )
    return codeDiag({
      code:
        err === "bin" ? "CRATE_DISALLOWED_ENTRY" : "CRATE_INVALID_CARGO_TOML",
      path: p,
      symbol: err,
      message: `Disallowed Cargo.toml section [${err}] in ${p}`,
    });
  if (parsed !== undefined && R.has(parsed.s["features"] ?? {}, err))
    return codeDiag({
      code: "CRATE_FEATURE_REJECTED",
      path: p,
      symbol: err,
      message: `Unlisted or invalid Cargo feature "${err}" in ${p}`,
    });
  const [dep, feature] = S.split("/")(err);
  if (
    feature !== undefined &&
    A.some(parsed ? depEntries(parsed) : [], ([n]) => n === dep)
  )
    return codeDiag({
      code: "CRATE_FEATURE_REJECTED",
      path: p,
      symbol: err,
      message: `Unlisted or undeclared Cargo feature "${feature}" on dependency "${dep}" in ${p}`,
    });
  return codeDiag({
    code: "CRATE_DEPENDENCY_REJECTED",
    path: p,
    symbol: err,
    message: `Disallowed or unpinned Cargo dependency "${err}" in ${p}`,
  });
};

const cargoTomlString = (toml: string, section: string, key: string): OptS => {
  const parsed = Res.try(() => Toml.parse(toml));
  if (bad(parsed)) return undefined;
  let cur: unknown = parsed.success;
  for (const seg of S.split(".")(section)) {
    if (!isTomlObj(cur)) return undefined;
    cur = cur[seg];
  }
  return isTomlObj(cur) && typeof cur[key] === "string" ? cur[key] : undefined;
};

export const linkableCrateToml = (toml: string): string => {
  const parsed = Res.try(() => Toml.parse(toml));
  if (bad(parsed)) return toml;
  const lib = parsed.success["lib"];
  const types = isTomlObj(lib) ? lib["crate-type"] : undefined;
  if (!isTomlObj(lib) || !isStrArr(types)) return toml;
  const linkable = A.filter(types, (x) => /^r?lib$/u.test(x));
  return linkable.length === types.length
    ? toml
    : Toml.stringify({
        ...parsed.success,
        lib: { ...lib, "crate-type": [...linkable] },
      });
};

export const tOps = {
  relP,
  findCh,
  crateRelJoin,
  pToml,
  validateParsedCargoToml,
  noSym,
  ns,
  readS,
  subsetWs,
  pathDeps,
  grow,
  vf,
  cargoFailureDiag,
  cargoTomlString,
};
