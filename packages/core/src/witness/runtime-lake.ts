import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Struct from "effect/Struct";

import {
  dedupeP,
  ex,
  inPath,
  isD,
  isRec,
  j,
  type LakeInfo,
  LakeMan,
  type LakeOwn,
  LakeToml,
  leanReqs,
  lk,
  parseLakeToml,
  pK,
  type PkgOwn,
  rd,
  rp,
  rpl,
  type SArr,
  sysBad,
  words,
} from "./core.ts";

type Owner = "other" | "project" | "external";
const lsF = words("build packages config.olean lakefile.olean");
export const lkSt = (z: string) => A.some(lsF, (f) => ex(j(z, f)));
const tPkDir = (r: string, l: string, d: string) =>
  inPath({ root: r, x: d }) ||
  (inPath({ root: l, x: d }) && !inPath({ root: l, x: r }) && lkSt(l));
const tPk = (own: LakeOwn) => tPkDir(own.root, own.lake, own.pkgDir);
const extOut = (q: PkgOwn) => inPath({ root: q.root, x: q.out });
const stripGuil = (x: string) => rpl(/^«+/, "")(rpl(/»+$/, "")(x));
const lexIn = (r: string, x: string) => {
  const rel = p.relative(p.resolve(r), p.resolve(x));
  return rel === "" || (!Str.startsWith("..")(rel) && !p.isAbsolute(rel));
};
const pkgPath = (base: string, name: string, sub: string) => {
  if (
    name === "" ||
    Str.includes("/")(name) ||
    Str.includes("\\")(name) ||
    p.isAbsolute(name)
  )
    return;
  const x = p.resolve(base, name, sub);
  return lexIn(base, x) ? x : undefined;
};
const ownerOf = (own: LakeOwn, x: string, tmp = ""): Owner => {
  const len = (b: string) => (inPath({ root: b, x }) ? pK(b).length : -1);
  let ext = tPk(own) && !sysBad({ x: own.pkgDir, tmp }) ? len(own.pkgDir) : -1;
  for (const q of own.pkgs)
    ext = Math.max(ext, len(q.root), extOut(q) ? len(q.out) : -1);
  const prj = Math.max(-1, len(own.root), len(own.out), len(own.lake));
  if (prj >= ext && prj >= 0) return "project";
  return ext >= 0 ? "external" : "other";
};
const validDep = (x: string, tmp: string, own?: LakeOwn) => {
  if (!isD(x) || sysBad({ x, tmp }) || !own) return false;
  if (ownerOf(own, x, tmp) !== ("external" as const)) return false;
  return A.some(
    own.pkgs,
    (q) =>
      inPath({ root: q.root, x }) || (extOut(q) && inPath({ root: q.out, x }))
  );
};

const buildLakeMeta = ({
  lr,
  extra,
  tmp = "",
  requireAccessibleLeanPath,
}: {
  readonly lr?: string | undefined;
  readonly extra?: SArr | undefined;
  readonly tmp?: string;
  readonly requireAccessibleLeanPath: (x: string) => string;
}): LakeInfo => {
  const deps = [] as Array<string>;
  const extra0 = [] as Array<string>;
  const opts = [] as Array<string>;
  const add = (d: string) => isD(d) && deps.push(rp(d));
  let [own, query] = [undefined as LakeOwn | undefined, false];
  if (lr) {
    const outD = (x: string) => j(x, ".lake/build/lib/lean");
    const root = rp(lr);
    const pkgs = [] as Array<PkgOwn>;
    const seen = new Set<string>();
    const addPkg = (x: string, explicit = false) => {
      if (!isD(x)) return false;
      const pr = rp(x);
      const k = pK(pr);
      if (
        seen.has(k) ||
        sysBad({ x: pr, tmp }) ||
        !lk(pr) ||
        inPath({ root: outD(root), x: pr })
      )
        return false;
      if (!explicit && inPath({ root: pr, x: root })) return false;
      seen.add(k);
      pkgs.push({ root: pr, out: rp(outD(pr)) });
      return true;
    };
    const [mf, lf, lnF] = [
      j(lr, "lake-manifest.json"),
      j(lr, "lakefile.toml"),
      j(lr, "lakefile.lean"),
    ] as const;
    const tParsed = ex(lf) ? parseLakeToml(rd(lf)) : undefined;
    const tDoc =
      tParsed?.doc !== undefined
        ? Struct.renameKeys(S.decodeSync(LakeToml)(tParsed.doc), {
            require: "reqs",
          })
        : undefined;
    if (tParsed !== undefined && !tParsed.valid) query = true;
    const lReqs = ex(lnF) ? leanReqs(rd(lnF)) : [];
    let pD = j(lr, ".lake/packages");
    if (tDoc && typeof tDoc.packagesDir === "string" && tDoc.packagesDir !== "")
      pD = p.resolve(lr, tDoc.packagesDir);
    const dec = ex(mf) ? S.decodeResult(LakeMan)(rd(mf)) : undefined;
    const declared = [] as Array<string>;
    if (dec?._tag === "Success") {
      pD = p.resolve(lr, dec.success.packagesDir ?? pD);
      const pks = dec.success.packages ?? [];
      query = query || pks.length > 0;
      for (const pk of [...pks].reverse()) {
        const mat = pkgPath(pD, stripGuil(pk.name), pk.subDir ?? "");
        const x = pk.dir && pk.copy !== true ? p.resolve(lr, pk.dir) : mat;
        if (x !== undefined && addPkg(x, true)) declared.push(pK(rp(x)));
      }
    } else if (ex(mf)) query = true;
    const tReqs = tDoc?.reqs;
    if (A.isArray(tReqs)) {
      for (const item of tReqs) {
        if (
          isRec(item) &&
          typeof item["path"] === "string" &&
          item["path"] !== ""
        )
          addPkg(p.resolve(lr, item["path"]), true);
      }
    }
    for (const path of lReqs) if (path) addPkg(p.resolve(lr, path), true);
    const [lkD, pkD] = [rp(j(root, ".lake")), rp(pD)];
    const trustedPk = tPkDir(root, lkD, pkD);
    const symPk =
      !trustedPk &&
      dec?._tag === "Success" &&
      typeof dec.success.packagesDir === "string" &&
      dec.success.packagesDir !== "" &&
      lexIn(lr, pD);
    if (isD(pD) && !sysBad({ x: pkD, tmp }) && (trustedPk || symPk))
      for (const e of A.sort(Order.String)(fs.readdirSync(pD))) {
        const x = j(pD, e);
        if (symPk && !declared.includes(pK(rp(x)))) continue;
        if (addPkg(x)) query = true;
      }
    own = {
      root,
      out: rp(outD(root)),
      lake: lkD,
      pkgDir: pkD,
      pkgs: A.filter(pkgs, (q) => pK(q.root) !== pK(root)),
    };
    for (const pk of own.pkgs)
      if (pK(pk.out) !== pK(own.out) && validDep(pk.out, tmp, own)) add(pk.out);
    const addBackwardOpts = (obj: unknown, prefix: string): void => {
      if (!isRec(obj)) return;
      for (const [k, v] of Rec.toEntries(obj)) {
        const fullKey = `${prefix}.${k}`;
        if (
          typeof v === "boolean" ||
          (typeof v === "number" && Number.isInteger(v))
        )
          opts.push(`-D${fullKey}=${String(v)}`);
        else if (isRec(v)) addBackwardOpts(v, fullKey);
      }
    };
    if (tDoc) {
      addBackwardOpts(tDoc.backward, "backward");
      if (isRec(tDoc.leanOptions))
        addBackwardOpts(tDoc.leanOptions["backward"], "backward");
    }
    if (
      (A.isArray(tReqs) && tReqs.length > 0) ||
      (tReqs !== undefined && !A.isArray(tReqs)) ||
      lReqs.length > 0
    )
      query = true;
  }
  for (const x of extra ?? []) {
    const c = requireAccessibleLeanPath(x);
    if (!own || ownerOf(own, c, tmp) !== ("project" as const)) extra0.push(c);
  }
  return {
    deps: dedupeP(deps),
    extra: dedupeP(extra0),
    opts: A.dedupe(opts),
    query,
    ...(own ? { own } : {}),
  };
};

export const runtimeLakeOps = {
  buildLakeMeta,
  ownerOf,
  validDep,
};
