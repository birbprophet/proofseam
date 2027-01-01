import * as fs from "node:fs";
import path, { join as j } from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import { sha256Digest } from "../contract/index.ts";
import { byKey, lst as ls } from "./proc.ts";
import {
  B,
  collectSupportOps,
  type Hashed,
  LeanBundleModule,
  LeanProofBundleSpec,
  LM,
  NON_ASCII,
  RustCrateManifest,
  RustEdition,
  RustTargetFunction,
  type ValidatedCrateFile,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
  validateLeanBundleSource,
} from "./rust-crate-collect-support.ts";
import {
  type CrateValidationFailure,
  hashL,
  isStrArr,
  noB,
  normC,
  type OptS,
  type SArr,
  type TT,
  tOps,
} from "./rust-crate-toml.ts";
import { schemaErrorDiagnostic } from "./rust-diagnostics.ts";
import { refusedExternReference } from "./rust-extern-refs.ts";
import {
  guardOps,
  inspectRustCrateScope,
  resolveInsideWorkspace as inWs,
} from "./rust-guard.ts";
import { analyzeRustAst } from "./rust-syntax.ts";

export {
  LeanBundleModule,
  LeanProofBundleSpec,
  RustCrateManifest,
  RustEdition,
  RustTargetFunction,
  type ValidatedCrateFile,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
  validateLeanBundleSource,
};

const { isFailure: bad, succeed: ok } = Res;
const {
  cargoFailureDiag: cDiag,
  crateRelJoin: rJ,
  pToml,
  readS,
  relP,
  validateParsedCargoToml: valToml,
  vf,
} = tOps;
const { checkDups, checkLean, collectMembers, fd, srcDiag, walkRs } =
  collectSupportOps;

const BB =
  /&\s*raw\s+(?:const|mut)\b|\b(?:unsafe|extern|macro_rules)\b|(?:\b|::\s*)std\s*::|\b(?:include|include_str|include_bytes|env|option_env|asm|global_asm)\s*!/u;

type RA = NonNullable<ReturnType<typeof analyzeRustAst>>;
type Fail = CrateValidationFailure;
const decM = T.decodeUnknownResult(RustCrateManifest);

const valSrc = (
  src: string,
  an: RA | undefined,
  isRoot: boolean,
  ext: SArr,
  devOnly: SArr,
  dev: boolean,
  al0: boolean
): OptS => {
  if (NON_ASCII.test(src) || !an) return "Bad Rust";
  const s = dev ? an.strippedMask : an.mask;
  if (s === undefined) return "cfg(test)";
  const sb =
    al0 && isRoot ? S.replace(/\bextern\s+crate\s+alloc\s*;/gu, " ")(s) : s;
  const scope = isRoot ? inspectRustCrateScope(src) : undefined;
  if (scope !== undefined && !scope.parseOk) return "Bad Rust";
  const needRoot =
    scope === undefined || (scope.hasNoStd && scope.hasForbidUnsafeCode);
  if (!needRoot || BB.test(sb)) return "Forbidden Rust";
  const al = /\b(?:unsafe_code|warnings)\b|clippy\s*::\s*all\b/u;
  const attr = guardOps.firstBadRustAttr(
    s,
    (a) => B.test(a) || (/\ballow\s*\(/u.test(a) && al.test(a))
  );
  if (attr !== undefined) return attr === "" ? "Bad Rust" : attr;
  const okR = new Set([
    "core",
    "crate",
    "super",
    "self",
    ...A.filter(A.map(ext, normC), (c) => c !== "std"),
  ]);
  if (al0) okR.add("alloc");
  return refusedExternReference({
    masked: s,
    allowed: okR,
    devOnly: new Set(A.map(devOnly, normC)),
    localModules: an.localModules,
  });
};

export const validateCrateRustSource = (i: {
  readonly src: string;
  readonly isCrateRoot: boolean;
  readonly allowedExternCrates: SArr;
  readonly devOnlyCrates?: SArr | undefined;
  readonly excludeCfgTest?: boolean | undefined;
  readonly allowAlloc?: boolean | undefined;
}): OptS => {
  if (NON_ASCII.test(i.src)) return "Bad Rust";
  const dev = i.excludeCfgTest === true;
  const an = analyzeRustAst({ src: i.src, excludeCfgTest: dev });
  return valSrc(
    i.src,
    an,
    i.isCrateRoot,
    i.allowedExternCrates,
    i.devOnlyCrates ?? [],
    dev,
    i.allowAlloc === true
  );
};

const testSkips = (
  lib: string,
  rs: SArr,
  an: (x: string) => RA | undefined
) => {
  const has = new Set(rs);
  const prod = new Set([lib]);
  const q = [lib];
  const skF: Array<string> = [];
  const skD: Array<string> = [];
  for (let fl = q.shift(); fl !== undefined; fl = q.shift()) {
    const at = an(fl);
    if (at === undefined) return fl;
    const dir =
      fl === lib || path.basename(fl) === "mod.rs"
        ? path.dirname(fl)
        : S.slice(0, -3)(fl);
    for (const m of at.modules) {
      if (!m.topLevel || m.inline) continue;
      const n = m.name;
      const [a, b] = [j(dir, `${n}.rs`), j(dir, n, "mod.rs")];
      const cnt = A.filter(at.modules, (x) => x.name === n).length;
      if (m.cfgTest && at.macroModules.has(n)) return n;
      if (cnt > 1 || (has.has(a) && has.has(b))) return n;
      if (m.cfgTest) {
        skF.push(a);
        skD.push(j(dir, n));
      } else
        for (const t of A.filter([a, b], (x) => has.has(x) && !prod.has(x))) {
          prod.add(t);
          q.push(t);
        }
    }
  }
  const sk = (x: string) =>
    A.contains(skF, x) ||
    A.some(skD, (p) => S.startsWith(`${p}${path.sep}`)(x));
  return A.some([...prod], sk) ? "cfg(test)" : sk;
};

export const collectAndValidateRustCrateDetailed = (i: {
  readonly workspaceRoot: string;
  readonly manifest: unknown;
  readonly aeneasModuleName: string;
}): Res.Result<ValidatedRustCrate, Fail> => {
  const dec = decM(i.manifest, { onExcessProperty: "error" });
  if (bad(dec))
    return vf(
      "Bad manifest",
      schemaErrorDiagnostic({
        code: "CRATE_INVALID_MANIFEST",
        prefix: "Invalid crate manifest",
        error: dec.failure,
      }).diagnostic
    );
  const aN = i.aeneasModuleName;
  if (bad(T.decodeResult(LM)(aN)))
    return fd(
      "Bad manifest",
      "CRATE_INVALID_MANIFEST",
      `Invalid Lean module identifier for aeneasModuleName: "${aN}"`,
      { category: "schema", fieldPath: "aeneasModuleName", symbol: aN }
    );
  const m = dec.success;
  const dupErr = checkDups(m, aN);
  if (dupErr) return dupErr;
  const root = fs.realpathSync(i.workspaceRoot);
  const inW = (p: string) => (noB(p) ? inWs({ root, relPath: p }) : undefined);
  const files: Array<ValidatedCrateFile> = [];
  const contents = new Map<string, string>();
  const addF = (p: string, s: string) => {
    const relativePath = relP(root, p);
    contents.set(relativePath, s);
    files.push({
      relativePath,
      digest: sha256Digest(s),
      bytes: Buffer.byteLength(s),
    });
  };
  const rd = (p: string) => (ls(p) ? readS(root, p, 1_048_576) : null);
  const [wsP, lkP] = [j(root, "Cargo.toml"), j(root, "Cargo.lock")];
  const [wsT, lkT] = [rd(wsP), rd(lkP)];
  if (wsT === undefined || lkT === undefined) {
    const bp = wsT === undefined ? "Cargo.toml" : "Cargo.lock";
    return fd(
      "Cargo",
      "CRATE_INVALID_CARGO_TOML",
      `Root ${bp} is unreadable, oversized, or a symlink`,
      { category: "layout", path: bp }
    );
  }
  if (wsT !== null) addF(wsP, wsT);
  if (lkT !== null) addF(lkP, lkT);
  const [sub, dev, mx] = [
    m.workspaceSubset === true,
    m.excludeCfgTest === true,
    m.maxFileBytes ?? 262_144,
  ];
  const col = collectMembers(root, m, wsT, wsP, addF);
  if (bad(col)) return Res.fail(col.failure);
  const { cs, swp } = col.success;
  const mix =
    cs[0]?.[0] === root && ((m.workspaceMemberPaths ?? []).length > 0 || sub);
  const ws = cs[0]?.[0] === root && !mix ? null : wsT;
  let pw: TT | null = null;
  if (ws !== null) {
    const wt =
      swp ?? pToml(ws, { ws: true, mixed: mix || sub, dev, lazy: sub });
    if (typeof wt === "string")
      return vf(wt, cDiag(wt, "Cargo.toml", undefined));
    pw = wt;
    const sec = wt.s["workspace"];
    const optArr = (v: unknown) => {
      if (v === undefined) return [];
      return isStrArr(v) ? v : undefined;
    };
    const [wM, wX] = [optArr(sec?.["members"]), optArr(sec?.["exclude"])];
    const auth = new Set(A.map(cs, ([d]) => d));
    const lsSet = (xs: SArr) => new Set(A.map(xs, (x) => inW(x) ?? ""));
    let wsBad = !wM || !wX;
    if (!wsBad && wM && wX) {
      if (sub) {
        const [mS, xS] = [lsSet(wM), lsSet(wX)];
        wsBad = A.some(cs, ([d]) => (d !== root && !mS.has(d)) || xS.has(d));
      } else
        wsBad =
          A.some(wM, (x) => !auth.has(inW(x) ?? "")) ||
          A.some(R.values(wt.d), (d) => "path" in d && !inW(d["path"] ?? ""));
    }
    if (wsBad)
      return fd(
        "Workspace",
        "CRATE_WORKSPACE_INVALID",
        sub
          ? "Retained crate is missing from [workspace].members or listed in [workspace].exclude"
          : "Workspace Cargo.toml contains unlisted members or escaping workspace path dependencies",
        { path: "Cargo.toml" }
      );
  }
  const stripped = new Map<string, string>();
  for (const [dir, nm, toml, pre] of cs) {
    const cr = relP(root, dir) || ".";
    const tr = rJ(cr, "Cargo.toml");
    const ot = A.filter(cs, ([od]) => od !== dir);
    const mkD = (base: string) =>
      A.map(ot, ([od, on, , op]) => ({
        name: on,
        relPath: relP(base, od),
        features: R.keys(op?.s["features"] ?? {}),
      }));
    const pc = pre ?? pToml(toml, { mixed: mix && dir === root, dev });
    if (typeof pc === "string") return vf(pc, cDiag(pc, tr, undefined));
    const tc = valToml(pc, pw, {
      expectedCrateName: nm,
      expectedEdition: m.edition,
      allowedPathDeps: mkD(dir),
      allowedWorkspacePathDeps: mkD(root),
      allowedExternalDeps: m.allowedNoStdDeps ?? [],
      allowedFeatures: m.allowedFeatures,
      allowedCrateTypes: m.allowedCrateTypes,
    });
    if (bad(tc)) return vf(tc.failure, cDiag(tc.failure, tr, pc));
    const libRs = j(dir, "src", "lib.rs");
    const rs: Array<string> = [];
    const we = walkRs(root, j(dir, "src"), rs, true, mx);
    if (we !== undefined) {
      const badS = we === "Bad src";
      const sp = rJ(cr, badS ? "src" : `src/${we}`);
      let msg = `Disallowed, oversized, or symlinked entry "${we}" under ${rJ(cr, "src")}`;
      if (badS) msg = `Missing or symlinked src directory in crate ${cr}`;
      else if (we === "main.rs" || we === "bin")
        msg = `Disallowed binary target ${sp} in library crate`;
      return fd(
        we,
        badS ? "CRATE_MISSING_SRC_DIR" : "CRATE_DISALLOWED_ENTRY",
        msg,
        { path: sp }
      );
    }
    if (!A.contains(rs, libRs))
      return fd(
        nm,
        "CRATE_MISSING_LIB_RS",
        `Missing crate root ${rJ(cr, "src/lib.rs")} for crate "${nm}"`,
        { path: rJ(cr, "src/lib.rs"), symbol: nm }
      );
    const memo = new Map<string, OptS>();
    const amemo = new Map<string, RA | undefined>();
    const rdR = (x: string) =>
      memo.has(x) ? memo.get(x) : memo.set(x, readS(root, x, mx)).get(x);
    const anR = (x: string) => {
      if (!amemo.has(x)) {
        const raw = rdR(x);
        amemo.set(
          x,
          raw === undefined
            ? undefined
            : analyzeRustAst({ src: raw, excludeCfgTest: dev })
        );
      }
      return amemo.get(x);
    };
    const sk = dev ? testSkips(libRs, rs, anR) : () => false;
    if (typeof sk === "string")
      return fd(
        sk,
        "CRATE_CFG_TEST_MALFORMED",
        `Ambiguous or malformed #[cfg(test)] module layout involving "${sk}"`,
        { path: rJ(cr, "src"), symbol: sk }
      );
    for (const x of A.sort(
      A.filter(rs, (y) => !sk(y)),
      Order.String
    )) {
      const [fr, src] = [relP(root, x), rdR(x)];
      if (src === undefined)
        return fd(
          x,
          "CRATE_DISALLOWED_ENTRY",
          `Unreadable, symlinked, or oversized Rust source file ${fr}`,
          { path: fr }
        );
      const an = anR(x);
      const se = valSrc(
        src,
        an,
        x === libRs,
        tc.success.deps,
        tc.success.devOnly,
        dev,
        m.allowAlloc === true
      );
      if (se) return vf(se, srcDiag(se, fr, x === libRs));
      addF(x, src);
      if (dev && an?.strippedSrc !== undefined)
        stripped.set(fr, an.strippedSrc);
    }
  }
  const lean = checkLean(root, m, aN);
  if (bad(lean)) return Res.fail(lean.failure);
  const [sf, sl] = [
    A.sort(files, byKey("relativePath")),
    A.sort(lean.success.leanFiles, byKey("moduleName")),
  ];
  const hF = (x: Hashed) => `${x.relativePath}\0${x.digest}\n`;
  return ok({
    manifest: m,
    files: sf,
    contents,
    ...(dev ? { strippedContents: stripped } : {}),
    leanFiles: sl,
    leanContents: lean.success.leanContents,
    crateSourceHash: hashL(A.map(sf, hF)),
    leanBundleHash: hashL(A.map(sl, (x) => `${x.moduleName}\0${hF(x)}`)),
    memberPaths: A.sort(
      A.map(cs, ([d]) => relP(root, d)),
      Order.String
    ),
  });
};

export const collectAndValidateRustCrate = (i: {
  readonly workspaceRoot: string;
  readonly manifest: unknown;
  readonly aeneasModuleName: string;
}): Res.Result<ValidatedRustCrate, string> =>
  Res.mapError(collectAndValidateRustCrateDetailed(i), (e) => e.legacyReason);
