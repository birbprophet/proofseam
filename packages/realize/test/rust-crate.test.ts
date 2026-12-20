import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join as j } from "node:path";

import { afterEach, expect, it } from "@effect/vitest";
import * as RC from "@proofseam/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

const J = T.decodeSync(T.fromJsonString(T.Record(T.String, T.String)));
const C = J(
  '{"F":"{\\"Cargo.toml\\":\\"[workspace]\\\\nmembers=[\\\\n  \\\\\\"k\\\\\\",\\\\n  \\\\\\"m\\\\\\",\\\\n]\\\\n\\",\\"m/Cargo.toml\\":\\"[package]\\\\nname=\\\\\\"math_core\\\\\\"\\\\nedition=\\\\\\"2024\\\\\\"\\\\n\\",\\"m/src/lib.rs\\":\\"#![no_std]\\\\n#![forbid(unsafe_code)]\\\\npub fn add(a:u64,b:u64)->u64{a+b}\\\\n\\",\\"k/Cargo.toml\\":\\"[package]\\\\nname=\\\\\\"kernel_lib\\\\\\"\\\\nedition=\\\\\\"2024\\\\\\"\\\\n[dependencies]\\\\nlibm=\\\\\\"=0.2.16\\\\\\"\\\\nmath_core={path=\\\\\\"../m\\\\\\"}\\\\n\\",\\"k/src/lib.rs\\":\\"#![no_std]\\\\n#![forbid(unsafe_code)]\\\\n// c\\\\n/* o /* i */ */\\\\npub mod accum;\\\\nuse accum::step;\\\\nuse libm::fabs;\\\\npub fn norm(x:f64)->f64{fabs(x)}\\\\n\\",\\"k/src/accum.rs\\":\\"use math_core::add;\\\\npub(crate) fn step(a:u64,b:u64)->u64{add(a,b)}\\\\n\\",\\"l/H.lean\\":\\"import Aeneas\\\\ndef h (a b : Nat) : Nat := a + b\\\\n\\",\\"l/S.lean\\":\\"import Aeneas\\\\nimport Helper.Math\\\\ndef s (a b : Nat) : Nat := h a b\\\\n\\",\\"l/P.lean\\":\\"import KernelLib\\\\nimport Spec.Core\\\\nimport Helper.Math\\\\nnamespace Proof.Core\\\\ntheorem step_equiv : True := trivial\\\\nend Proof.Core\\\\n\\"}","M":"{\\"crateRoot\\":\\"k\\",\\"crateName\\":\\"kernel_lib\\",\\"edition\\":\\"2024\\",\\"targetFunctions\\":[\\"Cache::slot\\",\\"accum::step\\"],\\"allowedNoStdDeps\\":[{\\"name\\":\\"libm\\",\\"exactVersion\\":\\"=0.2.16\\"}],\\"workspaceMemberPaths\\":[\\"m\\"],\\"leanBundle\\":{\\"specModulePath\\":\\"l/S.lean\\",\\"specModuleName\\":\\"Spec.Core\\",\\"theoremName\\":\\"Proof.Core.step_equiv\\",\\"proofModulePath\\":\\"l/P.lean\\",\\"proofModuleName\\":\\"Proof.Core\\",\\"helperModules\\":[{\\"path\\":\\"l/H.lean\\",\\"moduleName\\":\\"Helper.Math\\"}]}}","f21":"{\\"Cargo.toml\\":\\"[workspace]\\\\nmembers=[\\\\\\"k\\\\\\"]\\\\n[workspace.package]\\\\nedition=\\\\\\"2021\\\\\\"\\\\n[workspace.dependencies]\\\\nlibm=\\\\\\"=0.2.16\\\\\\"\\\\n\\",\\"k/Cargo.toml\\":\\"[package]\\\\nname=\\\\\\"kernel_lib\\\\\\"\\\\nedition.workspace=true\\\\n[dependencies]\\\\nlibm.workspace=true\\\\n\\",\\"k/src/accum.rs\\":\\"pub(crate) fn step(a:u64,b:u64)->u64{a+b}\\\\n\\"}","wp":"{\\"Cargo.toml\\":\\"[workspace]\\\\nmembers=[\\\\\\"k\\\\\\",\\\\\\"m\\\\\\"]\\\\n[workspace.dependencies]\\\\nmath_core={path=\\\\\\"m\\\\\\",default-features=false}\\\\n\\",\\"k/Cargo.toml\\":\\"[package]\\\\nname=\\\\\\"kernel_lib\\\\\\"\\\\nedition=\\\\\\"2024\\\\\\"\\\\n[dependencies]\\\\nlibm=\\\\\\"=0.2.16\\\\\\"\\\\nmath_core.workspace=true\\\\n\\"}","esc":"{\\"Cargo.toml\\":\\"[workspace]\\\\nmembers=[\\\\\\"k\\\\\\",\\\\\\"m\\\\\\"]\\\\n[workspace.dependencies]\\\\nmath_core={path=\\\\\\"../outside\\\\\\"}\\\\n\\",\\"k/Cargo.toml\\":\\"[package]\\\\nname=\\\\\\"kernel_lib\\\\\\"\\\\nedition=\\\\\\"2024\\\\\\"\\\\n[dependencies]\\\\nmath_core.workspace=true\\\\n\\"}","bW":"[workspace]\\nmembers=[\\"k\\",\\"m\\",\\"extra\\"]|[workspace]\\nmembers=[\\"k\\",\\"m\\"]\\n[patch.crates-io]\\nlibm={path=\\"m\\"}","bT":"dependencies.evil=\\"=1.0.0\\"|[package]\\nname=\\"kernel_lib\\"\\nedition=\\"2024\\"\\n\\"build\\"=\\"x.rs\\"|[package]\\nname=\\"kernel_lib\\"\\nedition=\\"2024\\"\\n[lib]\\n\\"proc-macro\\"=true","bS":"[dependencies]\\nlibm=\\"0.2.16\\"|[dependencies]\\nlibm=\\"^0.2\\"|[dependencies]\\nother=\\"=1.0.0\\"|[dependencies]\\nlibm={git=\\"https://x.test/a\\"}|[dependencies]\\nlibm={package=\\"evil\\",version=\\"=0.2.16\\"}|[dependencies]\\nlibm={version=\\"=0.2.16\\",registry-index=\\"https://x.test\\"}|[dependencies]\\nlibm={version=\\"=0.2.16\\",default-features=true}|[dependencies.evil]\\nversion=\\"=1.0.0\\"|[target.x.dependencies]\\nlibm=\\"0.2.16\\"|[dev-dependencies]\\nlibm=\\"0.2.16\\"|[lib]\\npath=\\"x.rs\\"|[lib]\\nproc-macro=true","bR":"#![no_std]\\npub fn f(){}|mod z{#![no_std]\\n#![forbid(unsafe_code)]\\n}|#![no_std]\\n#![forbid(unsafe_code)]\\npub fn f(){unsafe{}}|#[path=\\"e.rs\\"]\\nmod m;\\n#![no_std]\\n#![forbid(unsafe_code)]\\n|#!\\u005bno_std]\\n#![forbid(unsafe_code)]\\nfn f(){let _=std::vec::Vec::new();}|#![no_std]\\n#![forbid(unsafe_code)]\\nconst S:&str=include_str!(\\"x\\");|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse evil::x;|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse ::accum::step;|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse ::{evil::x};|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse ::{evil::x, core::y};|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse ::{accum::step};|#![no_std]\\n#![forbid(unsafe_code)]\\npub mod accum;\\nuse {::accum::step};","bL":"import Aeneas\\ntheorem t : True := by sorry|import Init.Data.Nat\\ntheorem t : True := trivial","bP":"def x := \\"theorem Proof.Core.step_equiv : True := trivial\\"|namespace Other\\ntheorem step_equiv : True := trivial\\nend Other|def c := \'\\"\'\\ndef s := \\"\\ntheorem Proof.Core.step_equiv : True := trivial\\n\\"|def s := s!\\"{\\"\\ntheorem Proof.Core.step_equiv : True := trivial\\n\\"}\\"|namespace Proof.Core.Extra\\nsection\\nend\\ntheorem step_equiv : True := trivial\\nend Proof.Core.Extra|namespace Proof.Core\\nsection Core\\nend Core\\ntheorem Core.step_equiv : True := trivial\\nend Proof.Core|namespace Proof.Core\\nnamespace Evil\\nnoncomputable section\\nend\\ntheorem step_equiv : True := trivial\\nend Evil\\nend Proof.Core|namespace Proof.Core\\nnamespace Evil\\nmutual\\nend\\ntheorem step_equiv : True := trivial\\nend Evil\\nend Proof.Core|namespace Proof.Core\\ntheorem step_equiv : True := trivial\\nend Proof.Core\\nend|namespace Proof.Core\\nnamespace Evil\\nmutual def a := 1; end\\ntheorem step_equiv : True := trivial\\nend Evil\\nend Proof.Core","gP":"theorem Proof.Core.step_equiv : True := trivial|namespace Proof.Core\\nsection\\ntheorem step_equiv : True := trivial\\nend\\nend Proof.Core|namespace Other\\ntheorem _root_.Proof.Core.step_equiv : True := trivial\\nend Other|namespace Proof.Core\\nprotected theorem step_equiv : True := trivial\\nend Proof.Core","kT":"[package]\\nname=\\"kernel_lib\\"\\nedition=\\"2024\\"\\n","lp":"import KernelLib\\nimport Spec.Core\\nimport Helper.Math\\n","eA":"--include kernel_lib::accum::step --include math_core::add","bin":"#![no_std]\\n#![forbid(unsafe_code)]\\nfn main(){}\\n","cs":"Cargo.toml,bW,|k/Cargo.toml,bT,|k/Cargo.toml,bS,kT|k/src/lib.rs,bR,|l/S.lean,bL,|l/P.lean,bP,lp|l/P.lean,gP,lp,1|k/build.rs,bin,|k/src/main.rs,bin,|k/src/bin/x.rs,bin,","sy":"m/src/lib.rs,k/src/x.rs|l/real/H.lean,l/H.lean|l/real/H.lean,l\\\\H.lean","ap":"k/src/accum.rs|l/H.lean"}'
);
const M = T.decodeSync(T.fromJsonString(RC.RustCrateManifest))(C["M"] ?? "{}");
const ts: Array<string> = [];
const ws = (ov: Record<string, string> = {}) => {
  const r = fs.mkdtempSync(j(tmpdir(), "ps-"));
  ts.push(r);
  for (const [k, v] of R.toEntries({ ...J(C["F"] ?? "{}"), ...ov })) {
    fs.mkdirSync(dirname(j(r, k)), { recursive: true });
    fs.writeFileSync(j(r, k), v);
  }
  return r;
};
const rm = (d: string) => fs.rmSync(d, { recursive: true, force: true });
afterEach(() => A.forEach(ts.splice(0), rm));
const col = RC.collectAndValidateRustCrate;
const run = (workspaceRoot: string, manifest: unknown = M) =>
  col({ workspaceRoot, manifest, aeneasModuleName: "KernelLib" });
const okV = (r: string) => Result.getOrElse(run(r), () => undefined);
const chk = (ov: Record<string, string>, ok = false, m: unknown = M) =>
  expect(Result.isSuccess(run(ws(ov), m))).toBe(ok);
const sp = (k: string) => S.split("|")(C[k] ?? "");
it("validates crates, Lean bundles, determinism, and v4 rejections", () => {
  const [r, m21] = [ws(), { ...M, edition: "2021", workspaceMemberPaths: [] }];
  const [v1, v1b] = [okV(r), okV(r)];
  const sc = RC.resolveCrateScope({
    crateRoot: "k",
    memberPaths: v1?.memberPaths ?? [],
    contents: v1?.contents ?? new Map(),
    excludeCfgTest: false,
  });
  const ps = Result.flatMap(sc, (scope) =>
    RC.crateFunctionPaths({
      scope,
      crateName: "kernel_lib",
      ids: ["math_core::add", "accum::step"],
    })
  );
  expect(Result.map(ps, RC.charonIncludeArgs)).toStrictEqual(
    Result.succeed(S.split(" ")(C["eA"] ?? ""))
  );
  for (const p of sp("ap")) fs.appendFileSync(j(r, p), " ");
  const [v2, a1, a2] = [okV(r), v1?.crateSourceHash, v1?.leanBundleHash];
  expect([a1, a2]).toStrictEqual([v1b?.crateSourceHash, v1b?.leanBundleHash]);
  const ch = Boolean(a1) && v2?.crateSourceHash !== a1;
  expect(ch && v2?.leanBundleHash !== a2).toBe(true);
  chk(J(C["f21"] ?? "{}"), true, m21);
  for (const k of ["wp", "esc"]) chk(J(C[k] ?? "{}"), k !== "esc");
  for (const row of sp("cs")) {
    const [f, ks = "", pk = "", ok] = S.split(",")(row);
    for (const x of sp(ks)) chk({ [f]: `${C[pk] ?? ""}${x}\n` }, Boolean(ok));
  }
  for (const pair of sp("sy")) {
    const [s, t = ""] = S.split(",")(pair);
    const d = ws({ "l/real/H.lean": J(C["F"] ?? "{}")["l/H.lean"] ?? "" });
    rm(j(d, t));
    fs.symlinkSync(j(d, s), j(d, t));
    const bM = { ...M, leanBundle: { ...M.leanBundle, specModulePath: t } };
    const res = run(d, S.includes("\\")(t) ? bM : M);
    const ex = t === "l/H.lean" ? Result.fail(`Symlink: ${t}`) : true;
    expect(t === "l/H.lean" ? res : Result.isFailure(res)).toStrictEqual(ex);
  }
  const rF = {
    "Cargo.toml": C["kT"] ?? "",
    "src/lib.rs": J(C["F"] ?? "{}")["m/src/lib.rs"] ?? "",
  };
  const [mixT, rM] = [
    `${C["kT"] ?? ""}[workspace]\nmembers=["m"]\n`,
    { ...M, crateRoot: ".", workspaceMemberPaths: ["m"] },
  ];
  chk(rF, true, { ...M, crateRoot: ".", workspaceMemberPaths: [] });
  chk(rF, true, { ...M, crateRoot: "./", workspaceMemberPaths: [] });
  chk({ ...rF, "Cargo.toml": mixT }, true, rM);
  chk(
    { ...rF, "Cargo.toml": S.replace('"m"]', '"m","extra"]')(mixT) },
    false,
    rM
  );
  chk(
    { ...rF, "Cargo.toml": `${mixT}[patch.crates-io]\nlibm={path="m"}\n` },
    false,
    rM
  );
  chk(
    { ...rF, "Cargo.toml": `${mixT}[replace]\n"libm:0.2.16"={path="m"}\n` },
    false,
    rM
  );
  chk(
    { ...rF, "Cargo.toml": `${mixT}[dev-dependencies]\nlibm="=0.2.16"\n` },
    false,
    rM
  );
});
const F0 = J(C["F"] ?? "{}");
const res = (ov: Record<string, string>, m: unknown = M) => run(ws(ov), m);
const fail = (x: string) => Result.fail(x);
const okR = (ov: Record<string, string>, m: unknown = M) =>
  expect(Result.isSuccess(res(ov, m))).toBe(true);
const kLib = F0["k/src/lib.rs"] ?? "";
const kPkg = `[package]\nname = "kernel_lib"\nedition = "2024"\n`;
const kDeps = `[dependencies]\nlibm = "=0.2.16"\nmath_core = { path = "../m" }\n`;
const sib = {
  "ffi/Cargo.toml": `[package]\nname = "ffi"\nedition = "2024"\nbuild = "build.rs"\n[lib]\ncrate-type = ["cdylib"]\n[features]\nnative = []\n[dependencies]\nffi-git.workspace = true\n`,
  "ffi/build.rs": "fn main(){}\n",
  "ffi/src/lib.rs": 'pub extern "C" fn x(){}\n',
};
const wsSub = `[workspace]\nmembers = [\n  "k",\n  "m",\n  "ffi",\n]\n[workspace.dependencies]\nffi-git = { git = "https://x.test/a",\n  branch = "main" }\n`;
const sM = { ...M, workspaceSubset: true };
it("workspace subset ignores unrelated siblings but checks targets", () => {
  const base = { ...sib, "Cargo.toml": wsSub };
  expect(Result.isFailure(res(base))).toBe(true);
  okR(base, sM);
  const noM = S.replace('"m",\n', "")(wsSub);
  expect(res({ ...base, "Cargo.toml": noM }, sM)).toStrictEqual(
    fail("Workspace")
  );
  const exM = S.replace(
    "[workspace]\n",
    '[workspace]\nexclude = ["m"]\n'
  )(wsSub);
  expect(res({ ...base, "Cargo.toml": exM }, sM)).toStrictEqual(
    fail("Workspace")
  );
  const gitK = `${kPkg}${kDeps}ffi-git.workspace = true\n`;
  expect(res({ ...base, "k/Cargo.toml": gitK }, sM)).toStrictEqual(
    fail("ffi-git")
  );
  const evK = `${kPkg}${kDeps}evil = "=1.0.0"\n`;
  expect(res({ ...base, "k/Cargo.toml": evK }, sM)).toStrictEqual(fail("evil"));
  const sibK = `${kPkg}${kDeps}ffi = { path = "../ffi" }\n`;
  expect(res({ ...base, "k/Cargo.toml": sibK }, sM)).toStrictEqual(fail("ffi"));
  const pat = `${wsSub}[patch.crates-io]\nlibm = { path = "m" }\n`;
  expect(res({ ...base, "Cargo.toml": pat }, sM)).toStrictEqual(
    fail("patch.crates-io")
  );
  const rep = `${wsSub}[replace]\n"libm:0.2.16" = { path = "m" }\n`;
  expect(res({ ...base, "Cargo.toml": rep }, sM)).toStrictEqual(
    fail("replace")
  );
  const rootT = `${C["kT"] ?? ""}[workspace]\nmembers = ["ffi"]\n[workspace.dependencies]\nffi-git = { git = "https://x.test/a" }\n`;
  const rootF = {
    ...sib,
    "Cargo.toml": rootT,
    "src/lib.rs": F0["m/src/lib.rs"] ?? "",
  };
  const rootM = { ...M, crateRoot: ".", workspaceMemberPaths: [] };
  expect(Result.isFailure(res(rootF, rootM))).toBe(true);
  okR(rootF, { ...rootM, workspaceSubset: true });
  const app = `[package]\nname = "app"\nedition = "2024"\n[dependencies]\nffi-git = { git = "https://x.test/a" }\n[dev-dependencies]\nproptest = "1"\n${wsSub}`;
  expect(Result.isFailure(res({ ...base, "Cargo.toml": app }))).toBe(true);
  okR({ ...base, "Cargo.toml": app }, sM);
  const appBin = `${app}[[bin]]\nname = "app"\n`;
  expect(res({ ...base, "Cargo.toml": appBin }, sM)).toStrictEqual(fail("bin"));
});
const wsPkg = `[workspace]\nmembers = ["k", "m"]\n[workspace.package]\nedition = "2024"\nversion = "0.1.0"\n`;
const kExt = `[package]\nname = "kernel_lib"\nedition.workspace = true\nversion.workspace = true\nlicense = "MIT"\n[lib]\nname = "kernel_lib"\n[dependencies]\nlibm = "=0.2.16"\nmath_core = { path = "../m",\n  default-features = false }\n[dev-dependencies]\nproptest = { git = "https://x.test/p",\n  features = [\n    "std",\n  ] }\n[lints]\nworkspace = true\n[profile.release.package.kernel_lib]\nopt-level = 3\n[profile.dev.package."*"]\nopt-level = 1\n[[test]]\nname = "it"\npath = "tests/it.rs"\n[[example]]\nname = "demo"\n[[test]]\nname = "more"\n`;
const mExt = `[package]\nname = "math_core"\nedition = "2024"\n[lints.rust]\nunsafe_code = "forbid"\n[lints.clippy]\npanic = "deny"\n`;
const tM = { ...M, excludeCfgTest: true };
it("parses extended Cargo sections and names rejected deps and features", () => {
  const ext = {
    "Cargo.toml": wsPkg,
    "k/Cargo.toml": kExt,
    "m/Cargo.toml": mExt,
  };
  okR(ext, tM);
  expect(res(ext)).toStrictEqual(fail("dev-dependencies"));
  okR({ "m/Cargo.toml": mExt });
  okR({
    "k/Cargo.toml": S.replace(
      '"../m" }',
      '"../m",\n  default-features = false,\n}'
    )(`${kPkg}${kDeps}`),
  });
  const noV = S.replace('version = "0.1.0"\n', "")(wsPkg);
  expect(res({ ...ext, "Cargo.toml": noV }, tM)).toStrictEqual(fail("Pkg"));
  const nmW = S.replace(
    'name = "kernel_lib"\n',
    "name.workspace = true\n"
  )(kExt);
  expect(res({ ...ext, "k/Cargo.toml": nmW }, tM)).toStrictEqual(fail("Pkg"));
  const git = `${kPkg}[dependencies]\nlibm = { git = "https://x.test/a",\n  rev = "abc" }\n`;
  expect(res({ "k/Cargo.toml": git })).toStrictEqual(fail("libm"));
  const unp = `${kPkg}[dependencies]\nlibm = "0.2.16"\n`;
  expect(res({ "k/Cargo.toml": unp })).toStrictEqual(fail("libm"));
  const feat = `${kPkg}${kDeps}[features]\nfast = []\n`;
  expect(res({ "k/Cargo.toml": feat })).toStrictEqual(fail("fast"));
  okR({ "k/Cargo.toml": feat }, { ...M, allowedFeatures: ["fast"] });
  const fA = { ...M, allowedFeatures: ["fast"] };
  const dfl = `${feat}default = ["fast"]\n`;
  expect(res({ "k/Cargo.toml": dfl }, fA)).toStrictEqual(fail("default"));
  okR({ "k/Cargo.toml": dfl }, { ...M, allowedFeatures: ["fast", "default"] });
  const depF = `${kPkg}${kDeps}[features]\nfast = ["libm/std"]\n`;
  expect(res({ "k/Cargo.toml": depF }, fA)).toStrictEqual(fail("fast"));
  for (const [sec, body] of [
    ["patch.crates-io", 'libm = { path = "../m" }'],
    ["replace", '"libm:0.2.16" = { path = "../m" }'],
    ["build-dependencies", 'cc = "=1.0.0"'],
    ["target.x.dependencies", 'libm = "=0.2.16"'],
  ] as const) {
    const t = { ...ext, "k/Cargo.toml": `${kExt}[${sec}]\n${body}\n` };
    expect(res(t, tM)).toStrictEqual(fail(sec));
  }
  const hide = (q: string, sec: string) => {
    const c = S.slice(0, 1)(q);
    const pre = `description = ${q}${c}[${c} ${q}\n[patch.crates-io]\n`;
    const post = `libm = { git = "https://x.test/a" }\n[${sec}.metadata]\n`;
    return `${pre}${post}z = ${q}${c}]${c} ${q}\n`;
  };
  for (const q of ['"""', "'''"]) {
    const kH = `${kPkg}${hide(q, "package")}${kDeps}`;
    expect(res({ "k/Cargo.toml": kH })).toStrictEqual(fail("Toml"));
    const wH = `[workspace]\nmembers = ["k", "m"]\n[workspace.package]\n${hide(q, "workspace.package")}`;
    expect(res({ "Cargo.toml": wH })).toStrictEqual(fail("Toml"));
    expect(res({ "Cargo.toml": wH }, sM)).toStrictEqual(fail("Toml"));
  }
  const bin = { ...ext, "k/Cargo.toml": `${kExt}[[bin]]\nname = "x"\n` };
  expect(res(bin, tM)).toStrictEqual(fail("bin"));
  const v = RC.validateCrateCargoToml({
    toml: `${kPkg}[dependencies]\nlibm = { version = "=0.2.16",\n  features = ["x"] }\n`,
    expectedCrateName: "kernel_lib",
    expectedEdition: "2024",
    allowedPathDeps: [],
    allowedExternalDeps: [{ name: "libm", exactVersion: "=0.2.16" }],
  });
  expect(v).toStrictEqual(fail("libm"));
});
const tLib = `${kLib}#[cfg(test)]\nmod bound;\n#[cfg(test)]\nmod tests {\n    extern crate std;\n    use std::vec::Vec;\n    const S: &str = "}";\n    const C: char = '}';\n    #[test]\n    fn t() { let _v: Vec<u8> = Vec::new(); {} }\n}\n`;
const tTree = {
  "k/src/lib.rs": tLib,
  "k/src/bound.rs": "extern crate std;\nmod helper;\n",
  "k/src/bound/helper.rs": "use std::string::String;\n",
};
it("excludes cfg(test) modules only when opted in and fails closed", () => {
  const r = Result.getOrUndefined(res(tTree, tM));
  const paths = A.map(r?.files ?? [], (x) => x.relativePath);
  expect(A.contains(paths, "k/src/lib.rs")).toBe(true);
  expect(A.some(paths, (p) => S.includes("bound")(p))).toBe(false);
  expect(Result.isFailure(res(tTree))).toBe(true);
  const prodStd = {
    ...tTree,
    "k/src/accum.rs": `extern crate std;\n${F0["k/src/accum.rs"] ?? ""}`,
  };
  expect(res(prodStd, tM)).toStrictEqual(fail("Forbidden Rust"));
  const open = `${kLib}#[cfg(test)]\nmod tests {\n    fn t() {}\n`;
  expect(res({ "k/src/lib.rs": open }, tM)).toStrictEqual(fail("cfg(test)"));
  const twin = `${tLib}#[cfg(not(test))]\nmod bound;\n`;
  expect(res({ ...tTree, "k/src/lib.rs": twin }, tM)).toStrictEqual(
    fail("bound")
  );
  const notT = `${kLib}#[cfg(not(test))]\nmod tests {\n    extern crate std;\n}\n`;
  expect(res({ "k/src/lib.rs": notT }, tM)).toStrictEqual(
    fail("Forbidden Rust")
  );
  const amb = {
    ...tTree,
    "k/src/accum/mod.rs": "#[cfg(test)]\nmod x;\n",
    "k/src/accum/x.rs": "extern crate std;\n",
  };
  expect(res(amb, tM)).toStrictEqual(fail("accum"));
  const orphan = {
    "k/src/lib.rs": `${kLib}mod side {\n    mod inner;\n}\n`,
    "k/src/side.rs": "#[cfg(test)]\nmod inner;\n",
    "k/src/side/inner.rs": "extern crate std;\n",
  };
  expect(res(orphan, tM)).toStrictEqual(fail("Forbidden Rust"));
  const attr = S.replace(
    "#[cfg(test)]\nmod tests {",
    "#[cfg(test)]\n#[allow(dead_code)]\nmod tests {"
  )(tLib);
  okR({ ...tTree, "k/src/lib.rs": attr }, tM);
  const pre = S.replace(
    "#[cfg(test)]\nmod tests {",
    "#[cfg(test)]\nfn x() {}\nmod tests {"
  )(tLib);
  expect(res({ ...tTree, "k/src/lib.rs": pre }, tM)).toStrictEqual(
    fail("Forbidden Rust")
  );
  const vS = RC.validateCrateRustSource;
  const src = `#![no_std]\n#![forbid(unsafe_code)]\n#[cfg(test)]\nmod t { extern crate std; }\npub fn f() {}\n`;
  const base = { src, isCrateRoot: true, allowedExternCrates: [] };
  expect(vS({ ...base, excludeCfgTest: true })).toBeUndefined();
  expect(vS(base)).toBe("Forbidden Rust");
});
const aSrc = `#![no_std]\n#![forbid(unsafe_code)]\nextern crate alloc;\nuse alloc::vec::Vec;\npub fn f() -> Vec<u8> { Vec::new() }\n`;
it("allows alloc only when opted in", () => {
  const vS = RC.validateCrateRustSource;
  const base = { src: aSrc, isCrateRoot: true, allowedExternCrates: [] };
  expect(vS({ ...base, allowAlloc: true })).toBeUndefined();
  expect(vS(base)).toBe("Forbidden Rust");
  expect(vS({ ...base, allowAlloc: false })).toBe("Forbidden Rust");
  const ren = S.replace("alloc;", "alloc as a;")(aSrc);
  expect(vS({ ...base, src: ren, allowAlloc: true })).toBe("Forbidden Rust");
  const use = "use alloc::vec::Vec;\npub fn g() {}\n";
  const sub = { src: use, isCrateRoot: false, allowedExternCrates: [] };
  expect(vS(sub)).toBe("alloc::vec::Vec");
  expect(vS({ ...sub, allowAlloc: true })).toBeUndefined();
  const xNon = "extern crate alloc;\npub fn g() {}\n";
  expect(vS({ ...sub, src: xNon, allowAlloc: true })).toBe("Forbidden Rust");
  const lib = S.replace(
    "#![forbid(unsafe_code)]\n",
    "#![forbid(unsafe_code)]\nextern crate alloc;\nuse alloc::vec::Vec;\n"
  )(kLib);
  okR({ "k/src/lib.rs": lib }, { ...M, allowAlloc: true });
  expect(res({ "k/src/lib.rs": lib })).toStrictEqual(fail("Forbidden Rust"));
});
it("caps Rust source size at maxFileBytes", () => {
  const big = {
    "k/src/accum.rs": `${F0["k/src/accum.rs"] ?? ""}${S.repeat(300_000)(" ")}\n`,
  };
  expect(res(big)).toStrictEqual(fail("accum.rs"));
  okR(big, { ...M, maxFileBytes: 400_000 });
  expect(res(big, { ...M, maxFileBytes: 290_000 })).toStrictEqual(
    fail("accum.rs")
  );
  for (const n of [0, 2_097_153, 1.5])
    expect(res(big, { ...M, maxFileBytes: n })).toStrictEqual(
      fail("Bad manifest")
    );
});
it("strips cfg(test) items across module, impl, and lexical boundaries", () => {
  const src = A.join(
    [
      "#![no_std]",
      "#![forbid(unsafe_code)]",
      "#[cfg(test)]",
      "use std::vec::Vec as TestVec;",
      "#[cfg(test)]",
      'const TEST_CONST: &str = "}";',
      "#[cfg(test)]",
      'static TEST_STATIC: &str = r##" } "# "##;',
      "#[cfg(test)]",
      "type TestType = u64;",
      "#[cfg(test)]",
      "extern crate std;",
      "#[cfg(test)]",
      "fn generic_test_item() -> Probe<{ 1 + 2 }> { Probe }",
      "pub struct Probe;",
      "impl Probe {",
      "  #[cfg(test)]",
      "  fn test_helper() {",
      "    use std::vec::Vec;",
      "    let _v: Vec<u8> = Vec::new();",
      "  }",
      "}",
      "#[allow(dead_code)]",
      "#[cfg(test)]",
      '#[doc = "}"]',
      "mod inline_tests {",
      "  extern crate std;",
      '  const S: &str = "} #[cfg(test)]";',
      '  const R: &str = r##" } "# "##;',
      "  fn nested() { {}",
      "  }",
      "}",
      "#[cfg(test)]",
      "mod external_tests;",
      "pub fn production() -> u64 { 7 }",
      "",
    ],
    "\n"
  );
  const stripped = RC.stripRustCfgTestItems(src);
  expect(stripped).not.toBeUndefined();
  expect(stripped).toContain("pub fn production() -> u64 { 7 }");
  for (const x of [
    "TestVec",
    "TEST_CONST",
    "TEST_STATIC",
    "TestType",
    "test_helper",
    "inline_tests",
    "external_tests",
    "extern crate std",
    "generic_test_item",
  ])
    expect(stripped).not.toContain(x);
  const base = { src, isCrateRoot: true, allowedExternCrates: [] };
  expect(RC.validateCrateRustSource({ ...base, excludeCfgTest: true })).toBe(
    undefined
  );
  expect(RC.validateCrateRustSource(base)).toBe("Forbidden Rust");
  const malformed = [
    `${src}\n#[cfg(test)]\nmod open_tests {\n`,
    `${src}\n#[cfg(test)]\nmod raw_tests { const R: &str = r##"unterminated; }\n`,
    `${src}\n#[cfg(test)]\nmod comment_tests { /* unterminated }\n`,
    `${src}\n#[cfg(test)]\nlet_not_item();\n`,
  ];
  for (const badSrc of malformed)
    expect(RC.stripRustCfgTestItems(badSrc)).toBeUndefined();
});
it("trims staged workspace membership without touching unrelated sections", () => {
  const input = A.join(
    [
      "[workspace]",
      'resolver = "2"',
      "members = [",
      '  "target_crate", # selected',
      '  "helper_crate",',
      '  "omitted_crate", # omitted sibling',
      "]",
      'default-members = ["omitted_crate", "target_crate"]',
      'exclude = ["omitted_crate", "fixtures"]',
      "[workspace.package]",
      'edition = "2024"',
      "[profile.release]",
      "opt-level = 3",
      "",
    ],
    "\n"
  );
  const out = RC.trimCargoWorkspaceToml({
    toml: input,
    selectedPaths: ["target_crate", "./helper_crate/"],
  });
  expect(out).toBe(
    A.join(
      [
        "[workspace]",
        'resolver = "2"',
        'members = ["target_crate", "helper_crate"]',
        'default-members = ["target_crate"]',
        'exclude = ["fixtures"]',
        "[workspace.package]",
        'edition = "2024"',
        "[profile.release]",
        "opt-level = 3",
        "",
      ],
      "\n"
    )
  );
  const rootMixed = A.join(
    [
      "[package]",
      'name = "root_crate"',
      'edition = "2024"',
      "[workspace]",
      'members = ["helper_crate", "omitted_crate"]',
      'default-members = ["omitted_crate"]',
      "",
    ],
    "\n"
  );
  expect(
    RC.trimCargoWorkspaceToml({
      toml: rootMixed,
      selectedPaths: ["./", "helper_crate"],
    })
  ).toBe(
    A.join(
      [
        "[package]",
        'name = "root_crate"',
        'edition = "2024"',
        "[workspace]",
        'members = ["helper_crate"]',
        "",
      ],
      "\n"
    )
  );
  const absent = '[workspace]\nresolver = "2"\n';
  expect(
    RC.trimCargoWorkspaceToml({ toml: absent, selectedPaths: ["target_crate"] })
  ).toBe(absent);
  const noWs = '[package]\nname = "target_crate"\n';
  expect(
    RC.trimCargoWorkspaceToml({ toml: noWs, selectedPaths: ["target_crate"] })
  ).toBe(noWs);
  const dup = '[workspace]\nmembers=["a"]\nmembers=["a"]\n';
  expect(
    RC.trimCargoWorkspaceToml({ toml: dup, selectedPaths: ["a"] })
  ).toBeUndefined();
  const excluded = '[workspace]\nmembers=["a","b"]\nexclude=["a"]\n';
  expect(
    RC.trimCargoWorkspaceToml({ toml: excluded, selectedPaths: ["a"] })
  ).toBeUndefined();
  const openString = '[workspace]\nmembers=["a"';
  expect(
    RC.trimCargoWorkspaceToml({ toml: openString, selectedPaths: ["a"] })
  ).toBeUndefined();
  expect(
    RC.trimCargoWorkspaceToml({ toml: absent, selectedPaths: [] })
  ).toBeUndefined();
});
it("preserves cfg(test) in macro token trees and rejects non-item positions", () => {
  const strSrc =
    "const S: &str = core::stringify!(#[cfg(test)] const A: u8 = 1;); pub fn target() -> usize { S.len() }";
  expect(RC.stripRustCfgTestItems(strSrc)).toBe(strSrc);
  expect(
    RC.stripRustCfgTestItems(
      "fn f<#[cfg(test)] const N: usize>() {} pub fn helper() {}"
    )
  ).toBeUndefined();
  expect(
    RC.stripRustCfgTestItems(
      "fn f<const N: usize, #[cfg(test)] const M: usize>() {} pub fn helper() {}"
    )
  ).toBeUndefined();
  const fwd = "m!(#[cfg(test)] fn a() {}, pub fn helper() {})";
  const fwdOut = RC.stripRustCfgTestItems(fwd);
  expect(fwdOut).toBe(fwd);
  expect(fwdOut).toContain("pub fn helper");
  const fwdBrk = "m![#[cfg(test)] fn a() {}, pub fn helper() {}]";
  expect(RC.stripRustCfgTestItems(fwdBrk)).toBe(fwdBrk);
  const spaced = "core::stringify ! { mod t { #[cfg(test)] fn a() {} } }";
  expect(RC.stripRustCfgTestItems(spaced)).toBe(spaced);
  const commented = "core::stringify/**/!{ mod t { #[cfg(test)] fn a() {} } }";
  expect(RC.stripRustCfgTestItems(commented)).toBe(commented);
  const newlined = "core::stringify\n!\n{ mod t { #[cfg(test)] fn a() {} } }";
  expect(RC.stripRustCfgTestItems(newlined)).toBe(newlined);
  const pick =
    "macro_rules! pick { {mod t { #[cfg(test)] fn a() {} }} => {1u8}; }";
  expect(RC.stripRustCfgTestItems(pick)).toBe(pick);
  const variants = A.join(
    [
      "#[cfg(not(test))]",
      "pub fn prod_not() {}",
      '#[cfg(any(test, feature = "x"))]',
      "pub fn prod_any() {}",
      '#[cfg(all(test, feature = "x"))]',
      "pub fn prod_all() {}",
      "",
    ],
    "\n"
  );
  expect(RC.stripRustCfgTestItems(variants)).toBe(variants);
});
it("fails closed on dotted or quoted workspace members keys", () => {
  const trim = (toml: string) =>
    RC.trimCargoWorkspaceToml({ toml, selectedPaths: ["a"] });
  expect(trim('[workspace]\n"members" = ["a", "b"]\n')).toBeUndefined();
  expect(trim('[workspace]\n\'members\' = ["a", "b"]\n')).toBeUndefined();
  expect(trim('workspace.members = ["a", "b"]\n')).toBeUndefined();
  expect(trim('[workspace]\nmembers.extra = ["a"]\n')).toBeUndefined();
  expect(
    trim('[workspace]\nmembers = ["a"]\n"default-members" = ["a"]\n')
  ).toBeUndefined();
  expect(trim('[workspace]\n"\\u006dembers" = ["a", "b"]\n')).toBeUndefined();
  expect(trim('[workspace]\n"\\u0065xclude" = ["b"]\n')).toBeUndefined();
  expect(
    trim('[workspace]\n"default-\\u006dembers" = ["a"]\n')
  ).toBeUndefined();
  expect(trim('["\\u0077orkspace"]\nmembers = ["a", "b"]\n')).toBeUndefined();
  expect(
    trim('workspace = { "\\u006dembers" = ["a", "b"] }\n')
  ).toBeUndefined();
  expect(
    trim('workspace = { "default-\\u006dembers" = ["a"] }\n')
  ).toBeUndefined();
  expect(
    trim('workspace = { "\\U0000006dembers" = ["a", "b"] }\n')
  ).toBeUndefined();
  expect(trim('[workspace]\nmembers = ["a", "b"]\n')).toBe(
    '[workspace]\nmembers = ["a"]\n'
  );
});
it("carries validated contents for staging without re-reading disk", () => {
  const v = okV(ws());
  expect(v?.contents.size).toBe(v?.files.length);
  expect(v?.contents.get("k/src/lib.rs")).toContain("pub fn norm");
  expect(v?.contents.get("Cargo.toml")).toContain("[workspace]");
  expect(v?.leanContents.get("l/P.lean")).toContain("theorem");
  expect(v?.leanContents.size).toBe(v?.leanFiles.length);
});
const pk = (n: string, x = "") =>
  `[package]\nname = "${n}"\nedition = "2024"\n${x}`;
const nsL = (x: string) => `#![no_std]\n#![forbid(unsafe_code)]\n${x}`;
const tMod = "#[cfg(test)]\nmod tests {\n    extern crate std;\n}\n";
const leaves = {
  "Cargo.toml": `[workspace]\nmembers = ["leaf-a", "leaf-b", "leaf-c", "host-ffi", "test-helper"]\n[workspace.dependencies]\nleaf-a = { path = "leaf-a" }\n`,
  "leaf-a/Cargo.toml": pk("leaf-a"),
  "leaf-a/src/lib.rs": nsL("pub fn base(a: u64) -> u64 { a }\n"),
  "leaf-b/Cargo.toml": pk(
    "leaf-b",
    `[dependencies]\nleaf-a = { path = "../leaf-a" }\n`
  ),
  "leaf-b/src/lib.rs": nsL(
    "use leaf_a::base;\npub fn step(a: u64) -> u64 { base(a) }\n"
  ),
  "leaf-c/Cargo.toml": pk(
    "leaf-c",
    `[dependencies]\nleaf-b = { path = "../leaf-b" }\nleaf-a = { workspace = true }\n`
  ),
  "leaf-c/src/lib.rs": nsL(
    "use leaf_b::step;\nuse leaf_a::base;\npub fn top(a: u64) -> u64 { step(base(a)) }\n"
  ),
  "host-ffi/Cargo.toml": pk(
    "host-ffi",
    `build = "build.rs"\n[lib]\ncrate-type = ["cdylib"]\n`
  ),
  "host-ffi/build.rs": "fn main(){}\n",
  "host-ffi/src/lib.rs": "use std::vec::Vec;\n",
  "test-helper/Cargo.toml": pk("test-helper"),
  "test-helper/src/lib.rs": "use std::vec::Vec;\n",
  "l/S.lean": F0["l/S.lean"] ?? "",
  "l/P.lean": F0["l/P.lean"] ?? "",
  "l/H.lean": F0["l/H.lean"] ?? "",
};
const lws = (ov: Record<string, string> = {}) => {
  const r = fs.mkdtempSync(j(tmpdir(), "ps-"));
  ts.push(r);
  for (const [k, v] of R.toEntries({ ...leaves, ...ov })) {
    fs.mkdirSync(dirname(j(r, k)), { recursive: true });
    fs.writeFileSync(j(r, k), v);
  }
  return r;
};
const lM = (crate: string, fn: string, x: Record<string, unknown> = {}) => ({
  ...M,
  crateRoot: crate,
  crateName: crate,
  targetFunctions: [fn],
  allowedNoStdDeps: [],
  workspaceMemberPaths: [],
  workspaceSubset: true,
  ...x,
});
const bM = lM("leaf-b", "step");
const lRun = (r: string, m: unknown = bM) => run(r, m);
const lOk = (r: string, m: unknown = bM) => Result.getOrUndefined(lRun(r, m));
const rels = (v: RC.ValidatedRustCrate | undefined) =>
  A.map(v?.files ?? [], (x) => x.relativePath);
const stageWs = (v: RC.ValidatedRustCrate | undefined) =>
  RC.trimCargoWorkspaceToml({
    toml: v?.contents.get("Cargo.toml") ?? "",
    selectedPaths: v?.memberPaths ?? [],
  });
it("retains the local path-dependency closure and excludes host siblings", () => {
  const v = lOk(lws());
  expect(v?.memberPaths).toStrictEqual(["leaf-a", "leaf-b"]);
  expect(rels(v)).toStrictEqual([
    "Cargo.toml",
    "leaf-a/Cargo.toml",
    "leaf-a/src/lib.rs",
    "leaf-b/Cargo.toml",
    "leaf-b/src/lib.rs",
  ]);
  expect(stageWs(v)).toBe(
    `[workspace]\nmembers = ["leaf-a", "leaf-b"]\n[workspace.dependencies]\nleaf-a = { path = "leaf-a" }\n`
  );
  expect(lRun(lws(), { ...bM, workspaceSubset: false })).toStrictEqual(
    fail("Workspace")
  );
  const c = lOk(lws(), lM("leaf-c", "top"));
  expect(c?.memberPaths).toStrictEqual(["leaf-a", "leaf-b", "leaf-c"]);
  expect(A.some(rels(c), (p) => S.startsWith("host-ffi")(p))).toBe(false);
  expect(stageWs(c)).toContain('members = ["leaf-a", "leaf-b", "leaf-c"]');
  const inh = pk("leaf-b", "[dependencies]\nleaf-a.workspace = true\n");
  const iv = lOk(lws({ "leaf-b/Cargo.toml": inh }));
  expect(iv?.memberPaths).toStrictEqual(["leaf-a", "leaf-b"]);
  expect(stageWs(iv)).toContain('members = ["leaf-a", "leaf-b"]');
  const a = lOk(lws(), lM("leaf-a", "base"));
  expect(a?.memberPaths).toStrictEqual(["leaf-a"]);
  const one = okV(ws());
  const sub = Result.getOrUndefined(run(ws(), sM));
  expect(sub?.memberPaths).toStrictEqual(["k", "m"]);
  expect(one?.memberPaths).toStrictEqual(["k", "m"]);
  expect(sub?.crateSourceHash).toBe(one?.crateSourceHash);
  const solo = {
    "k/Cargo.toml": kPkg,
    "k/src/accum.rs": "pub(crate) fn step(a:u64,b:u64)->u64{a+b}\n",
    "k/src/lib.rs": S.replace(
      "use libm::fabs;\npub fn norm(x:f64)->f64{fabs(x)}\n",
      ""
    )(kLib),
  };
  const s1 = Result.getOrUndefined(
    run(ws(solo), { ...sM, workspaceMemberPaths: [] })
  );
  expect(s1?.memberPaths).toStrictEqual(["k"]);
});
it("ignores dev-dependency paths and fails closed on escapes and symlinks", () => {
  const dev = pk(
    "leaf-b",
    `[dependencies]\nleaf-a = { path = "../leaf-a" }\n[dev-dependencies]\ntest-helper = { path = "../test-helper" }\n`
  );
  const dv = lOk(lws({ "leaf-b/Cargo.toml": dev }), {
    ...bM,
    excludeCfgTest: true,
  });
  expect(dv?.memberPaths).toStrictEqual(["leaf-a", "leaf-b"]);
  expect(A.some(rels(dv), (p) => S.startsWith("test-helper")(p))).toBe(false);
  expect(lRun(lws({ "leaf-b/Cargo.toml": dev }))).toStrictEqual(
    fail("dev-dependencies")
  );
  const dep = (p: string) =>
    pk("leaf-b", `[dependencies]\nleaf-a = { path = "${p}" }\n`);
  for (const p of [
    "../../outside",
    "../leaf-a/../../x",
    "/tmp/leaf-a",
    "..\\\\leaf-a",
  ])
    expect(lRun(lws({ "leaf-b/Cargo.toml": dep(p) }))).toStrictEqual(
      fail("leaf-a")
    );
  const wsEsc = S.replace(
    'leaf-a = { path = "leaf-a" }',
    'leaf-a = { path = "../outside" }'
  )(leaves["Cargo.toml"]);
  expect(lRun(lws({ "Cargo.toml": wsEsc }), lM("leaf-c", "top"))).toStrictEqual(
    fail("leaf-a")
  );
  const lk = lws({ "leaf-b/Cargo.toml": dep("../link-a") });
  fs.symlinkSync(j(lk, "leaf-a"), j(lk, "link-a"));
  expect(lRun(lk)).toStrictEqual(fail("leaf-a"));
  const al = lws({ "leaf-b/Cargo.toml": dep("../alias/leaf-a") });
  fs.symlinkSync(al, j(al, "alias"));
  expect(lRun(al)).toStrictEqual(fail("leaf-a"));
  const gm = pk(
    "leaf-b",
    `[dependencies]\nleaf-a = { path = "../leaf-a", git = "https://x.test/a" }\n`
  );
  expect(Result.isFailure(lRun(lws({ "leaf-b/Cargo.toml": gm })))).toBe(true);
  const host = pk(
    "leaf-b",
    `[dependencies]\nhost-ffi = { path = "../host-ffi" }\n`
  );
  expect(lRun(lws({ "leaf-b/Cargo.toml": host }))).toStrictEqual(
    fail("host-ffi")
  );
  const narrow = `[workspace]\nmembers = ["leaf-b"]\n`;
  expect(lRun(lws({ "Cargo.toml": narrow }))).toStrictEqual(fail("Workspace"));
  const cyc = pk("leaf-a", `[dependencies]\nleaf-b = { path = "../leaf-b" }\n`);
  const cv = lOk(lws({ "leaf-a/Cargo.toml": cyc }));
  expect(cv?.memberPaths).toStrictEqual(["leaf-a", "leaf-b"]);
});
it("strips cfg(test) across retained crates and hashes every staged crate", () => {
  const ov = {
    "leaf-a/src/lib.rs": nsL(`pub fn base(a: u64) -> u64 { a }\n${tMod}`),
    "leaf-b/src/lib.rs": nsL(
      `use leaf_a::base;\npub fn step(a: u64) -> u64 { base(a) }\n${tMod}`
    ),
  };
  const tB = { ...bM, excludeCfgTest: true };
  expect(lRun(lws(ov))).toStrictEqual(fail("Forbidden Rust"));
  expect(
    lRun(lws({ "leaf-b/src/lib.rs": ov["leaf-b/src/lib.rs"] }))
  ).toStrictEqual(fail("Forbidden Rust"));
  const v = lOk(lws(ov), tB);
  expect(v?.memberPaths).toStrictEqual(["leaf-a", "leaf-b"]);
  for (const p of ["leaf-a/src/lib.rs", "leaf-b/src/lib.rs"]) {
    const out = RC.stripRustCfgTestItems(v?.contents.get(p) ?? "");
    expect(out).not.toContain("extern crate std");
    expect(out).toContain("pub fn");
  }
  const a2 = {
    ...ov,
    "leaf-a/src/lib.rs": `${ov["leaf-a/src/lib.rs"]}pub fn more() {}\n`,
  };
  const w = lOk(lws(a2), tB);
  expect(w?.crateSourceHash).not.toBe(v?.crateSourceHash);
  expect(lOk(lws(ov), tB)?.crateSourceHash).toBe(v?.crateSourceHash);
});
it.skipIf(process.platform === "win32")(
  "fails closed on a FIFO manifest in a retained path dependency",
  () => {
    const r = lws();
    fs.rmSync(j(r, "leaf-a/Cargo.toml"));
    expect(spawnSync("mkfifo", [j(r, "leaf-a/Cargo.toml")]).status).toBe(0);
    expect(lRun(r)).toStrictEqual(fail("leaf-a"));
  }
);
it("exposes cfg(test)-stripped sources and keeps lexical error precedence", () => {
  const v = Result.getOrUndefined(run(ws(tTree), tM));
  expect(v?.strippedContents?.size).toBe(3);
  const lib = v?.strippedContents?.get("k/src/lib.rs");
  expect(lib).toContain("pub fn norm");
  expect(lib).not.toContain("extern crate std");
  expect(v?.strippedContents?.has("k/src/bound.rs")).toBe(false);
  expect(okV(ws())?.strippedContents).toBeUndefined();
  const vS = (src: string) =>
    RC.validateCrateRustSource({
      src: `#![no_std]\n#![forbid(unsafe_code)]\n${src}`,
      isCrateRoot: true,
      allowedExternCrates: [],
      excludeCfgTest: true,
    });
  const open = "#[cfg(test)]\nmod open {\n";
  expect(vS(`// é\n${open}`)).toBe("Bad Rust");
  expect(vS(`const S: &str = "unterminated\n${open}`)).toBe("Bad Rust");
  expect(vS(`/* outer /* inner */\n${open}`)).toBe("Bad Rust");
  expect(vS('const X: &str = foo"bar";\n')).toBe("Bad Rust");
  expect(vS(open)).toBe("cfg(test)");
  expect(
    vS("#[cfg(test)]\nmod t { extern crate std; }\npub fn f() { unsafe {} }\n")
  ).toBe("Forbidden Rust");
});
it.effect(
  "resolves single-quoted [package] names for scope owners and audit",
  () =>
    Effect.gen(function* () {
      const lib =
        "#![no_std]\n#![forbid(unsafe_code)]\npub fn f(a: u64) -> u64 { a }\n";
      const scope = RC.resolveCrateScope({
        crateRoot: "host",
        memberPaths: ["pkgs/alpha-dir", "host"],
        contents: new Map([
          ["host/Cargo.toml", '[package]\nname = "host"\n'],
          ["host/src/lib.rs", lib],
          [
            "pkgs/alpha-dir/Cargo.toml",
            "[lib]\nname = 'other_name'\n[package]\nname = 'leaf-a' # quoted\n",
          ],
          ["pkgs/alpha-dir/src/lib.rs", lib],
        ]),
        excludeCfgTest: false,
      });
      const sc = Result.getOrUndefined(scope);
      expect(sc?.memberPaths).toStrictEqual(["host", "pkgs/alpha-dir"]);
      expect(
        A.map(sc?.owners ?? [], (o) => [o.path, o.packageName, o.prefix])
      ).toStrictEqual([
        ["host", "host", []],
        ["pkgs/alpha-dir", "leaf-a", ["leaf_a"]],
      ]);
      expect(sc?.qualifiedFunctions).toStrictEqual(["f", "leaf_a::f"]);
      const root = fs.mkdtempSync(j(tmpdir(), "ps-sq-"));
      ts.push(root);
      for (const [k, v] of R.toEntries({
        "pkgs/alpha-dir/Cargo.toml":
          "[package]\nname = 'leaf-a'\nedition = '2024'\n",
        "pkgs/alpha-dir/src/lib.rs": lib,
      })) {
        fs.mkdirSync(dirname(j(root, k)), { recursive: true });
        fs.writeFileSync(j(root, k), v);
      }
      const rep = yield* RC.auditRustCrate({
        cwd: root,
        crateDir: "pkgs/alpha-dir",
      });
      expect([
        rep.verdict,
        rep.crateName,
        rep.edition,
        rep.functions,
      ]).toStrictEqual(["pass", "leaf-a", "2024", ["f"]]);
    })
);
it("fails closed on cross-owner function and crate-ident collisions", () => {
  const ns = "#![no_std]\n#![forbid(unsafe_code)]\n";
  const pkg = (n: string) => `[package]\nname = "${n}"\nedition = "2024"\n`;
  const scope = (
    contents: Record<string, string>,
    members: ReadonlyArray<string>
  ) =>
    RC.resolveCrateScope({
      crateRoot: "app",
      memberPaths: members,
      contents: new Map(R.toEntries(contents)),
      excludeCfgTest: false,
    });
  const base = {
    "app/Cargo.toml": pkg("app"),
    "app/src/lib.rs": `${ns}pub mod leaf_a {\n  pub fn base(a: u64) -> u64 { a }\n}\n`,
    "x/Cargo.toml": pkg("leaf-a"),
    "x/src/lib.rs": `${ns}pub fn base(a: u64) -> u64 { a }\n`,
  };
  expect(scope(base, ["x"])).toStrictEqual(
    Result.fail({ _tag: "Collision", id: "leaf_a::base", owners: ["app", "x"] })
  );
  expect(
    Result.map(scope(base, []), (s) => [s.qualifiedFunctions, s.functionOwners])
  ).toStrictEqual(
    Result.succeed([
      ["leaf_a::base"],
      [
        {
          id: "leaf_a::base",
          ownerPath: "app",
          ownerPackage: "app",
          ownerCrateIdent: "app",
          main: true,
          localPath: "leaf_a::base",
        },
      ],
    ])
  );
  expect(
    scope(
      {
        ...base,
        "app/src/lib.rs": `${ns}pub fn run(a: u64) -> u64 { a }\n`,
        "y/Cargo.toml": pkg("leaf_a"),
        "y/src/lib.rs": `${ns}pub fn other(a: u64) -> u64 { a }\n`,
      },
      ["x", "y"]
    )
  ).toStrictEqual(
    Result.fail({ _tag: "Collision", id: "leaf_a", owners: ["x", "y"] })
  );
  expect(
    RC.crateScopeFailureMessage({
      _tag: "Collision",
      id: "leaf_a::base",
      owners: ["app", "x"],
    })
  ).toBe(
    "Cross-owner function collision: leaf_a::base defined by crates app and x"
  );
});
