import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

function eq<X>(a: X, b: X, m?: string): void;
function eq(a: boolean): void;
function eq(a: unknown, b?: unknown, m?: string) {
  assert.strictEqual(a, b ?? true, m);
}
const noCan = (x: unknown) => !Str.includes("CANARY")(String(x));
const stop = <A extends { readonly blocking: boolean }, X>(
  x: Exit.Exit<A, X>
) => noCan(x) && (Exit.isFailure(x) || x.value.blocking);
const fw = <A, X>(x: Exit.Exit<A, X>, m: string) =>
  Exit.isFailure(x) && Str.includes(m)(String(x));
const leanBin = () => T.toolchainBin("lean");
const lakeBin = () => T.toolchainBin("lake");
const lakeEnv = (cwd: string) =>
  execFileSync(lakeBin(), ["--offline", "env", "sh", "-c", ":"], { cwd });
const sp = Str.split(" ");
const run = (b: string, h: string, d?: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h, projectDir: d });
const mkOL = (pkg: string, mod: string, src: string) => {
  const lf = join(pkg, `${mod}.lean`);
  const of = join(pkg, ".lake/build/lib/lean", `${mod}.olean`);
  T.F.wf(lf, src);
  fs.mkdirSync(join(of, ".."), { recursive: true });
  execFileSync(leanBin(), ["-j", "1", "-R", pkg, "-o", of, lf]);
};
const escFx = (tmp: string) => {
  const P = (x: string) => join(tmp, x);
  const [sec, esc] = [P("sec"), P("e")];
  const escS = join(esc, ".lake/build/lib/lean/s");
  T.F.wf(join(sec, "s"), "CANARY_ESC");
  T.F.wf(
    join(esc, "lakefile.toml"),
    'name = "esc"\n[[lean_lib]]\nname = "Esc"\n'
  );
  T.F.wf(escS, "CANARY_ESC");
  const lib = (n: string, x = "") => {
    const c = `name = "${n}"\n${x ? `leanLibDir = ${JSON.stringify(x)}\n` : ""}[[lean_lib]]\nname = "${n}"\n`;
    T.F.wf(join(tmp, n, "lakefile.toml"), c);
  };
  const linkOut = (n: string, x: string) => {
    lib(n);
    fs.mkdirSync(join(tmp, n, ".lake/build/lib"), { recursive: true });
    fs.symlinkSync(x, join(tmp, n, ".lake/build/lib/lean"), "dir");
  };
  return { P, sec, escS, lib, linkOut };
};
const lakeCfg = (kind: "toml" | "lean", deps: ReadonlyArray<string>) => {
  const rs = A.join(
    A.map(deps, (v) => {
      const [n, x = ""] = Str.split(":")(v);
      return kind === "toml"
        ? `[[require]]\nname = "${n}"\npath = "${x}" # local`
        : `require "scope" / "${n}" from "${x}"`;
    }),
    "\n"
  );
  return kind === "toml"
    ? `name = "root"\n${rs}\n[[lean_lib]]\nname = "Root"\n`
    : `import Lake\nopen Lake DSL\npackage root\n${rs}\nlean_lib Root\n`;
};
const LR_DECOYS = [
  `def s:=r#"a "\nrequire esc from "../e"\n""#`,
  `def s6 : String := r#"\nrequire "scope" / "esc" from "../e"\n"#`,
  `/- require "scope" / "esc" from "../e" -/`,
  `def s := ""++r#"a "\nrequire esc from "../e"\n""#`,
  `def q:='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def q2 := 'a'=='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def s := s!"{r#"a"b"#}\nrequire esc from "../e"\n"`,
  `def s := f!"{r#"\nrequire esc from "../e"\n"#}"`,
  `def x' := 1\nstructure Box where a : String; b : Char\ndef g : String :=\n  let _ : Box := { a := s!"{x'}'", b := '"' }\n  r#"}\nrequire esc from "../e"\n"#`,
  `def «"» := r#"\nrequire esc from "../e"\n"#\ndef s := s!"{«}» r#"\nrequire esc from "../e"\n"#}"`,
  `def cs : List Char := ['😀','"']\ndef t := "]"\ndef s := r#"\nrequire esc from "../e"\n"#\n'a'r#"a "\nrequire esc from "../e"\n""#\n'a''"'\ndef s2 := r#"\nrequire esc from "../e"\n"#`,
  `def s := s!"{let _ := ('😀','}'); "}" ++ r#"\nrequire esc from "../e"\n"#}"\n'a's!"{r#"a "b"#}\nrequire esc from "../e"\n"\n"require" "esc" "from" "../e"\n"require" "s" "/" "a" "from" "../e"\nr#"require"# "esc" "from" "../e"\ndef x := f 0r#"a "\nrequire esc from "../e"\n""#\ndef x := f 0'"'\ndef s := "\nrequire esc from "../e"\n"\ndef x := f 0s!"{r#"a"b"#}\nrequire esc from "../e"\n"\ndef s := s!"{f 0'}'; "}" ++ r#"\nrequire esc from "../e"\n"#}"`,
] as const;
const LR_DECOY_S = `${A.join(LR_DECOYS, "\n")}\n`;
const LR_ROOT_DECOY_S = `${A.join(A.take(LR_DECOYS, 3), "\n")}\n`;
const lakeCase = (kind: "toml" | "lean") =>
  E.gen(function* () {
    const dir = fs.mkdtempSync(join(tmpdir(), `psw72-${kind}-`));
    try {
      const P = (x: string) => join(dir, x);
      const [root, b, h, b2, h2] = [P("r"), P("b"), P("h"), P("bs"), P("hs")];
      const [shared, zdup, adup] = [P("s"), join(root, "z"), P("a")];
      fs.mkdirSync(h, { recursive: true });
      const pkgCfg = (n: string, lib: string) =>
        `name = "${n}"\n${n === "s" ? 'buildDir = "custom-build"\n' : ""}[[lean_lib]]\nname = "${lib}"\n`;
      for (const [d, n, lib] of [
        [shared, "s", "S"],
        [zdup, "z", "D"],
        [adup, "a", "D"],
      ] as const) {
        T.F.wf(join(d, "lakefile.toml"), pkgCfg(n, lib));
        mkOL(d, lib, `def ${lib}.x : Nat := ${n === "s" ? 7 : 1}\n`);
      }
      fs.renameSync(join(shared, ".lake/build"), join(shared, "custom-build"));
      fs.mkdirSync(join(root, ".lake/packages"), { recursive: true });
      fs.symlinkSync(shared, join(root, ".lake/packages/s"), "dir");
      T.F.wf(join(dir, "lakefile.toml"), 'name = "parent"\n');
      const deps = sp("parent:.. s:.lake/packages/s z:z a:../a");
      T.F.wf(join(root, `lakefile.${kind}`), lakeCfg(kind, deps));
      lakeEnv(root);
      const lakeStore = join(dir, "lakestore");
      fs.renameSync(join(root, ".lake"), lakeStore);
      fs.symlinkSync(lakeStore, join(root, ".lake"), "dir");
      const use = (v: string) =>
        `import Legacy\ntheorem stale_ok : Legacy.x = 1 := rfl\ndef zed : Nat := ${v}\n`;
      const legacy = `import S\nimport D\ndef Legacy.x : Nat := 1\ntheorem legacy_ok : Legacy.x = 1 := rfl\ntheorem use_ok : S.x = 7 := rfl\ntheorem dup_ok : D.x = 1 := rfl\n`;
      T.F.wf(join(b, "Legacy.lean"), legacy);
      T.F.wf(join(b2, "Use.lean"), use("1"));
      T.F.wf(join(h2, "Use.lean"), use("2"));
      const link = join(dir, "rootlink");
      fs.symlinkSync(root, link, "dir");
      const cased = join(dirname(root), "R");
      const proj2 = fs.existsSync(cased) ? cased : fs.realpathSync(root);
      const spec = (bp: string, hp: string, projectDir: string) =>
        W.diffLeanSpecs({ basePath: bp, headPath: hp, projectDir });
      const [r1, r2] = yield* E.all([spec(b, h, link), spec(b, h, proj2)], {
        concurrency: 2,
      });
      const staleSrc = `def Legacy.x : Nat := 1\ntheorem legacy_ok : Legacy.x = 1 := rfl\n`;
      mkOL(root, "Legacy", staleSrc);
      fs.rmSync(join(root, "Legacy.lean"));
      mkOL(adup, "D", "def D.x : Nat := 2\n");
      const stale = W.diffLeanSpecs({
        basePath: b2,
        headPath: h2,
        projectDir: root,
        leanPaths: [join(root, ".lake/build/lib/lean")],
      });
      const [bad, badAmb] = yield* E.all(
        [E.exit(stale), E.exit(spec(b, h, root))],
        { concurrency: 2 }
      );
      const gl = (r: typeof r1) =>
        `${r.mode}/${T.sum(r)}/${T.F.finding(r, "legacy_ok")?.detail}`;
      const lw = "lake/SILENT_WEAKENING/true/theorem removed";
      assert.deepStrictEqual(A.map([r1, r2], gl), [lw, lw]);
      eq(fw(bad, "Lean failed") && fw(badAmb, "Ambiguous module D"));
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

describe("@proofseam/core/witness Lake mounts & ownership", () => {
  it.live("rejects escaped mounts through Lake dependency outputs", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const { P, sec, escS, lib, linkOut } = escFx(tmp);
        const root = P("r");
        const [ok, stale] = [P("o"), join(root, "stale")];
        lib("p", "/");
        linkOut("w", sec);
        linkOut("v", stale);
        const okCfg = `name = "ok"\nbuildDir = "custom-build"\n[[lean_lib]]\nname = "Ok"\n`;
        T.F.wf(join(ok, "lakefile.toml"), okCfg);
        mkOL(ok, "Ok", "def Ok.x : Nat := 1\n");
        fs.renameSync(join(ok, ".lake/build"), join(ok, "custom-build"));
        const rootCfg = `import Lake\nopen Lake DSL\n${LR_ROOT_DECOY_S}package root\nrequire "scope" / "p" from "../p"\nrequire "scope" / "w" from "../w"\nrequire "scope" / "v" from "../v"\nrequire "scope" / "ok" from "../o"\nlean_lib Root\n`;
        T.F.wf(join(root, "lakefile.lean"), rootCfg);
        mkOL(join(tmp, "sg"), "Stale", "def Stale.x : Nat := 1\n");
        fs.renameSync(join(tmp, "sg/.lake/build/lib/lean"), stale);
        lakeEnv(root);
        const pc = "import Ok\ndef a : Nat := Ok.x\n";
        const atk = (x: string) =>
          E.exit(run('def a : String := "base"\n', x, root));
        const attacks = [
          `import Ok\ndef a : String := include_str "${join(sec, "s")}"\n`,
          `import Ok\ndef a : String := include_str "${escS}"\n`,
          "import Stale\ndef a : Nat := Stale.x\n",
        ];
        const pcR = run(pc, `${pc}\n`, root);
        const badR = E.forEach(attacks, atk, { concurrency: 2 });
        const [rOk, bads] = yield* E.all([pcR, badR], { concurrency: 2 });
        eq(rOk.mode, "lake");
        eq(A.every(bads, stop));
      })
    )
  );
  it.live("rejects escaped mounts through invalid Lake configurations", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const { P, escS, linkOut } = escFx(tmp);
        const [hid, badRoot] = [join(tmp, "h"), join(tmp, "br")];
        mkOL(hid, "H", "def H.x : Nat := 1\n");
        const hOut = join(badRoot, "hout");
        fs.mkdirSync(badRoot, { recursive: true });
        fs.renameSync(join(hid, ".lake/build/lib/lean"), hOut);
        linkOut("h", hOut);
        const brCfg = `import Lake\nopen Lake DSL\n${LR_DECOY_S}package bad\nrequire h from "../h"\nlean_lib Bad\nthis is invalid\n`;
        T.F.wf(join(badRoot, "lakefile.lean"), brCfg);
        const incEsc = `def a : String := include_str "${escS}"\n`;
        const tr = P("tr");
        const trCfg = `name = "tr"\na = """x""""\nb = '''x''''\nfake = """\n[[require]]\nname = "esc"\npath = "../e"\n"""\nfake2 = '''\n[[require]]\nname = "esc"\npath = "../e"\n'''\n[[lean_lib]]\nname = "Tr"\nthis is invalid\n`;
        T.F.wf(join(tr, "lakefile.toml"), trCfg);
        const pt = P("pt");
        const ptCfg = `name = "pt"\n[[lean_lib]]\nname = "Pt"\n[[require]]\nname = "esc"\npath = "../e"\nthis is invalid\n`;
        T.F.wf(join(pt, "lakefile.toml"), ptCfg);
        const pd2Cfg = 'name = "pd2"\npackagesDir = ".."\n';
        T.F.wf(join(P("pd2"), "lakefile.toml"), pd2Cfg);
        const [e4, e5, e6, ptR, pd2R] = yield* E.all(
          [
            E.exit(
              run("import H\ndef a := 1\n", "import H\ndef a := 2\n", badRoot)
            ),
            E.exit(run('def a : String := "base"\n', incEsc, badRoot)),
            E.exit(run('def a : String := "base"\n', incEsc, tr)),
            run('def a : String := "base"\n', incEsc, pt),
            E.exit(run('def a : String := "base"\n', incEsc, P("pd2"))),
          ],
          { concurrency: 3 }
        );
        eq(Exit.isFailure(e4) && A.every([e5, e6, pd2R], stop));
        eq(A.every([e5, e6, pd2R], noCan) && ptR.mode === "lake");
      })
    )
  );
  it.live("rejects escaped mounts through an external packagesDir", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const { P, sec, linkOut } = escFx(tmp);
        linkOut("pdp", sec);
        const pdCfg =
          'name = "pdr"\npackagesDir = "../sec"\n[[require]]\nname = "pdp"\npath = "../pdp"\n[[lean_lib]]\nname = "Pdr"\n';
        T.F.wf(join(P("pdr"), "lakefile.toml"), pdCfg);
        const pdS = `def a : String := include_str "${join(sec, "s")}"\n`;
        const pdR = yield* E.exit(run('def a := "base"\n', pdS, P("pdr")));
        eq(stop(pdR));
      })
    )
  );
  it.live("blocks dependency elaborators reached from head code", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const [dep, root] = [join(tmp, "dep"), join(tmp, "r")];
        T.F.wf(
          join(dep, "lakefile.toml"),
          'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
        );
        mkOL(
          dep,
          "Dep",
          'import Lean\nopen Lean Elab Term\nelab "zz" : term => return mkNatLit 1\nmacro "yy" : term => `(zz)\nmacro "nd" : tactic => `(tactic| native_decide)\nmacro "be" : term => `(by_elab return mkNatLit 1)\n'
        );
        T.F.wf(
          join(root, "lakefile.toml"),
          'name = "root"\n[[require]]\nname = "dep"\npath = "../dep"\n[[lean_lib]]\nname = "Root"\n'
        );
        lakeEnv(root);
        for (const [use, why] of [
          ["def a : Nat := zz", "dependency elaborator"],
          ["def a : Nat := yy", "dependency elaborator"],
          ["def a : Nat := be", "Lean.byElab via"],
          [
            "theorem a : 2 + 2 = 4 := by nd",
            "Lean.Parser.Tactic.nativeDecide via",
          ],
        ] as const) {
          const r = yield* run(
            "import Dep\ndef a : Nat := 1\n",
            `import Dep\n${use}\n`,
            root
          );
          eq(r.verdict, "SILENT_WEAKENING");
          eq(r.blocking);
          eq(
            Str.includes(why)(T.F.finding(r, "_PSMod")?.detail ?? ""),
            true,
            use
          );
        }
      })
    )
  );
  for (const kind of ["toml", "lean"] as const)
    it.live(
      `owns Lake outputs across symlinks, casing, and repeats (${kind})`,
      () => lakeCase(kind)
    );
});

const manifestOf = (names: ReadonlyArray<string>) =>
  JSON.stringify({
    version: "1.3.0",
    packagesDir: ".lake/packages",
    packages: A.map(names, (name) => ({
      type: "git",
      name,
      rev: "0",
      url: "https://example.invalid/pkg",
      manifestFile: "lake-manifest.json",
      subDir: null,
    })),
    name: "root",
    lakeDir: ".lake",
    fixedToolchain: false,
  });
const symRoot = (
  tmp: string,
  cache: string,
  manifest: ReadonlyArray<string>
) => {
  const root = join(tmp, "r");
  fs.mkdirSync(join(root, ".lake"), { recursive: true });
  fs.symlinkSync(cache, join(root, ".lake", "packages"), "dir");
  T.F.wf(
    join(root, "lakefile.toml"),
    'name = "root"\n[[lean_lib]]\nname = "Root"\nthis is invalid\n'
  );
  T.F.wf(join(root, "lake-manifest.json"), manifestOf(manifest));
  return root;
};

describe("@proofseam/core/witness manifest guillemets and symlinked packages", () => {
  it.live(
    "accepts guillemet manifest names through symlinked .lake/packages",
    () =>
      T.F.withTempDir("psw-guil-", (tmp) =>
        E.gen(function* () {
          const cache = join(tmp, "cache");
          const pkg = join(cache, "lean-svm");
          T.F.wf(
            join(pkg, "lakefile.toml"),
            'name = "lean-svm"\n[[lean_lib]]\nname = "LeanSVM"\n'
          );
          mkOL(pkg, "LeanSVM", "def LeanSVM.x : Nat := 7\n");
          const root = symRoot(tmp, cache, ["«lean-svm»"]);
          const src = "import LeanSVM\ndef use : Nat := LeanSVM.x\n";
          const r = yield* run(src, src, root);
          eq(`${r.mode}/${T.sum(r)}`, "lake/REFACTOR_ONLY/false");
        })
      )
  );
  it.live(
    "rejects undeclared and traversal packages under symlinked .lake/packages",
    () =>
      T.F.withTempDir("psw-symlink-", (tmp) =>
        E.gen(function* () {
          const cache = join(tmp, "cache");
          const pkg = join(cache, "lean-svm");
          T.F.wf(
            join(pkg, "lakefile.toml"),
            'name = "lean-svm"\n[[lean_lib]]\nname = "LeanSVM"\n'
          );
          mkOL(pkg, "LeanSVM", "def LeanSVM.x : Nat := 7\n");
          const evil = join(cache, "evil");
          T.F.wf(
            join(evil, "lakefile.toml"),
            'name = "evil"\n[[lean_lib]]\nname = "Evil"\n'
          );
          mkOL(evil, "Evil", "def Evil.x : Nat := 1\n");
          const evilOut = join(evil, ".lake/build/lib/lean");
          T.F.wf(join(evilOut, "secret"), "CANARY_EVIL");
          const root = symRoot(tmp, cache, ["«lean-svm»", "«../escape»"]);
          const escape = join(root, ".lake/escape");
          T.F.wf(join(escape, "lakefile.toml"), 'name = "esc"\n');
          mkOL(escape, "Esc", "def Esc.x : Nat := 1\n");
          const escapeOut = join(escape, ".lake/build/lib/lean");
          T.F.wf(join(escapeOut, "secret"), "CANARY_ESCAPE");
          const attacks = [
            [`import Evil\ndef use : Nat := Evil.x\n`, evilOut],
            [`import Esc\ndef use : Nat := Esc.x\n`, escapeOut],
          ] as const;
          for (const [head, sec] of attacks) {
            const ex = yield* E.exit(run("def use : Nat := 1\n", head, root));
            eq(fw(ex, "Lean failed") && noCan(ex), true, sec);
          }
        })
      )
  );
  it.live("rejects package outputs escaping their resolved package root", () =>
    T.F.withTempDir("psw-pkgout-", (tmp) =>
      E.gen(function* () {
        const cache = join(tmp, "cache");
        const pkg = join(cache, "dep");
        const other = join(cache, "other");
        T.F.wf(
          join(pkg, "lakefile.toml"),
          'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
        );
        fs.mkdirSync(join(pkg, ".lake/build/lib"), { recursive: true });
        fs.mkdirSync(other, { recursive: true });
        fs.symlinkSync(other, join(pkg, ".lake/build/lib/lean"), "dir");
        mkOL(pkg, "Dep", "def Dep.x : Nat := 1\n");
        T.F.wf(join(other, "secret"), "CANARY_OTHER");
        const root = symRoot(tmp, cache, ["«dep»"]);
        const head = "import Dep\ndef use : Nat := Dep.x\n";
        const ex = yield* E.exit(run("def use : Nat := 1\n", head, root));
        eq(fw(ex, "Lean failed") && noCan(ex));
      })
    )
  );
});
