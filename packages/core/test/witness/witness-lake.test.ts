import * as fs from "node:fs";
import { dirname, join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import { H, LR_DECOYS, lakeEnv, noCan, sp, stop, sum } from "./helpers.ts";

const {
  diff,
  diffPaths: dP,
  eq,
  finding,
  fw,
  mkOlean,
  rows,
  wf,
  withTempDir,
} = H;
const dEx = (b: string, h: string, d: string) => E.exit(diff(b, h, d));
const c2 = { concurrency: 2 } as const;
const escFx = (tmp: string) => {
  const P = (x: string) => join(tmp, x);
  const [sec, esc] = [P("sec"), P("e")];
  const escS = join(esc, ".lake/build/lib/lean/s");
  wf(join(sec, "s"), "CANARY_ESC");
  wf(escS, "CANARY_ESC");
  wf(join(esc, "lakefile.toml"), 'name = "esc"\n[[lean_lib]]\nname = "Esc"\n');
  const lib = (n: string, x = "") =>
    wf(
      join(tmp, n, "lakefile.toml"),
      `name = "${n}"\n${x ? `leanLibDir = ${JSON.stringify(x)}\n` : ""}[[lean_lib]]\nname = "${n}"\n`
    );
  const lnk = (n: string, x: string) => {
    lib(n);
    fs.mkdirSync(join(tmp, n, ".lake/build/lib"), { recursive: true });
    fs.symlinkSync(x, join(tmp, n, ".lake/build/lib/lean"), "dir");
  };
  return { P, sec, escS, lib, lnk };
};
const lakeCfg = (k: "toml" | "lean", deps: ReadonlyArray<string>) => {
  const rs = A.join(
    A.map(deps, (v) => {
      const [n, x = ""] = Str.split(":")(v);
      return k === "toml"
        ? `[[require]]\nname = "${n}"\npath = "${x}" # local`
        : `require "scope" / "${n}" from "${x}"`;
    }),
    "\n"
  );
  return k === "toml"
    ? `name = "root"\n${rs}\n[[lean_lib]]\nname = "Root"\n`
    : `import Lake\nopen Lake DSL\npackage root\n${rs}\nlean_lib Root\n`;
};
const mkPkg = (d: string, n: string, lib: string, v = 1, ex = "") => {
  wf(
    join(d, "lakefile.toml"),
    `name = "${n}"\n${ex}[[lean_lib]]\nname = "${lib}"\n`
  );
  mkOlean(d, lib, `def ${lib}.x : Nat := ${v}\n`);
};
const symRoot = (tmp: string, cache: string, names: ReadonlyArray<string>) => {
  const root = join(tmp, "r");
  fs.mkdirSync(join(root, ".lake"), { recursive: true });
  fs.symlinkSync(cache, join(root, ".lake", "packages"), "dir");
  wf(
    join(root, "lakefile.toml"),
    'name = "root"\n[[lean_lib]]\nname = "Root"\nthis is invalid\n'
  );
  wf(
    join(root, "lake-manifest.json"),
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
    })
  );
  return root;
};
const lakeCase = (k: "toml" | "lean") =>
  withTempDir(`psw72-${k}-`, (dir) =>
    E.gen(function* () {
      const P = (x: string) => join(dir, x);
      const [root, b, h, b2, h2, sh, adup] = [
        P("r"),
        P("b"),
        P("h"),
        P("bs"),
        P("hs"),
        P("s"),
        P("a"),
      ];
      fs.mkdirSync(h, { recursive: true });
      mkPkg(sh, "s", "S", 7, 'buildDir = "custom-build"\n');
      mkPkg(join(root, "z"), "z", "D");
      mkPkg(adup, "a", "D");
      fs.renameSync(join(sh, ".lake/build"), join(sh, "custom-build"));
      fs.mkdirSync(join(root, ".lake/packages"), { recursive: true });
      fs.symlinkSync(sh, join(root, ".lake/packages/s"), "dir");
      wf(join(dir, "lakefile.toml"), 'name = "parent"\n');
      wf(
        join(root, `lakefile.${k}`),
        lakeCfg(k, sp("parent:.. s:.lake/packages/s z:z a:../a"))
      );
      lakeEnv(root);
      const store = join(dir, "lakestore");
      fs.renameSync(join(root, ".lake"), store);
      fs.symlinkSync(store, join(root, ".lake"), "dir");
      const u = (v: string) =>
        `import Legacy\ntheorem stale_ok : Legacy.x = 1 := rfl\ndef zed : Nat := ${v}\n`;
      wf(
        join(b, "Legacy.lean"),
        "import S\nimport D\ndef Legacy.x : Nat := 1\ntheorem legacy_ok : Legacy.x = 1 := rfl\ntheorem use_ok : S.x = 7 := rfl\ntheorem dup_ok : D.x = 1 := rfl\n"
      );
      wf(join(b2, "Use.lean"), u("1"));
      wf(join(h2, "Use.lean"), u("2"));
      const link = join(dir, "rootlink");
      fs.symlinkSync(root, link, "dir");
      const cased = join(dirname(root), "R");
      const [r1, r2] = yield* E.all(
        [
          dP(b, h, link),
          dP(b, h, fs.existsSync(cased) ? cased : fs.realpathSync(root)),
        ],
        c2
      );
      mkOlean(
        root,
        "Legacy",
        "def Legacy.x : Nat := 1\ntheorem legacy_ok : Legacy.x = 1 := rfl\n"
      );
      fs.rmSync(join(root, "Legacy.lean"));
      mkOlean(adup, "D", "def D.x : Nat := 2\n");
      const [bad, amb] = yield* E.all(
        [
          E.exit(dP(b2, h2, root, [join(root, ".lake/build/lib/lean")])),
          E.exit(dP(b, h, root)),
        ],
        c2
      );
      const lw = "lake/SILENT_WEAKENING/true/theorem removed";
      assert.deepStrictEqual(
        A.map(
          [r1, r2],
          (r) => `${r.mode}/${sum(r)}/${finding(r, "legacy_ok")?.detail}`
        ),
        [lw, lw]
      );
      eq(fw(bad, "Lean failed") && fw(amb, "Ambiguous module D"));
    })
  );

describe("@proofseam/core/witness Lake mounts & ownership", () => {
  it.live(
    "rejects escaped mounts through dependency outputs, invalid configs, and external packagesDir",
    () =>
      withTempDir("psw-test-", (tmp) =>
        E.gen(function* () {
          const { P, sec, escS, lib, lnk } = escFx(tmp);
          const [root, ok, hid, br] = [P("r"), P("o"), P("h"), P("br")];
          const stale = join(root, "stale");
          lib("p", "/");
          lnk("w", sec);
          lnk("v", stale);
          mkPkg(ok, "ok", "Ok", 1, 'buildDir = "custom-build"\n');
          fs.renameSync(join(ok, ".lake/build"), join(ok, "custom-build"));
          wf(
            join(root, "lakefile.lean"),
            `import Lake\nopen Lake DSL\n${A.join(A.take(LR_DECOYS, 3), "\n")}\npackage root\nrequire "scope" / "p" from "../p"\nrequire "scope" / "w" from "../w"\nrequire "scope" / "v" from "../v"\nrequire "scope" / "ok" from "../o"\nlean_lib Root\n`
          );
          mkOlean(join(tmp, "sg"), "Stale", "def Stale.x : Nat := 1\n");
          fs.renameSync(join(tmp, "sg/.lake/build/lib/lean"), stale);
          lakeEnv(root);
          const [pc, base] = [
            "import Ok\ndef a : Nat := Ok.x\n",
            'def a : String := "base"\n',
          ];
          const [rOk, bads] = yield* E.all(
            [
              diff(pc, `${pc}\n`, root),
              E.forEach(
                [
                  `import Ok\ndef a : String := include_str "${join(sec, "s")}"\n`,
                  `import Ok\ndef a : String := include_str "${escS}"\n`,
                  "import Stale\ndef a : Nat := Stale.x\n",
                ],
                (x) => dEx(base, x, root),
                c2
              ),
            ],
            c2
          );
          eq(rOk.mode === "lake" && A.every(bads, stop));
          mkOlean(hid, "H", "def H.x : Nat := 1\n");
          const hOut = join(br, "hout");
          fs.mkdirSync(br, { recursive: true });
          fs.renameSync(join(hid, ".lake/build/lib/lean"), hOut);
          lnk("h", hOut);
          lnk("pdp", sec);
          wf(
            join(br, "lakefile.lean"),
            `import Lake\nopen Lake DSL\n${A.join(LR_DECOYS, "\n")}\npackage bad\nrequire h from "../h"\nlean_lib Bad\nthis is invalid\n`
          );
          wf(
            join(P("tr"), "lakefile.toml"),
            'name = "tr"\na = """x""""\nb = \'\'\'x\'\'\'\'\nfake = """\n[[require]]\nname = "esc"\npath = "../e"\n"""\nfake2 = \'\'\'\n[[require]]\nname = "esc"\npath = "../e"\n\'\'\'\n[[lean_lib]]\nname = "Tr"\nthis is invalid\n'
          );
          wf(
            join(P("pt"), "lakefile.toml"),
            'name = "pt"\n[[lean_lib]]\nname = "Pt"\n[[require]]\nname = "esc"\npath = "../e"\nthis is invalid\n'
          );
          wf(
            join(P("pd2"), "lakefile.toml"),
            'name = "pd2"\npackagesDir = ".."\n'
          );
          wf(
            join(P("pdr"), "lakefile.toml"),
            'name = "pdr"\npackagesDir = "../sec"\n[[require]]\nname = "pdp"\npath = "../pdp"\n[[lean_lib]]\nname = "Pdr"\n'
          );
          const inc = `def a : String := include_str "${escS}"\n`;
          const [e4, e5, e6, ptR, pd2R, pdR] = yield* E.all(
            [
              dEx("import H\ndef a := 1\n", "import H\ndef a := 2\n", br),
              dEx(base, inc, br),
              dEx(base, inc, P("tr")),
              diff(base, inc, P("pt")),
              dEx(base, inc, P("pd2")),
              dEx(
                'def a := "base"\n',
                `def a : String := include_str "${join(sec, "s")}"\n`,
                P("pdr")
              ),
            ],
            { concurrency: 3 }
          );
          eq(
            Exit.isFailure(e4) &&
              A.every([e5, e6, pd2R, pdR], stop) &&
              A.every([e5, e6, pd2R], noCan) &&
              ptR.mode === "lake"
          );
        })
      )
  );

  it.live("blocks dependency elaborators reached from head code", () =>
    withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const [dep, root] = [join(tmp, "dep"), join(tmp, "r")];
        wf(
          join(dep, "lakefile.toml"),
          'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
        );
        mkOlean(
          dep,
          "Dep",
          'import Lean\nopen Lean Elab Term\nelab "zz" : term => return mkNatLit 1\nmacro "yy" : term => `(zz)\nmacro "nd" : tactic => `(tactic| native_decide)\nmacro "be" : term => `(by_elab return mkNatLit 1)\n'
        );
        wf(
          join(root, "lakefile.toml"),
          'name = "root"\n[[require]]\nname = "dep"\npath = "../dep"\n[[lean_lib]]\nname = "Root"\n'
        );
        lakeEnv(root);
        for (const [u = "", w = ""] of rows(
          [
            "def a : Nat := zz || dependency elaborator",
            "def a : Nat := yy || dependency elaborator",
            "def a : Nat := be || Lean.byElab via",
            "theorem a : 2 + 2 = 4 := by nd || Lean.Parser.Tactic.nativeDecide via",
          ],
          " || "
        )) {
          const r = yield* diff(
            "import Dep\ndef a : Nat := 1\n",
            `import Dep\n${u}\n`,
            root
          );
          eq(sum(r), "SILENT_WEAKENING/true");
          eq(Str.includes(w)(finding(r, "_PSMod")?.detail ?? ""), true, u);
        }
      })
    )
  );

  for (const k of ["toml", "lean"] as const)
    it.live(
      `owns Lake outputs across symlinks, casing, and repeats (${k})`,
      () => lakeCase(k)
    );
});

describe("@proofseam/core/witness manifest guillemets and symlinked packages", () => {
  it.live(
    "accepts guillemet names and rejects undeclared, traversal, and escaping packages",
    () =>
      withTempDir("psw-guil-", (tmp) =>
        E.gen(function* () {
          const [cache, evil] = [join(tmp, "cache"), join(tmp, "cache/evil")];
          mkPkg(join(cache, "lean-svm"), "lean-svm", "LeanSVM", 7);
          mkPkg(evil, "evil", "Evil");
          wf(join(evil, ".lake/build/lib/lean/secret"), "CANARY_EVIL");
          const root = symRoot(tmp, cache, ["«lean-svm»", "«../escape»"]);
          const esc = join(root, ".lake/escape");
          wf(join(esc, "lakefile.toml"), 'name = "esc"\n');
          mkOlean(esc, "Esc", "def Esc.x : Nat := 1\n");
          wf(join(esc, ".lake/build/lib/lean/secret"), "CANARY_ESCAPE");
          const ok = "import LeanSVM\ndef use : Nat := LeanSVM.x\n";
          const r = yield* diff(ok, ok, root);
          eq(`${r.mode}/${sum(r)}`, "lake/REFACTOR_ONLY/false");
          for (const [hd = "", tag = ""] of rows(
            [
              "import Evil\ndef use : Nat := Evil.x\n || evil",
              "import Esc\ndef use : Nat := Esc.x\n || escape",
            ],
            " || "
          )) {
            const ex = yield* dEx("def use : Nat := 1\n", hd, root);
            eq(fw(ex, "Lean failed") && noCan(ex), true, tag);
          }
          yield* withTempDir("psw-pkgout-", (t2) =>
            E.gen(function* () {
              const [c2d, pkg, oth] = [
                join(t2, "cache"),
                join(t2, "cache/dep"),
                join(t2, "cache/other"),
              ];
              wf(
                join(pkg, "lakefile.toml"),
                'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
              );
              fs.mkdirSync(join(pkg, ".lake/build/lib"), { recursive: true });
              fs.mkdirSync(oth, { recursive: true });
              fs.symlinkSync(oth, join(pkg, ".lake/build/lib/lean"), "dir");
              mkOlean(pkg, "Dep", "def Dep.x : Nat := 1\n");
              wf(join(oth, "secret"), "CANARY_OTHER");
              const ex = yield* dEx(
                "def use : Nat := 1\n",
                "import Dep\ndef use : Nat := Dep.x\n",
                symRoot(t2, c2d, ["«dep»"])
              );
              eq(fw(ex, "Lean failed") && noCan(ex));
            })
          );
        })
      )
  );
});
