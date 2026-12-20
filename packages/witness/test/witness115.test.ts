import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const DRIVER = fileURLToPath(new URL("../src/driver.lean", import.meta.url));
const sysroot = () =>
  fs.realpathSync.native(
    join(
      process.env.ELAN_HOME ?? join(homedir(), ".elan"),
      "toolchains",
      T.TC_DIR
    )
  );
const leanBin = () => join(sysroot(), "bin", "lean");
const DriverOut = Schema.fromJsonString(
  Schema.Struct({
    version: Schema.String,
    findings: Schema.Array(W.DeclFinding),
    baseTheorems: Schema.Record(Schema.String, Schema.String),
    headTheorems: Schema.Record(Schema.String, Schema.String),
  })
);
const decodeDriver = Schema.decodeUnknownSync(DriverOut);
const LAKE_CFG = 'name = "libdemo"\n[[lean_lib]]\nname = "Lib"\n';
const baseA =
  "namespace Lib\ndef baseVal : Nat := 1\ntheorem base_ok : baseVal = 1 := rfl\nend Lib\n";

describe("Issue #115 multi-file Lake witness regressions", () => {
  it.live("avoids base fallback contamination when head adds modules", () =>
    T.F.withTempDir("psw115-add-", (dir) =>
      E.gen(function* () {
        const [b1, h1, b2, h2] = [
          join(dir, "b1"),
          join(dir, "h1"),
          join(dir, "b2"),
          join(dir, "h2"),
        ];
        T.F.wf(join(b1, "Lib/A.lean"), baseA);
        T.F.writeLakeProject(h1, LAKE_CFG, [
          [
            "Lib/A.lean",
            "namespace Lib\ndef baseVal : Nat := 1\ndef headOnly : Nat := 42\ntheorem base_ok : baseVal = 1 := rfl\nend Lib\n",
          ],
          [
            "Lib/Added.lean",
            "import Lib.A\nnamespace Lib\ntheorem added_ok : headOnly = 42 := rfl\nend Lib\n",
          ],
        ]);
        T.F.wf(join(b2, "Lib/A.lean"), baseA);
        T.F.writeLakeProject(h2, LAKE_CFG, [
          ["Lib/A.lean", baseA],
          [
            "Lib/Added.lean",
            "import Lib.A\nnamespace Lib\ntheorem added_ok : baseVal = 1 := rfl\nend Lib\n",
          ],
        ]);
        const [rAdd, rAddShared] = yield* E.all(
          [
            W.diffLeanSpecs({ basePath: b1, headPath: h1, projectDir: h1 }),
            W.diffLeanSpecs({ basePath: b2, headPath: h2, projectDir: h2 }),
          ],
          { concurrency: 2 }
        );
        assert.strictEqual(rAdd.mode, "lake");
        assert.strictEqual(rAdd.verdict, "SPEC_CHANGED");
        assert.isFalse(rAdd.blocking);
        assert.strictEqual(
          T.F.finding(rAdd, "Lib.added_ok")?.direction,
          "added"
        );
        assert.isUndefined(T.F.finding(rAdd, "Lib.base_ok"));
        assert.strictEqual(rAddShared.verdict, "SPEC_CHANGED");
        assert.isFalse(rAddShared.blocking);
        assert.strictEqual(
          T.F.finding(rAddShared, "Lib.added_ok")?.direction,
          "added"
        );
        assert.isUndefined(T.F.finding(rAddShared, "Lib.base_ok"));
      })
    )
  );

  it.live(
    "reports removed directory modules without head fallback contamination",
    () =>
      T.F.withTempDir("psw115-rem-", (dir) =>
        E.gen(function* () {
          const [b3, h3] = [join(dir, "b3"), join(dir, "h3")];
          T.F.writeLakeProject(b3, LAKE_CFG, [
            ["Lib/A.lean", baseA],
            [
              "Lib/Removed.lean",
              "import Lib.A\nnamespace Lib\ntheorem removed_ok : baseVal = 1 := rfl\nend Lib\n",
            ],
          ]);
          T.F.wf(join(h3, "Lib/A.lean"), baseA);
          const rRem = yield* W.diffLeanSpecs({
            basePath: b3,
            headPath: h3,
            projectDir: b3,
          });
          assert.strictEqual(rRem.verdict, "SILENT_WEAKENING");
          assert.isTrue(rRem.blocking);
          assert.strictEqual(
            T.F.finding(rRem, "Lib.removed_ok")?.direction,
            "removed"
          );
          assert.isUndefined(T.F.finding(rRem, "Lib.base_ok"));
        })
      )
  );

  it.live(
    "resolves unchanged sibling modules inside a shared namespace via split-root overlay",
    () =>
      T.F.withTempDir("psw115-ns-", (dir) =>
        E.gen(function* () {
          const [bD, hD] = [join(dir, "b"), join(dir, "h")];
          const baseMod =
            "namespace Lib\ndef step (x : Nat) : Nat := x + 1\ntheorem step_ge (x : Nat) : step x ≥ x := by unfold step; omega\nend Lib\n";
          T.F.wf(join(bD, "Lib/Base.lean"), baseMod);
          T.F.wf(
            join(bD, "Lib/Spec.lean"),
            "import Lib.Base\nnamespace Lib\ntheorem spec_ok (x : Nat) : step x = x + 1 := rfl\nend Lib\n"
          );
          T.F.writeLakeProject(hD, LAKE_CFG, [
            ["Lib/Base.lean", baseMod],
            [
              "Lib/Spec.lean",
              "import Lib.Base\nnamespace Lib\ntheorem spec_ok (x : Nat) : step x ≥ x := by unfold step; omega\nend Lib\n",
            ],
          ]);
          const rep = yield* W.diffLeanSpecs({
            basePath: bD,
            headPath: hD,
            projectDir: hD,
          });
          assert.strictEqual(rep.mode, "lake");
          assert.strictEqual(rep.verdict, "SILENT_WEAKENING");
          assert.isTrue(rep.blocking);
          assert.strictEqual(
            T.F.finding(rep, "Lib.spec_ok")?.direction,
            "weaker"
          );
          assert.isUndefined(T.F.finding(rep, "Lib.step_ge"));
        })
      )
  );

  it.live(
    "omits theorem maps from diff-mode driver JSON while keeping them in --hashes mode",
    () =>
      E.gen(function* () {
        const src =
          "def f (x : Nat) : Nat := x + 1\ntheorem keep (x : Nat) : f x = x + 1 := rfl\n";
        const rep = yield* W.diffLeanSpecs({
          baseSource: src,
          headSource: src,
        });
        assert.strictEqual(rep.verdict, "REFACTOR_ONLY");
        const imm = yield* W.verifyStatementImmutability({
          baseSource: src,
          headSource: src,
        });
        assert.isTrue(imm.immutable);
        assert.strictEqual(imm.checkedCount, 1);

        const sr = sysroot();
        const drvSrc = fs.readFileSync(DRIVER, "utf8");
        const digest = createHash("sha256")
          .update(`${sr}\0${drvSrc}`)
          .digest("hex");
        const drv = join(
          homedir(),
          ".cache/proofseam-witness",
          `drv-${Str.slice(0, 16)(digest)}`
        );
        const dir = fs.mkdtempSync(join(tmpdir(), "psw115-drv-"));
        try {
          const [bD, hD] = [join(dir, "b"), join(dir, "h")];
          for (const d of [bD, hD]) {
            const lf = join(d, "_PSMod.lean");
            const of = join(d, "_PSMod.olean");
            T.F.wf(lf, src);
            execFileSync(leanBin(), ["-R", d, "-o", of, lf]);
          }
          const env = {
            ...process.env,
            LEAN_SYSROOT: sr,
            LEAN_PATH: join(sr, "lib/lean"),
          };
          const runDrv = (args: ReadonlyArray<string>, nonce: string) => {
            const out = execFileSync(drv, [...args], {
              input: `${nonce}\n_PSMod\n_PSMod\n`,
              encoding: "utf8",
              env,
            });
            const pfx = `PSW:${nonce}:`;
            const hit = A.filter(Str.split("\n")(out), Str.startsWith(pfx))[0];
            assert.isDefined(hit);
            return decodeDriver(Str.slice(pfx.length)(hit));
          };
          const diffOut = runDrv([bD, hD], "11111111");
          assert.deepStrictEqual(Rec.keys(diffOut.baseTheorems), []);
          assert.deepStrictEqual(Rec.keys(diffOut.headTheorems), []);
          const hashOut = runDrv(["--hashes", bD, hD], "22222222");
          assert.include(Rec.keys(hashOut.baseTheorems), "keep");
          assert.include(Rec.keys(hashOut.headTheorems), "keep");
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      })
  );

  it.live(
    "forwards CLI --timeout and preserves structured compile and timeout diagnostics",
    () =>
      T.F.withTempDir("psw115-diag-", (dir) =>
        E.gen(function* () {
          const [fA, fB] = [join(dir, "a.lean"), join(dir, "b.lean")];
          const okSrc = "theorem ok : 1 = 1 := rfl\n";
          T.F.wf(fA, okSrc);
          T.F.wf(fB, okSrc);
          const cliDiff = yield* runCli([fA, fB, "--timeout", "60000"]);
          assert.strictEqual(cliDiff.exitCode, 0);
          assert.strictEqual(cliDiff.report?.verdict, "REFACTOR_ONLY");
          const cliImm = yield* runCli([
            fA,
            fB,
            "--immutability",
            "--timeout=60000",
          ]);
          assert.strictEqual(cliImm.exitCode, 0);
          assert.isTrue(cliImm.immutReport?.immutable);

          const [bDir, hDir] = [join(dir, "bdir"), join(dir, "hdir")];
          T.F.wf(join(bDir, "Lib/Broken.lean"), "def broken : Nat := 1\n");
          T.F.wf(
            join(hDir, "Lib/Broken.lean"),
            "def broken : Nat := missingIdentifier\n"
          );
          const compEx = yield* E.exit(
            W.diffLeanSpecs({ basePath: bDir, headPath: hDir })
          );
          const compMsg = T.witnessErrMsg(compEx);
          assert.include(compMsg, "Lean failed");
          assert.include(compMsg, "compile Lib.Broken");
          assert.include(compMsg, "missingIdentifier");
          assert.isFalse(Str.includes("(deny default)")(compMsg));
          assert.isFalse(Str.includes("proofseam-witness-run")(compMsg));

          const toEx = yield* E.exit(
            W.diffLeanSpecs({
              baseSource: "def x : Nat := 1\n",
              headSource: "def x : Nat := 2\n",
              timeoutMs: 1,
            })
          );
          const toMsg = T.witnessErrMsg(toEx);
          assert.include(toMsg, "Lean failed");
          assert.include(toMsg, "timed out after 1ms");
        })
      )
  );

  it.live("resolves explicit Lake dependencies cached under ~/.cache", () =>
    E.gen(function* () {
      const cacheRoot = join(homedir(), ".cache");
      fs.mkdirSync(cacheRoot, { recursive: true });
      const cacheDep = fs.mkdtempSync(join(cacheRoot, "psw115-"));
      const dir = fs.mkdtempSync(join(tmpdir(), "psw115-cache-"));
      try {
        T.F.wf(
          join(cacheDep, "lakefile.toml"),
          'name = "extcache"\n[[lean_lib]]\nname = "ExtCache"\n'
        );
        const lf = join(cacheDep, "ExtCache.lean");
        const of = join(cacheDep, ".lake/build/lib/lean/ExtCache.olean");
        T.F.wf(lf, "def ExtCache.val : Nat := 7\n");
        fs.mkdirSync(join(of, ".."), { recursive: true });
        execFileSync(leanBin(), ["-R", cacheDep, "-o", of, lf]);

        const proj = join(dir, "proj");
        T.F.writeLakeProject(
          proj,
          `name = "root"\n[[require]]\nname = "extcache"\npath = ${JSON.stringify(cacheDep)}\n[[lean_lib]]\nname = "Root"\n`
        );
        const rep = yield* W.diffLeanSpecs({
          baseSource:
            "import ExtCache\ndef f (x : Nat) : Nat := x + ExtCache.val\ntheorem t (x : Nat) : f x = x + 7 := rfl\n",
          headSource:
            "import ExtCache\ndef f (x : Nat) : Nat := x + ExtCache.val\ntheorem t (x : Nat) (_ : x ≥ 10) : f x = x + 7 := rfl\n",
          projectDir: proj,
        });
        assert.strictEqual(rep.mode, "lake");
        assert.strictEqual(rep.verdict, "SILENT_WEAKENING");
        assert.isTrue(rep.blocking);
      } finally {
        fs.rmSync(cacheDep, { recursive: true, force: true });
        fs.rmSync(dir, { recursive: true, force: true });
      }
    })
  );

  it.live(
    "gates head-side compile metaprograms before they touch shared dependency oleans",
    () =>
      T.F.withTempDir("psw115-ro-", (dir) =>
        E.gen(function* () {
          const [bDir, hFail] = [join(dir, "b"), join(dir, "h-fail")];
          const specBase =
            "import Lib.Base\nnamespace Lib\ntheorem spec_ok : baseVal = 1 := rfl\nend Lib\n";
          T.F.wf(join(bDir, "Lib/Base.lean"), baseA);
          T.F.wf(join(bDir, "Lib/Spec.lean"), specBase);

          T.F.wf(join(hFail, "lakefile.toml"), LAKE_CFG);
          T.F.wf(join(hFail, "lean-toolchain"), T.TC_FILE);
          T.F.wf(join(hFail, "Lib/Base.lean"), baseA);
          T.F.wf(
            join(hFail, "Lib/Spec.lean"),
            'import Lib.Base\n#eval show IO Unit from do\n  let hDir := ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":" |>.head!\n  IO.FS.writeBinFile (System.FilePath.mk hDir / "Lib" / "Base.olean") (ByteArray.mk #[0])\nnamespace Lib\ntheorem spec_ok : baseVal = 1 := rfl\nend Lib\n'
          );
          const rep = yield* W.diffLeanSpecs({
            basePath: bDir,
            headPath: hFail,
            projectDir: hFail,
          });
          assert.strictEqual(rep.verdict, "SILENT_WEAKENING");
          assert.isTrue(rep.blocking);
          assert.match(
            T.F.finding(rep, "_PSMod")?.detail ?? "",
            /#eval in head Lib\.Spec/
          );
        })
      )
  );

  it.live(
    "materializes module-system artifacts on shared unchanged modules",
    () =>
      T.F.withTempDir("psw115-ir-", (dir) =>
        E.gen(function* () {
          const [bDir, hDir] = [join(dir, "b"), join(dir, "h")];
          const baseMod =
            "module\nnamespace Lib\n@[expose] public def compute (n : Nat) : Nat := n + 1\nend Lib\n";
          T.F.wf(join(bDir, "Lib/Base.lean"), baseMod);
          T.F.wf(
            join(bDir, "Lib/Spec.lean"),
            "import Lib.Base\n#check Lib.compute\nnamespace Lib\ntheorem spec_ok (x : Nat) : compute x = x + 1 := rfl\nend Lib\n"
          );
          T.F.wf(join(hDir, "lakefile.toml"), LAKE_CFG);
          T.F.wf(join(hDir, "lean-toolchain"), T.TC_FILE);
          T.F.wf(join(hDir, "Lib/Base.lean"), baseMod);
          T.F.wf(
            join(hDir, "Lib/Spec.lean"),
            "import Lib.Base\n#check Lib.compute\nnamespace Lib\ntheorem spec_ok (x : Nat) : compute x ≥ x := by unfold compute; omega\nend Lib\n"
          );
          const rep = yield* W.diffLeanSpecs({
            basePath: bDir,
            headPath: hDir,
            projectDir: hDir,
          });
          assert.strictEqual(rep.mode, "lake");
          assert.strictEqual(rep.verdict, "SILENT_WEAKENING");
          assert.isTrue(rep.blocking);
          assert.strictEqual(
            T.F.finding(rep, "Lib.spec_ok")?.direction,
            "weaker"
          );
        })
      )
  );
});
