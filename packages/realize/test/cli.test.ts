import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach, assert, describe, it } from "@effect/vitest";
import { sha256Digest } from "@proofseam/contract";
import { auditRustCrate, trimCargoWorkspaceToml } from "@proofseam/realize";
import {
  CrateAuditSummary,
  CrateVerifySummary,
  runCli,
} from "@proofseam/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../..", import.meta.url));
const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));
const LIB =
  "#![no_std]\n#![forbid(unsafe_code)]\npub fn add(a: u64, b: u64) -> u64 {\n    a.wrapping_add(b)\n}\n";
const TESTS =
  "#[cfg(test)]\nmod tests {\n    extern crate std;\n    use std::vec::Vec;\n    #[test]\n    fn adds() {\n        let v: Vec<u64> = Vec::new();\n        assert_eq!(super::add(1, 0), 1 + v.len() as u64);\n    }\n}\n";
const pkg = (name: string) => `[package]\nname = "${name}"\nedition = "2024"\n`;
const OUTSIDE_FN = "pub fn leaked_secret_fn() -> u64 {\n    7\n}\n";

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});
const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-cli-")));
  roots.push(root);
  for (const [rel, text] of R.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};
const crate = (dir: string, name: string, lib = LIB) => ({
  [`${dir}/Cargo.toml`]: pkg(name),
  [`${dir}/src/lib.rs`]: lib,
});
const snapshot = (root: string): ReadonlyArray<string> =>
  A.sort(
    A.map(
      fs.readdirSync(root, { recursive: true, encoding: "utf8" }),
      (rel) => {
        const st = fs.lstatSync(join(root, rel));
        return `${rel}:${String(st.size)}:${String(st.mtimeMs)}`;
      }
    ),
    Order.String
  );

const run = (args: ReadonlyArray<string>) => E.exit(runCli(args));
const ok = E.fnUntraced(function* (args: ReadonlyArray<string>) {
  const ex = yield* run(args);
  if (Exit.isFailure(ex)) return assert.fail(`expected success: ${String(ex)}`);
  return ex.value;
});
const errorOf = E.fnUntraced(function* (args: ReadonlyArray<string>) {
  const ex = yield* run(args);
  if (Exit.isSuccess(ex)) return assert.fail("expected failure");
  return String(ex.cause);
});
const audit = (out: string) =>
  S.decodeSync(S.fromJsonString(CrateAuditSummary))(out);
const first = (out: string) => {
  const c = audit(out).crates[0];
  return c ?? assert.fail("missing crate report");
};
const bin = (args: ReadonlyArray<string>) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd: REPO,
    timeout: 30_000,
  });

describe("proofseam-realize CLI usage", () => {
  it.effect("prints help with exit 0 and rejects bad usage", () =>
    E.gen(function* () {
      for (const h of [["--help"], ["-h"], ["audit", "--help"]]) {
        const r = yield* ok(h);
        assert.strictEqual(r.exitCode, 0);
        assert.isTrue(Str.includes("proofseam-realize audit")(r.output));
      }
      const bad = [
        [],
        ["bogus"],
        ["audit", "--bogus"],
        ["audit", ".", "--json", "--json"],
        ["audit", ".", "--json", "--markdown"],
        ["audit", "a", "b"],
        ["audit", ".", "--cwd"],
        ["audit", "--cwd", tree({})],
        ["audit", "missing-dir", "--cwd", tree({})],
        ["verify", "--request", "x.json"],
        ["verify", "."],
      ];
      for (const args of bad) {
        const ex = yield* run(args);
        assert.isTrue(Exit.isFailure(ex), A.join(args, " "));
      }
      const r = bin(["audit"]);
      assert.strictEqual(r.status, 1);
      assert.isTrue(Str.includes("realize: ")(r.stderr));
    })
  );
});

describe("proofseam-realize audit", () => {
  it.effect("passes a clean crate, deterministically, without writing", () =>
    E.gen(function* () {
      const root = tree(crate("c", "fixture_ok"));
      const before = snapshot(root);
      const args = ["audit", "c", "--cwd", root, "--json"];
      const [a, b] = [yield* ok(args), yield* ok(args)];
      assert.strictEqual(a.exitCode, 0);
      assert.strictEqual(a.output, b.output);
      assert.isFalse(Str.includes(tmpdir())(a.output));
      const s = audit(a.output);
      assert.deepStrictEqual(
        [s.ok, s.blocking, s.mode, s.crates.length],
        [true, false, "advisory", 1]
      );
      const c = first(a.output);
      assert.deepStrictEqual(
        [c.crate, c.crateName, c.verdict, c.edition, c.workspaceRoot],
        ["c", "fixture_ok", "pass", "2024", null]
      );
      assert.deepStrictEqual(c.targetFunctions, ["add"]);
      assert.isTrue(Str.startsWith("sha256:")(c.crateSourceHash ?? ""));
      assert.deepStrictEqual(snapshot(root), before);
      const g = yield* ok(["audit", "c", "--cwd", root, "--gate"]);
      assert.strictEqual(g.exitCode, 0);
      assert.isTrue(Str.includes("audit: c (fixture_ok) pass")(g.output));
    })
  );

  it.effect("needs --exclude-cfg-test for std-using cfg(test) items", () =>
    E.gen(function* () {
      const root = tree(crate("t", "fixture_t", `${LIB}${TESTS}`));
      const base = ["audit", "t", "--cwd", root, "--json"];
      const off = first((yield* ok(base)).output);
      assert.strictEqual(off.verdict, "rejected");
      const on = first((yield* ok([...base, "--exclude-cfg-test"])).output);
      assert.strictEqual(on.verdict, "pass");
      assert.isTrue(on.options.excludeCfgTest);
      assert.deepStrictEqual(on.functions, ["add"]);
    })
  );

  it.effect("needs --trim-workspace for unselected workspace members", () =>
    E.gen(function* () {
      const root = tree({
        "Cargo.toml": '[workspace]\nmembers = ["k", "extra"]\nresolver = "3"\n',
        ...crate("k", "fixture_k"),
        ...crate("extra", "extra"),
      });
      const base = ["audit", "k", "--cwd", root, "--json"];
      const off = first((yield* ok(base)).output);
      assert.deepStrictEqual(
        [off.verdict, off.workspaceRoot, off.workspaceTrimmed],
        ["rejected", ".", false]
      );
      const on = first((yield* ok([...base, "--trim-workspace"])).output);
      assert.deepStrictEqual(
        [on.verdict, on.workspaceRoot, on.workspaceTrimmed],
        ["pass", ".", true]
      );
      const both = first(
        (yield* ok([...base, "--trim-workspace", "--exclude-cfg-test"])).output
      );
      assert.strictEqual(both.verdict, "pass");
      const trimmed = trimCargoWorkspaceToml({
        toml: '[workspace]\nmembers = ["k", "extra"]\nresolver = "3"\n',
        selectedPaths: ["k"],
      });
      const pre = tree({
        "Cargo.toml": trimmed ?? assert.fail("trim refused"),
        ...crate("k", "fixture_k"),
      });
      const staged = first(
        (yield* ok(["audit", "k", "--cwd", pre, "--json"])).output
      );
      assert.deepStrictEqual(
        [staged.verdict, staged.workspaceTrimmed, staged.crateSourceHash],
        ["pass", false, on.crateSourceHash]
      );
    })
  );

  it.effect(
    "gates rejected crates with exit 2 and stays advisory otherwise",
    () =>
      E.gen(function* () {
        const root = tree(
          crate("r", "fixture_r", "pub fn f() -> u64 {\n    1\n}\n")
        );
        const adv = yield* ok(["audit", "r", "--cwd", root]);
        assert.strictEqual(adv.exitCode, 0);
        assert.isTrue(Str.includes("blocking: false")(adv.output));
        const gate = yield* ok([
          "audit",
          "r",
          "--cwd",
          root,
          "--gate",
          "--json",
        ]);
        assert.strictEqual(gate.exitCode, 2);
        const s = audit(gate.output);
        assert.deepStrictEqual([s.ok, s.blocking], [false, true]);
        assert.isNotEmpty(s.crates[0]?.issues ?? []);
        const md = yield* ok([
          "audit",
          "r",
          "--cwd",
          root,
          "--markdown",
          "--gate",
        ]);
        assert.strictEqual(md.exitCode, 2);
        assert.isTrue(
          Str.startsWith("### Proofseam Crate Audit: `REJECTED` (BLOCK)")(
            md.output
          )
        );
        assert.isTrue(
          Str.includes("| `r` | `fixture_r` | `rejected` |")(md.output)
        );
        const p = bin(["audit", "r", "--cwd", root, "--gate"]);
        assert.strictEqual(p.status, 2);
        const empty = tree({
          "e/Cargo.toml": pkg("fixture_e"),
          "e/src/lib.rs": "#![no_std]\n#![forbid(unsafe_code)]\n",
        });
        const none = first(
          (yield* ok(["audit", "e", "--cwd", empty, "--json"])).output
        );
        assert.deepStrictEqual(none.issues, [
          "NO_TARGET_FUNCTION: no valid Rust target function",
        ]);
      })
  );

  it.effect("refuses symlink escapes fail-closed without reading outside", () =>
    E.gen(function* () {
      const out = tree(crate("o", "outside", `${LIB}${OUTSIDE_FN}`));
      const cases: ReadonlyArray<
        readonly [string, (root: string) => void, string]
      > = [
        [
          "src dir",
          (root) => {
            fs.writeFileSync(join(root, "c/Cargo.toml"), pkg("fixture_c"));
            fs.symlinkSync(join(out, "o/src"), join(root, "c/src"));
          },
          "Symlink rejected: src",
        ],
        [
          "src file",
          (root) => {
            fs.writeFileSync(join(root, "c/Cargo.toml"), pkg("fixture_c"));
            fs.mkdirSync(join(root, "c/src"));
            fs.writeFileSync(join(root, "c/src/lib.rs"), `${LIB}pub mod x;\n`);
            fs.symlinkSync(join(out, "o/src/lib.rs"), join(root, "c/src/x.rs"));
          },
          "Symlink rejected: src/x.rs",
        ],
        [
          "Cargo.toml",
          (root) => {
            fs.mkdirSync(join(root, "c/src"));
            fs.writeFileSync(join(root, "c/src/lib.rs"), LIB);
            fs.symlinkSync(
              join(out, "o/Cargo.toml"),
              join(root, "c/Cargo.toml")
            );
          },
          "Symlink rejected: Cargo.toml",
        ],
        [
          "crate dir",
          (root) => {
            fs.rmdirSync(join(root, "c"));
            fs.symlinkSync(join(out, "o"), join(root, "c"));
          },
          "Symlink rejected: c",
        ],
      ];
      for (const [name, setup, issue] of cases) {
        const root = tree({ "c/.keep": "" });
        fs.rmSync(join(root, "c/.keep"));
        setup(root);
        const r = yield* ok(["audit", "c", "--cwd", root, "--json", "--gate"]);
        assert.strictEqual(r.exitCode, 2, name);
        const c = first(r.output);
        assert.deepStrictEqual(
          [c.verdict, c.issues, c.functions, c.fileCount, c.crateSourceHash],
          ["rejected", [issue], [], 0, null],
          name
        );
        assert.isFalse(Str.includes("leaked_secret_fn")(r.output), name);
        const adv = yield* ok(["audit", "c", "--cwd", root]);
        assert.strictEqual(adv.exitCode, 0, name);
      }
    })
  );

  it.effect("loads proofseam.json for mode, crate list, and options", () =>
    E.gen(function* () {
      const cfg = (v: unknown) => JSON.stringify(v);
      const root = tree({
        ...crate("t", "fixture_t", `${LIB}${TESTS}`),
        ...crate("ok", "fixture_ok"),
        "proofseam.json": cfg({
          version: 1,
          mode: "gate",
          realize: {
            crates: [{ path: "ok" }, { path: "t", excludeCfgTest: true }],
          },
        }),
        "alt.json": cfg({ version: 1, realize: { crates: [{ path: "t" }] } }),
        "bad.json": cfg({ version: 1, mode: "strict" }),
        "escape.json": cfg({
          version: 1,
          realize: { crates: [{ path: "../x" }] },
        }),
      });
      const all = yield* ok(["audit", "--cwd", root, "--json"]);
      const s = audit(all.output);
      assert.deepStrictEqual(
        [all.exitCode, s.mode, s.ok, A.map(s.crates, (c) => c.crate)],
        [0, "gate", true, ["ok", "t"]]
      );
      const one = first(
        (yield* ok(["audit", "./t/", "--cwd", root, "--json"])).output
      );
      assert.isTrue(one.options.excludeCfgTest);
      const alt = yield* ok([
        "audit",
        "--cwd",
        root,
        "--config",
        "alt.json",
        "--json",
      ]);
      assert.deepStrictEqual(
        [alt.exitCode, audit(alt.output).mode, first(alt.output).verdict],
        [0, "advisory", "rejected"]
      );
      const altGate = yield* ok([
        "audit",
        "--cwd",
        root,
        "--config=alt.json",
        "--gate",
      ]);
      assert.strictEqual(altGate.exitCode, 2);
      for (const f of ["bad.json", "escape.json", "missing.json"]) {
        const e = yield* errorOf(["audit", "--cwd", root, "--config", f]);
        assert.isTrue(
          Str.includes(f === "missing.json" ? "not found" : "Invalid config")(
            e
          ),
          f
        );
      }
      const p = bin(["audit", "--cwd", root, "--config", "bad.json"]);
      assert.strictEqual(p.status, 1);
      const linked = tree({
        "proofseam.json": cfg({
          version: 1,
          realize: { crates: [{ path: "v/c" }] },
        }),
      });
      const elsewhere = tree(crate("c", "fixture_elsewhere"));
      fs.symlinkSync(elsewhere, join(linked, "v"));
      const esc = first(
        (yield* ok(["audit", "--cwd", linked, "--json"])).output
      );
      assert.deepStrictEqual(
        [esc.verdict, esc.issues, esc.functions],
        ["rejected", ["Symlink rejected: v"], []]
      );
    })
  );

  it.effect("rejects symlinked ancestors inside cwd fail-closed", () =>
    E.gen(function* () {
      const root = tree({
        ...crate("hidden/c", "fixture_hidden", `${LIB}${OUTSIDE_FN}`),
        "proofseam.json": JSON.stringify({
          version: 1,
          realize: { crates: [{ path: "link/c" }] },
        }),
      });
      fs.symlinkSync("hidden", join(root, "link"));
      const viaConfig = yield* ok(["audit", "--cwd", root, "--json", "--gate"]);
      const viaArg = yield* ok([
        "audit",
        "link/c",
        "--cwd",
        root,
        "--json",
        "--gate",
      ]);
      for (const r of [viaConfig, viaArg]) {
        assert.strictEqual(r.exitCode, 2);
        const c = first(r.output);
        assert.deepStrictEqual(
          [c.verdict, c.issues, c.functions, c.fileCount, c.crateSourceHash],
          ["rejected", ["Symlink rejected: link"], [], 0, null]
        );
        assert.isFalse(Str.includes("leaked_secret_fn")(r.output));
      }
      const direct = first(
        (yield* ok(["audit", "hidden/c", "--cwd", root, "--json"])).output
      );
      assert.strictEqual(direct.verdict, "pass");
    })
  );

  it.effect("rejects symlinked directories inside src fail-closed", () =>
    E.gen(function* () {
      const root = tree({
        ...crate("c", "fixture_c", `${LIB}pub mod sub;\n`),
        "c/other/mod.rs": OUTSIDE_FN,
      });
      fs.symlinkSync("../other", join(root, "c/src/sub"));
      const r = yield* ok(["audit", "c", "--cwd", root, "--json", "--gate"]);
      assert.strictEqual(r.exitCode, 2);
      const c = first(r.output);
      assert.deepStrictEqual(
        [c.verdict, c.issues, c.functions, c.fileCount],
        ["rejected", ["Symlink rejected: src/sub"], [], 0]
      );
      assert.isFalse(Str.includes("leaked_secret_fn")(r.output));
    })
  );

  it.effect("confines positional crates to cwd unless --allow-external", () =>
    E.gen(function* () {
      const root = tree({ "proofseam.json": JSON.stringify({ version: 1 }) });
      const elsewhere = tree(crate("c", "fixture_external"));
      const target = join(elsewhere, "c");
      for (const dir of [target, relative(root, target)]) {
        const r = yield* ok(["audit", dir, "--cwd", root, "--json", "--gate"]);
        assert.strictEqual(r.exitCode, 2);
        const c = first(r.output);
        assert.deepStrictEqual(
          [c.verdict, c.issues, c.functions],
          ["rejected", [`Path escapes repo root: ${target}`], []]
        );
      }
      const opted = first(
        (yield* ok([
          "audit",
          target,
          "--cwd",
          root,
          "--json",
          "--allow-external",
        ])).output
      );
      assert.deepStrictEqual(
        [opted.verdict, opted.crateName],
        ["pass", "fixture_external"]
      );
      const inside = first(
        (yield* ok([
          "audit",
          join(elsewhere, "c"),
          "--cwd",
          elsewhere,
          "--json",
        ])).output
      );
      assert.deepStrictEqual([inside.verdict, inside.crate], ["pass", "c"]);
    })
  );

  it.effect("enforces file-count, total-byte, and depth budgets", () =>
    E.gen(function* () {
      const root = tree({
        ...crate("c", "fixture_budget", `${LIB}pub mod a;\npub mod b;\n`),
        "c/src/a.rs": "pub fn a_fn() -> u64 {\n    1\n}\n",
        "c/src/b.rs": "pub fn b_fn() -> u64 {\n    2\n}\n",
        "c/src/d1/d2/d3/x.rs": "",
      });
      const flood = tree(crate("c", "fixture_flood"));
      for (const i of A.range(1, 5))
        fs.symlinkSync("lib.rs", join(flood, `c/src/l${String(i)}.rs`));
      const flooded = yield* auditRustCrate({
        cwd: flood,
        crateDir: "c",
        maxFiles: 3,
      });
      assert.deepStrictEqual(flooded.issues, [
        "BUDGET_MAX_FILES: entry count exceeds 3: src/l4.rs",
        "Symlink rejected: src/l1.rs",
        "Symlink rejected: src/l2.rs",
        "Symlink rejected: src/l3.rs",
      ]);
      const audit1 = (extra: Record<string, number>) =>
        auditRustCrate({ cwd: root, crateDir: "c", ...extra });
      const base = yield* audit1({});
      assert.deepStrictEqual(
        [base.verdict, base.options.maxFiles, base.options.maxDepth],
        ["pass", 2048, 32]
      );
      const cases: ReadonlyArray<readonly [Record<string, number>, string]> = [
        [{ maxFiles: 3 }, "BUDGET_MAX_FILES: entry count exceeds 3: src/d1/d2"],
        [
          { maxTotalBytes: 40 },
          "BUDGET_MAX_TOTAL_BYTES: total bytes exceed 40: src/b.rs",
        ],
        [
          { maxDepth: 3 },
          "BUDGET_MAX_DEPTH: directory depth exceeds 3: src/d1/d2/d3",
        ],
      ];
      for (const [extra, issue] of cases) {
        const r = yield* audit1(extra);
        assert.deepStrictEqual(
          [r.verdict, r.issues, r.functions, r.fileCount, r.crateSourceHash],
          ["rejected", [issue], [], 0, null],
          issue
        );
      }
      const fits = yield* audit1({ maxFiles: 7, maxDepth: 4 });
      assert.strictEqual(fits.verdict, "pass");
    })
  );

  it.effect("self-audits the repository's own no_std crate", () =>
    E.gen(function* () {
      const r = yield* ok([
        "audit",
        "rust/proofseam-core",
        "--cwd",
        REPO,
        "--json",
      ]);
      assert.strictEqual(r.exitCode, 0);
      const c = first(r.output);
      assert.deepStrictEqual(
        [c.crate, c.crateName, c.verdict, c.workspaceRoot, c.issues],
        ["rust/proofseam-core", "proofseam-core", "pass", "rust", []]
      );
      assert.isTrue(A.contains(c.targetFunctions, "ceil_div_u64"));
      const strict = first(
        (yield* ok([
          "audit",
          "rust/proofseam-core",
          "--cwd",
          REPO,
          "--json",
          "--exclude-cfg-test",
          "--trim-workspace",
          "--gate",
        ])).output
      );
      assert.strictEqual(strict.verdict, "pass");
      assert.isFalse(A.some(strict.functions, Str.includes("tests::")));
      assert.isTrue(A.some(c.functions, Str.includes("tests::")));
      const p = bin(["audit", "rust/proofseam-core", "--json"]);
      assert.strictEqual(p.status, 0);
      assert.strictEqual(first(p.stdout).verdict, "pass");
    })
  );
});

describe("proofseam-realize verify", () => {
  it.effect("delegates to crate realization and gates rejections", () =>
    E.gen(function* () {
      const root = tree({
        ...crate("c", "fixture_ok"),
        "req.json": JSON.stringify({ crateManifest: { crateRoot: "c" } }),
        "bad.json": "{",
      });
      const base = ["verify", ".", "--cwd", root, "--request", "req.json"];
      const adv = yield* ok([
        ...base,
        "--json",
        "--trim-workspace",
        "--exclude-cfg-test",
      ]);
      assert.strictEqual(adv.exitCode, 0);
      const s = yield* S.decodeEffect(S.fromJsonString(CrateVerifySummary))(
        adv.output
      );
      assert.deepStrictEqual(
        [s.command, s.ok, s.blocking, s.outcome._tag],
        ["verify", false, false, "Rejected"]
      );
      if (s.outcome._tag === "Rejected")
        assert.strictEqual(s.outcome.stage, "validate");
      const gate = yield* ok([...base, "--gate", "--markdown"]);
      assert.strictEqual(gate.exitCode, 2);
      assert.isTrue(Str.includes("Stage: `validate`")(gate.output));
      const txt = yield* ok(base);
      assert.isTrue(Str.includes("rejected at validate")(txt.output));
      const e = yield* errorOf([
        "verify",
        ".",
        "--cwd",
        root,
        "--request",
        "bad.json",
      ]);
      assert.isTrue(Str.includes("not JSON")(e));
      const m = yield* errorOf([
        "verify",
        ".",
        "--cwd",
        root,
        "--request",
        "nope.json",
      ]);
      assert.isTrue(Str.includes("unreadable")(m));
    })
  );
});

const LEAF_B = `#![no_std]\n#![forbid(unsafe_code)]\nuse leaf_a::add;\npub fn step(a: u64) -> u64 {\n    add(a, 1)\n}\n${TESTS}`;
const leafB = (deps: string) => `${pkg("leaf-b")}[dependencies]\n${deps}\n`;
const LEAVES = {
  "Cargo.toml":
    '[workspace]\nmembers = ["leaf-a", "leaf-b", "host-ffi"]\nresolver = "3"\n',
  ...crate("leaf-a", "leaf-a", `${LIB}${TESTS}`),
  "leaf-b/Cargo.toml": leafB('leaf-a = { path = "../leaf-a" }'),
  "leaf-b/src/lib.rs": LEAF_B,
  "host-ffi/Cargo.toml": `${pkg("host-ffi")}build = "build.rs"\n[lib]\ncrate-type = ["cdylib"]\n`,
  "host-ffi/build.rs": "fn main() {}\n",
  "host-ffi/src/lib.rs": "use std::vec::Vec;\n",
};
const stagedHash = (files: Record<string, string>) =>
  sha256Digest(
    A.join(
      A.map(
        A.sort(R.keys(files), Order.String),
        (k) => `${k}\0${sha256Digest(files[k] ?? "")}\n`
      ),
      ""
    )
  );
describe("audit --trim-workspace local path-dependency closure", () => {
  it.effect("stages the retained closure and excludes host siblings", () =>
    E.gen(function* () {
      const root = tree(LEAVES);
      const flags = ["--trim-workspace", "--exclude-cfg-test"];
      const base = ["audit", "leaf-b", "--cwd", root, "--json"];
      const on = first((yield* ok([...base, ...flags])).output);
      assert.deepStrictEqual(
        [
          on.verdict,
          on.workspaceTrimmed,
          on.fileCount,
          on.functions,
          on.memberPaths,
        ],
        ["pass", true, 5, ["leaf_a::add", "step"], ["leaf-a", "leaf-b"]]
      );
      assert.strictEqual(
        on.crateSourceHash,
        stagedHash({
          "Cargo.toml":
            '[workspace]\nmembers = ["leaf-a", "leaf-b"]\nresolver = "3"\n',
          "leaf-a/Cargo.toml": pkg("leaf-a"),
          "leaf-a/src/lib.rs": `${LIB}${TESTS}`,
          "leaf-b/Cargo.toml": LEAVES["leaf-b/Cargo.toml"],
          "leaf-b/src/lib.rs": LEAF_B,
        })
      );
      const noTest = first((yield* ok([...base, "--trim-workspace"])).output);
      assert.strictEqual(noTest.verdict, "rejected");
      const noTrim = first((yield* ok([...base, "--exclude-cfg-test"])).output);
      assert.strictEqual(noTrim.verdict, "rejected");
      const audit1 = (files: Record<string, string>) =>
        auditRustCrate({
          cwd: tree({ ...LEAVES, ...files }),
          crateDir: "leaf-b",
          trimWorkspace: true,
          excludeCfgTest: true,
        });
      const esc = yield* audit1({
        "leaf-b/Cargo.toml": leafB('leaf-a = { path = "../../outside" }'),
      });
      assert.deepStrictEqual(
        [esc.verdict, esc.issues],
        ["rejected", ["Path dependency rejected: leaf-a"]]
      );
      const host = yield* audit1({
        "leaf-b/Cargo.toml": leafB('host-ffi = { path = "../host-ffi" }'),
      });
      assert.strictEqual(host.verdict, "rejected");
      const linked = tree({
        ...LEAVES,
        "leaf-b/Cargo.toml": leafB('leaf-a = { path = "../link-a" }'),
      });
      fs.symlinkSync(join(linked, "leaf-a"), join(linked, "link-a"));
      const ln = yield* auditRustCrate({
        cwd: linked,
        crateDir: "leaf-b",
        trimWorkspace: true,
        excludeCfgTest: true,
      });
      assert.deepStrictEqual(
        [ln.verdict, ln.issues],
        ["rejected", ["Path dependency rejected: leaf-a"]]
      );
      if (process.platform !== "win32") {
        const fifo = tree(LEAVES);
        fs.rmSync(join(fifo, "leaf-a/Cargo.toml"));
        const mk = spawnSync("mkfifo", [join(fifo, "leaf-a/Cargo.toml")]);
        assert.strictEqual(mk.status, 0);
        const ff = yield* auditRustCrate({
          cwd: fifo,
          crateDir: "leaf-b",
          trimWorkspace: true,
          excludeCfgTest: true,
        });
        assert.deepStrictEqual(
          [ff.verdict, ff.issues],
          ["rejected", ["Path dependency rejected: leaf-a"]]
        );
      }
    })
  );
});
