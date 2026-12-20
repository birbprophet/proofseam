import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import {
  CACHE_USAGE,
  computeKey,
  DEFAULT_MERKLE_CACHE_DIR,
  putCachedReceipt,
  runCli,
  USAGE,
  VERIFY_USAGE,
} from "@proofseam/cli";
import * as C from "@proofseam/contract";
import { CrateAuditSummary } from "@proofseam/realize/cli";
import * as V from "@proofseam/verifier";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { CLI, CONFIG_ONLY, REPO, tree } from "./cli-test-helpers.ts";

const bin = (args: ReadonlyArray<string>, cwd = REPO) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd,
    timeout: 60_000,
  });
const linkInto = (root: string, rel: string, target: string) => {
  fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
  fs.symlinkSync(target, join(root, rel));
};

const PKG = fileURLToPath(new URL("..", import.meta.url));

describe("proofseam command routing", () => {
  it.effect("routes help and rejects unknown commands in process", () =>
    E.gen(function* () {
      for (const args of [["--help"], ["-h"], ["help"]]) {
        const r = yield* runCli(args);
        assert.strictEqual(r.exitCode, 0);
        assert.strictEqual(r.output, USAGE);
      }
      for (const args of [[], ["bogus"], ["--bogus"], ["checks"]]) {
        const err = yield* E.flip(runCli(args));
        assert.strictEqual(err.code, "usage", A.join(args, " "));
        assert.isTrue(Str.includes(USAGE)(err.message));
      }
      for (const args of [
        ["check", "--log-level", "debug"],
        ["check", "--completions", "bash"],
        ["check", "--version"],
        ["check", "-v"],
        ["check", "-vh"],
        ["check", "-vx"],
        ["check", "-vv"],
        ["check", "-h=1"],
        ["gate", "quorum", "-vh"],
        ["check", "--wizard"],
      ]) {
        const err = yield* E.flip(runCli(args));
        assert.strictEqual(err.code, "usage", A.join(args, " "));
      }
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect("validates verify arguments before touching Lean", () =>
    E.gen(function* () {
      const help = yield* runCli(["verify", "--help"]);
      assert.strictEqual(help.output, VERIFY_USAGE);
      assert.strictEqual(help.exitCode, 0);
      for (const args of [
        ["verify"],
        ["verify", "A", "B"],
        ["verify", "A", "--sandbox", "loose"],
        ["verify", "A", "--bogus"],
      ]) {
        const ex = yield* E.exit(runCli(args));
        assert.isTrue(Exit.isFailure(ex), A.join(args, " "));
      }
      const root = tree({ "lean/A.lean": "theorem t : True := trivial\n" });
      const escaped = yield* runCli([
        "verify",
        "A",
        "--cwd",
        root,
        "--source",
        "../A.lean",
      ]);
      assert.strictEqual(escaped.exitCode, 2);
      assert.isTrue(Str.startsWith("verify: ")(escaped.output));
      for (const bad of [
        ["verify", "A", "--theorem", "t"],
        ["verify", "A", "--show", "--theorem", ""],
        ["verify", "A", "--show", "--theorem", "t1,,t2"],
      ]) {
        const ex = yield* E.exit(runCli(bad));
        assert.isTrue(Exit.isFailure(ex), A.join(bad, " "));
      }
      const noSb = yield* runCli([
        "verify",
        "A",
        "--cwd",
        root,
        "--show",
        "--sandbox",
        "off",
      ]);
      assert.strictEqual(noSb.exitCode, 2);
      assert.isTrue(Str.includes("sandbox")(noSb.output));
    }).pipe(E.provide(NodeServices.layer))
  );

  it.live(
    "proofseam verify --show bypasses a warm Merkle cache and expands notation/shadowed names",
    () =>
      E.gen(function* () {
        const root = tree({
          "lean/Demo.lean": A.join(
            [
              "namespace Shadow",
              "def Nat := Bool",
              "def Eq (a b : Nat) : Prop := a = b",
              "theorem t_sugar (x y : Nat) (n : _root_.Nat) : Eq x y → x ≠ y → (∃ k : _root_.Nat, k = n) := fun _ _ => Exists.intro n rfl",
              "end Shadow",
            ],
            "\n"
          ),
        });
        const demoId = yield* S.decodeEffect(C.DepNodeId)("Demo");
        const keyRes = computeKey({
          nodes: [
            {
              id: demoId,
              kind: "module",
              contentHash: C.sha256Digest("stale-module-content"),
              deps: [],
            },
          ],
          targetId: demoId,
          pin: {
            toolchain: V.KERNEL_PIN.toolchain,
            backend: "lean4",
            kernelVersion: `leanchecker:v${V.KERNEL_VERSION}`,
          },
        });
        if (keyRes._tag === "Failure")
          assert.fail(JSON.stringify(keyRes.failure));
        const cacheDir = join(root, DEFAULT_MERKLE_CACHE_DIR);
        const putRes = putCachedReceipt({
          cacheDir,
          key: keyRes.success,
          receipt: {
            moduleName: "Demo",
            specHash: keyRes.success.closureHash,
            backend: "lean4",
            toolchain: V.KERNEL_PIN.toolchain,
            tcbLoc: 1,
            deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
            theoremCount: 99,
            claims: [],
          },
        });
        if (putRes._tag === "Failure") assert.fail(putRes.failure.message);
        const sandbox =
          process.platform === "darwin" ||
          process.env.CI === "true" ||
          process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"
            ? "strict"
            : "auto";
        const shownJson = yield* runCli([
          "verify",
          "Demo",
          "--cwd",
          root,
          "--sandbox",
          sandbox,
          "--show",
          "--theorem",
          "Shadow.t_sugar",
          "--json",
        ]);
        assert.strictEqual(shownJson.exitCode, 0, shownJson.output);
        const parsed = yield* S.decodeEffect(
          S.fromJsonString(V.StatementInspectReport)
        )(shownJson.output);
        assert.isTrue(parsed.zeroCache);
        assert.isTrue(parsed.cacheBypassed);
        assert.strictEqual(parsed.cacheHits, 0);
        assert.strictEqual(parsed.theorems.length, 1);
        assert.notStrictEqual(parsed.specHash, keyRes.success.closureHash);
        const thm = parsed.theorems[0];
        if (thm === undefined) assert.fail("missing theorem");
        assert.strictEqual(thm.name, "Shadow.t_sugar");
        assert.strictEqual(
          parsed.sandbox,
          process.platform === "darwin" ? "sandbox-exec" : "bwrap"
        );
        assert.isTrue(Str.includes("Shadow.Nat")(thm.elaboratedType));
        assert.isTrue(Str.includes("Shadow.Eq")(thm.elaboratedType));
        assert.isTrue(Str.includes("Ne")(thm.elaboratedType));
        assert.isTrue(Str.includes("Exists")(thm.elaboratedType));
        assert.isFalse(Str.includes("≠")(thm.elaboratedType));
        assert.isFalse(Str.includes("∃")(thm.elaboratedType));
        const text = V.formatStatementInspectReport(parsed);
        assert.isTrue(
          Str.includes("cacheBypassed: true | cacheHits: 0 | zeroCache: true")(
            text
          )
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.live("proofseam verify --show fails closed on missing theorem", () =>
    E.gen(function* () {
      const root = tree({
        "lean/Demo.lean": "theorem t_ok : True := trivial\n",
      });
      const sandbox =
        process.platform === "darwin" ||
        process.env.CI === "true" ||
        process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"
          ? "strict"
          : "auto";
      const missing = yield* runCli([
        "verify",
        "Demo",
        "--cwd",
        root,
        "--sandbox",
        sandbox,
        "--show",
        "--theorem",
        "t_missing",
      ]);
      assert.strictEqual(missing.exitCode, 2);
      assert.isTrue(Str.includes("missing-theorem")(missing.output));
    }).pipe(E.provide(NodeServices.layer))
  );

  it("subprocess smoke: exit codes, stderr hygiene, and subcommand delegation", () => {
    const help = bin(["--help"]);
    assert.strictEqual(help.status, 0);
    assert.strictEqual(help.stdout, `${USAGE}\n`);

    const unknown = bin(["bogus"]);
    assert.strictEqual(unknown.status, 1);
    assert.strictEqual(unknown.stdout, "");
    assert.isTrue(Str.includes(USAGE)(unknown.stderr));

    for (const args of [
      ["check", "--log-level", "debug"],
      ["check", "--completions", "bash"],
      ["check", "--version"],
      ["check", "-vh"],
      ["check", "-vx"],
      ["gate", "quorum", "-vh"],
    ]) {
      const r = bin(args);
      assert.strictEqual(r.status, 1, A.join(args, " "));
      assert.strictEqual(r.stdout, "", A.join(args, " "));
    }

    const badCfgRoot = tree({
      "proofseam.json": '{"version":1,"extra":true}',
    });
    const badCfg = bin(["check", "--cwd", badCfgRoot, "--json"]);
    assert.strictEqual(badCfg.status, 1);
    assert.strictEqual(badCfg.stdout, "");
    assert.isTrue(
      Str.includes("excess property")(badCfg.stderr),
      badCfg.stderr
    );

    const outside = tree({ "specs.json": '{"specs":{}}\n' });
    const linkedRoot = tree({});
    linkInto(linkedRoot, "specs.json", join(outside, "specs.json"));
    const linked = bin(["check", "--cwd", linkedRoot, "--json"]);
    assert.strictEqual(linked.status, 1);
    assert.strictEqual(linked.stdout, "");
    assert.isTrue(
      Str.includes("specs.json must not traverse a symlink")(linked.stderr),
      linked.stderr
    );

    const parent = tree({ "outside.json": CONFIG_ONLY, "inner/a.ts": "" });
    const escaped = bin([
      "check",
      "--cwd",
      join(parent, "inner"),
      "--config",
      "../outside.json",
    ]);
    assert.strictEqual(escaped.status, 1);
    assert.strictEqual(escaped.stdout, "");
    assert.isTrue(Str.includes("Config escapes --cwd")(escaped.stderr));

    const formalHelp = bin(["formal", "--help"]);
    assert.strictEqual(formalHelp.status, 0);
    assert.strictEqual(formalHelp.stderr, "");
    assert.isTrue(
      Str.startsWith(
        "usage: formal [--gpu] [--mutate] [--spec <path> ...] [--changed <path>[,<path>...] ...]"
      )(formalHelp.stdout)
    );
    assert.isTrue(Str.includes("--mutate")(formalHelp.stdout));
    assert.isTrue(Str.includes("--spec <path>")(formalHelp.stdout));

    const formalUnknown = bin(["formal", "--unknown-flag"]);
    assert.strictEqual(formalUnknown.status, 2);
    assert.strictEqual(formalUnknown.stdout, "");
    assert.strictEqual(
      formalUnknown.stderr,
      "usage: formal [--gpu] [--mutate] [--spec <path> ...] [--changed <path>[,<path>...] ...]\n"
    );

    const realizeAudit = bin([
      "realize",
      "audit",
      "rust/proofseam-core",
      "--json",
    ]);
    assert.strictEqual(realizeAudit.status, 0, realizeAudit.stderr);
    const audit = S.decodeSync(S.fromJsonString(CrateAuditSummary))(
      realizeAudit.stdout
    );
    assert.strictEqual(audit.tool, "proofseam-realize");
    assert.strictEqual(audit.crates[0]?.verdict, "pass");
    const realizeBad = bin(["realize", "bogus"]);
    assert.strictEqual(realizeBad.status, 1);
    assert.isTrue(Str.startsWith("realize: ")(realizeBad.stderr));

    const witnessHelp = bin(["witness", "--help"]);
    assert.strictEqual(witnessHelp.status, 0);
    assert.isTrue(
      Str.startsWith("proofseam-witness BASE HEAD")(witnessHelp.stdout)
    );
    const witnessVersion = bin(["witness", "--version"]);
    assert.strictEqual(witnessVersion.status, 0);
    assert.strictEqual(witnessVersion.stdout, "1.0.0\n");
    assert.strictEqual(witnessVersion.stderr, "");
    for (const args of [
      ["witness", "--bogus"],
      ["witness", "--completions", "bash"],
      [
        "witness",
        "explain",
        "PROOFSEAM_FORBIDDEN_SYNTAX",
        "--log-level",
        "debug",
      ],
    ]) {
      const witnessBad = bin(args);
      assert.strictEqual(witnessBad.status, 1, A.join(args, " "));
      assert.strictEqual(witnessBad.stdout, "", A.join(args, " "));
      assert.isTrue(
        Str.startsWith("witness: ")(witnessBad.stderr),
        witnessBad.stderr
      );
    }

    const cacheHelp = bin(["cache", "--help"]);
    assert.strictEqual(cacheHelp.status, 0);
    assert.strictEqual(cacheHelp.stdout, `${CACHE_USAGE}\n`);
    assert.strictEqual(cacheHelp.stderr, "");
  });
});

describe("@proofseam/cli package", () => {
  it("packs dist and LICENSE with a node shebang bin", () => {
    const dist = join(PKG, "dist");
    try {
      const pack = spawnSync("bun", ["run", "prepack"], {
        cwd: PKG,
        encoding: "utf8",
        timeout: 120_000,
      });
      assert.strictEqual(pack.status, 0, pack.stderr);
      const dry = spawnSync(
        "bun",
        ["pm", "pack", "--dry-run", "--ignore-scripts"],
        {
          cwd: PKG,
          encoding: "utf8",
          timeout: 120_000,
        }
      );
      assert.strictEqual(dry.status, 0, dry.stderr);
      const listing = `${dry.stdout}${dry.stderr}`;
      for (const file of [
        "package.json",
        "LICENSE",
        "dist/index.mjs",
        "dist/index.d.mts",
        "dist/cli.mjs",
        "dist/cli.d.mts",
      ])
        assert.isTrue(Str.includes(` ${file}\n`)(listing), file);
      assert.isFalse(Str.includes(" src/")(listing));
      assert.isFalse(Str.includes(" test/")(listing));
      for (const file of ["src/cli.ts", "dist/cli.mjs"]) {
        const text = fs.readFileSync(join(PKG, file), "utf8");
        assert.isTrue(Str.startsWith("#!/usr/bin/env node\n")(text), file);
        assert.notStrictEqual(
          fs.statSync(join(PKG, file)).mode & 0o111,
          0,
          file
        );
      }
      const built = spawnSync("bun", [join(dist, "cli.mjs"), "--help"], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.strictEqual(built.status, 0, built.stderr);
      assert.strictEqual(built.stdout, `${USAGE}\n`);
      const version = spawnSync("bun", [join(dist, "cli.mjs"), "--version"], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.strictEqual(version.status, 0, version.stderr);
      assert.strictEqual(Str.trim(version.stdout), "1.0.1");
    } finally {
      fs.rmSync(dist, { recursive: true, force: true });
    }
    assert.isFalse(fs.existsSync(dist));
  });
});
