import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import { USAGE, VERIFY_USAGE } from "@proofseam/cli";
import {
  CrateAuditSummary,
  TRACE_DIFF_USAGE,
} from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bin, run, tree } from "./cli-test-helpers.ts";

const PKG = fileURLToPath(new URL("..", import.meta.url));

describe("proofseam command routing", () => {
  it.effect(
    "routes help, rejects unknown input, and validates verify args",
    () =>
      E.gen(function* () {
        for (const args of [["--help"], ["-h"], ["help"]]) {
          const r = yield* run(args);
          assert.strictEqual(r.exitCode, 0);
          assert.strictEqual(r.output, USAGE);
        }
        for (const args of [
          [],
          ["bogus"],
          ["--bogus"],
          ["check", "--log-level", "debug"],
          ["check", "--version"],
          ["check", "-vh"],
          ["gate", "quorum", "-vh"],
          ["check", "--wizard"],
        ]) {
          const err = yield* E.flip(run(args));
          assert.strictEqual(err.code, "usage", A.join(args, " "));
        }
        const help = yield* run(["verify", "--help"]);
        assert.strictEqual(help.output, VERIFY_USAGE);
        for (const args of [
          ["verify"],
          ["verify", "A", "B"],
          ["verify", "A", "--sandbox", "loose"],
          ["verify", "A", "--bogus"],
          ["verify", "A", "--theorem", "t"],
          ["verify", "A", "--show", "--theorem", ""],
        ]) {
          assert.isTrue(
            Exit.isFailure(yield* E.exit(run(args))),
            A.join(args, " ")
          );
        }
        const root = tree({ "lean/A.lean": "theorem t : True := trivial\n" });
        const escaped = yield* run([
          "verify",
          "A",
          "--cwd",
          root,
          "--source",
          "../A.lean",
        ]);
        assert.strictEqual(escaped.exitCode, 2);
        assert.isTrue(Str.startsWith("verify: ")(escaped.output));
      })
  );

  it("emits subprocess help and version output", () => {
    const help = bin({ args: ["--help"] });
    assert.strictEqual(help.status, 0);
    assert.strictEqual(help.stdout, `${USAGE}\n`);
    const version = bin({ args: ["--version"] });
    assert.strictEqual(version.status, 0, version.stderr);
    assert.strictEqual(version.stdout, "1.0.2\n");
    const unknown = bin({ args: ["bogus"] });
    assert.strictEqual(unknown.status, 1);
    assert.strictEqual(unknown.stdout, "");
  });

  it("delegates formal and realize subcommands", () => {
    const formalHelp = bin({ args: ["formal", "--help"] });
    assert.strictEqual(formalHelp.status, 0);
    assert.isTrue(Str.startsWith("usage: formal [--gpu]")(formalHelp.stdout));
    const formalBad = bin({ args: ["formal", "--unknown-flag"] });
    assert.strictEqual(formalBad.status, 2);
    const audit = bin({
      args: ["realize", "audit", "rust/proofseam-core", "--json"],
    });
    assert.strictEqual(audit.status, 0, audit.stderr);
    const parsed = S.decodeSync(S.fromJsonString(CrateAuditSummary))(
      audit.stdout
    );
    assert.strictEqual(parsed.crates[0]?.verdict, "pass");
    const realizeBad = bin({ args: ["realize", "bogus"] });
    assert.strictEqual(realizeBad.status, 1);
    assert.isTrue(Str.startsWith("realize: ")(realizeBad.stderr));
  });

  it("delegates witness and trace-diff subcommands", () => {
    const witnessHelp = bin({ args: ["witness", "--help"] });
    assert.strictEqual(witnessHelp.status, 0);
    assert.isTrue(
      Str.startsWith("proofseam-witness BASE HEAD")(witnessHelp.stdout)
    );
    const witnessVersion = bin({ args: ["witness", "--version"] });
    assert.strictEqual(witnessVersion.status, 0);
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
      const bad = bin({ args });
      assert.strictEqual(bad.status, 1, A.join(args, " "));
      assert.isTrue(Str.startsWith("witness: ")(bad.stderr));
    }
    const trace = bin({ args: ["trace-diff", "--help"] });
    assert.strictEqual(trace.status, 0);
    assert.strictEqual(trace.stdout, `${TRACE_DIFF_USAGE}\n`);
  });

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
        { cwd: PKG, encoding: "utf8", timeout: 120_000 }
      );
      const listing = `${dry.stdout}${dry.stderr}`;
      for (const file of [
        "LICENSE",
        "dist/index.mjs",
        "dist/index.d.mts",
        "dist/cli.mjs",
        "dist/cli.d.mts",
      ])
        assert.isTrue(Str.includes(` ${file}\n`)(listing), file);
      assert.isFalse(Str.includes(" src/")(listing));
      const version = spawnSync("bun", [join(dist, "cli.mjs"), "--version"], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.strictEqual(version.status, 0, version.stderr);
      assert.strictEqual(Str.trim(version.stdout), "1.0.2");
    } finally {
      fs.rmSync(dist, { recursive: true, force: true });
    }
  });
});
