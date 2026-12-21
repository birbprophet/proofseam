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
import * as T from "effect/String";

import * as H from "./cli-test-helpers.ts";

const PKG = fileURLToPath(new URL("..", import.meta.url));
const decAudit = H.decJson(CrateAuditSummary);

describe("proofseam command routing", () => {
  it.effect(
    "routes help, rejects unknown input, and validates verify args",
    () =>
      E.gen(function* () {
        for (const [args, exp] of [
          [["--help"], USAGE],
          [["-h"], USAGE],
          [["help"], USAGE],
          [["verify", "--help"], VERIFY_USAGE],
        ] as const) {
          const r = yield* H.run(args);
          assert.isTrue(
            r.exitCode === 0 && r.output === exp,
            A.join(args, " ")
          );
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
        ])
          H.eq(yield* H.errCode(args), "usage", A.join(args, " "));
        for (const args of [
          ["verify"],
          ["verify", "A", "B"],
          ["verify", "A", "--sandbox", "loose"],
          ["verify", "A", "--bogus"],
          ["verify", "A", "--theorem", "t"],
          ["verify", "A", "--show", "--theorem", ""],
        ])
          assert.isTrue(
            Exit.isFailure(yield* E.exit(H.run(args))),
            A.join(args, " ")
          );
        const root = H.tree({ "lean/A.lean": "theorem t : True := trivial\n" });
        const esc = yield* H.run([
          "verify",
          "A",
          "--cwd",
          root,
          "--source",
          "../A.lean",
        ]);
        H.ok(esc.exitCode === 2 && T.startsWith("verify: ")(esc.output));
      })
  );

  it.each([
    [["--help"], 0, `${USAGE}\n`, ""],
    [["--version"], 0, "1.0.2\n", ""],
    [["bogus"], 1, "", null],
    [["formal", "--help"], 0, "usage: formal [--gpu]", ""],
    [["formal", "--unknown-flag"], 2, null, null],
    [["realize", "bogus"], 1, null, "realize: "],
    [["witness", "--help"], 0, "proofseam-witness BASE HEAD", ""],
    [["witness", "--version"], 0, null, null],
    [["witness", "--bogus"], 1, null, "witness: "],
    [["witness", "--completions", "bash"], 1, null, "witness: "],
    [
      [
        "witness",
        "explain",
        "PROOFSEAM_FORBIDDEN_SYNTAX",
        "--log-level",
        "debug",
      ],
      1,
      null,
      "witness: ",
    ],
    [["trace-diff", "--help"], 0, `${TRACE_DIFF_USAGE}\n`, ""],
  ] as const)("subprocess routing %j -> exit %i", (args, code, out, err) => {
    const r = H.bin({ args });
    assert.strictEqual(r.status, code, A.join(args, " ") + r.stderr);
    if (out !== null) assert.isTrue(T.startsWith(out)(r.stdout), r.stdout);
    if (err === "") assert.strictEqual(r.stderr, "");
    else if (err !== null) assert.isTrue(T.startsWith(err)(r.stderr), r.stderr);
  });

  it("delegates realize audit JSON", () => {
    const r = H.bin({
      args: ["realize", "audit", "rust/proofseam-core", "--json"],
    });
    assert.strictEqual(r.status, 0, r.stderr);
    assert.strictEqual(decAudit(r.stdout).crates[0]?.verdict, "pass");
  });

  it("packs dist and LICENSE with a node shebang bin", () => {
    const dist = join(PKG, "dist");
    try {
      const p = spawnSync("bun", ["run", "prepack"], {
        cwd: PKG,
        encoding: "utf8",
        timeout: 120_000,
      });
      H.eq(p.status, 0, p.stderr);
      const d = spawnSync(
        "bun",
        ["pm", "pack", "--dry-run", "--ignore-scripts"],
        { cwd: PKG, encoding: "utf8", timeout: 120_000 }
      );
      const s = `${d.stdout}${d.stderr}`;
      for (const f of [
        "LICENSE",
        "dist/index.mjs",
        "dist/index.d.mts",
        "dist/cli.mjs",
        "dist/cli.d.mts",
      ])
        assert.isTrue(H.has({ s, sub: ` ${f}\n` }), f);
      H.no(H.has({ s, sub: " src/" }));
      const v = spawnSync("bun", [join(dist, "cli.mjs"), "--version"], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.isTrue(v.status === 0 && T.trim(v.stdout) === "1.0.2", v.stderr);
    } finally {
      fs.rmSync(dist, { recursive: true, force: true });
    }
  });
});
