import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import { callMcpTool } from "./mcp.ts";

it.live(
  "CLI check, verify, realize, and MCP reject invalid and duplicate --audit-timeout-ms fail-closed",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const badValues = [
          "0",
          "-5",
          "1.5",
          "NaN",
          "abc",
          "3600001",
          "01",
        ] as const;
        const v = yield* exhaustive({
          axes: {
            cmd: ["check", "verify"] as const,
            val: badValues,
          },
          prop: ({ cmd, val }) =>
            Effect.gen(function* () {
              const args =
                cmd === "verify"
                  ? ["verify", "Mod", "--cwd", dir, "--audit-timeout-ms", val]
                  : ["check", "--cwd", dir, "--audit-timeout-ms", val];
              const res = yield* Effect.result(runCli(args));
              assert.isTrue(Result.isFailure(res), `${cmd} ${val} should fail`);
              if (Result.isFailure(res))
                assert.strictEqual(res.failure.code, "usage");
            }),
        });
        assert.strictEqual(v._tag, "Passed");

        const dupCheck = yield* Effect.result(
          runCli([
            "check",
            "--cwd",
            dir,
            "--audit-timeout-ms",
            "100",
            "--audit-timeout-ms",
            "200",
          ])
        );
        assert.isTrue(Result.isFailure(dupCheck));
        if (Result.isFailure(dupCheck))
          assert.isTrue(Str.includes("Duplicate")(dupCheck.failure.message));

        const dupRealize = yield* Effect.result(
          runRealizeCli([
            "trace-audit",
            "--manifest",
            "m.json",
            "--cwd",
            dir,
            "--audit-timeout-ms",
            "100",
            "--audit-timeout-ms=200",
          ])
        );
        assert.isTrue(Result.isFailure(dupRealize));
        if (Result.isFailure(dupRealize))
          assert.isTrue(Str.includes("Duplicate")(dupRealize.failure.message));

        const badRealize = yield* Effect.result(
          runRealizeCli([
            "trace-audit",
            "--manifest",
            "m.json",
            "--cwd",
            dir,
            "--audit-timeout-ms",
            "0",
          ])
        );
        assert.isTrue(Result.isFailure(badRealize));

        for (const badMcp of [0, -1, 1.5, 3_600_001, "100"] as const) {
          const called = yield* callMcpTool("spec_audit", {
            cwd: dir,
            auditTimeoutMs: badMcp,
          });
          assert.isTrue(Result.isSuccess(called));
          if (Result.isSuccess(called))
            assert.isTrue(called.success.isError, String(badMcp));
        }

        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            realize: {
              crates: [
                { path: "crates/missing_a" },
                { path: "crates/valid_b" },
              ],
            },
          })
        );
        putFile(dir)(
          "crates/valid_b/Cargo.toml",
          '[package]\nname = "valid_b"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\n'
        );
        putFile(dir)(
          "crates/valid_b/src/lib.rs",
          "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn add(a: u32, b: u32) -> u32 {\n    a.wrapping_add(b)\n}\n"
        );
        const auditRes = yield* runRealizeCli([
          "audit",
          "--cwd",
          dir,
          "--gate",
          "--audit-timeout-ms",
          "5000",
        ]);
        assert.strictEqual(auditRes.exitCode, 2);
        const audit = auditRes.audit;
        assert.isDefined(audit);
        assert.isFalse(audit.ok);
        assert.strictEqual(audit.crates.length, 2);
        const firstCrate = audit.crates[0];
        const secondCrate = audit.crates[1];
        assert.strictEqual(firstCrate?.crate, "crates/missing_a");
        assert.strictEqual(firstCrate?.verdict, "rejected");
        assert.strictEqual(secondCrate?.crate, "crates/valid_b");
        assert.strictEqual(
          secondCrate?.verdict,
          "pass",
          JSON.stringify(secondCrate?.issues)
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
