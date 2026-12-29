import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { runCheck } from "./cli-check.ts";
import {
  getActiveAuditTimeoutMs,
  VerifyStepLimit,
  verifyModulesIsolated,
  withActiveAuditTimeoutMs,
} from "./cli-shared.ts";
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

        const advisoryTimeout = yield* runRealizeCli([
          "audit",
          "crates/valid_b",
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "1",
        ]);
        assert.notStrictEqual(advisoryTimeout.exitCode, 0);

        putFile(dir)("ref.txt", "ref-content\n");
        putFile(dir)("port.txt", "port-content\n");
        const refDig = C.sha256Digest("ref-content\n");
        const portDig = C.sha256Digest("port-content\n");
        const validReceipt = C.sealTraceDiffReceipt({
          schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
          seamId: "seam-ok",
          referenceEntrypoint: "ref.txt",
          referenceDigest: refDig,
          portEntrypoint: "port.txt",
          portDigest: portDig,
          ticksChecked: 1,
          expectedMinTicks: 1,
          tolerance: { mode: "exact" },
          verdict: "equivalent",
          firstDivergence: null,
          minimalPrefix: [],
        });
        putFile(dir)("receipt-ok.json", `${C.encodeTraceJson(validReceipt)}\n`);
        putFile(dir)(
          "manifest.json",
          JSON.stringify({
            schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
            seams: [
              {
                seamId: "seam-ok",
                referenceEntrypoint: "ref.txt",
                portEntrypoint: "port.txt",
                minTicks: 1,
                tolerance: { mode: "exact" },
              },
            ],
          })
        );
        const taIsolated = yield* runRealizeCli([
          "trace-audit",
          "--manifest",
          "manifest.json",
          "receipt-missing.json",
          "receipt-ok.json",
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "5000",
        ]);
        assert.strictEqual(taIsolated.exitCode, 1);
        assert.isDefined(taIsolated.traceAudit);
        assert.isFalse(taIsolated.traceAudit.ok);
        assert.isTrue(taIsolated.traceAudit.passedSeams.includes("seam-ok"));
        assert.isTrue(
          A.some(taIsolated.traceAudit.refusals, (r) =>
            Str.includes("receipt-missing.json")(r.message)
          )
        );

        const taManyReceipts = Array.from(
          { length: 80 },
          () => "receipt-ok.json"
        );
        putFile(dir)(
          "manifest-heavy.json",
          JSON.stringify({
            schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
            seams: Array.from({ length: 20 }, (_, i) => ({
              seamId: i === 0 ? "seam-ok" : `seam-${String(i)}`,
              referenceEntrypoint: "ref.txt",
              portEntrypoint: "port.txt",
              minTicks: 1,
              tolerance: { mode: "exact" },
            })),
          })
        );
        const taTimeout = yield* runRealizeCli([
          "trace-audit",
          "--manifest",
          "manifest-heavy.json",
          ...taManyReceipts,
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "1",
        ]);
        assert.strictEqual(taTimeout.exitCode, 1);
        assert.isDefined(taTimeout.traceAudit);
        assert.isFalse(taTimeout.traceAudit.ok);
        assert.isTrue(
          A.some(taTimeout.traceAudit.refusals, (r) =>
            Str.includes("TIMEOUT")(r.message)
          ),
          JSON.stringify(taTimeout.traceAudit.refusals)
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "verifyModulesIsolated runs subsequent Lean roots after first failure and runCheck propagates auditTimeoutMs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        putFile(dir)(
          "lean/lakefile.toml",
          'name = "demo"\n[[lean_lib]]\nname = "BadMod"\n[[lean_lib]]\nname = "SecondMod"\n'
        );
        putFile(dir)("lean/BadMod.lean", "theorem bad : False := by sorry\n");
        putFile(dir)("lean/SecondMod.lean", "theorem ok : True := trivial\n");
        const isolated = yield* verifyModulesIsolated({
          config: { projectDir: `${dir}/lean`, workspaceDir: dir },
          requests: [
            {
              moduleName: "BadMod",
              specHash: "unpinned",
              sourcePath: "lean/BadMod.lean",
            },
            {
              moduleName: "SecondMod",
              specHash: "unpinned",
              sourcePath: "lean/SecondMod.lean",
            },
          ],
        }).pipe(Effect.provideService(VerifyStepLimit, 2_000));
        assert.strictEqual(isolated.length, 2);
        assert.strictEqual(isolated[0]?.moduleName, "BadMod");
        assert.isFalse(isolated[0]?.ok ?? true);
        assert.strictEqual(isolated[1]?.moduleName, "SecondMod");
        assert.isTrue(
          isolated[1]?.ok === true || isolated[1]?.errorMessage !== undefined
        );

        putFile(dir)(
          "binding.json",
          JSON.stringify({
            schemaVersion: "anti-theater-binding/1",
            moduleName: "Mod",
            artifactPath: "artifact.json",
            target: "f",
            theorem: "t",
            entry: "main",
            seed: 1,
          })
        );
        const antiRes = yield* Effect.result(
          runCli([
            "verify",
            "Mod",
            "--cwd",
            dir,
            "--anti-theater",
            "binding.json",
            "--audit-timeout-ms",
            "1",
          ])
        );
        assert.isTrue(
          Result.isFailure(antiRes) || antiRes.success.exitCode === 2
        );

        const observed = yield* Effect.promise(() =>
          withActiveAuditTimeoutMs({
            ms: 1234,
            fn: () => Promise.resolve(getActiveAuditTimeoutMs()),
          })
        );
        assert.strictEqual(observed, 1234);
        assert.strictEqual(getActiveAuditTimeoutMs(), undefined);

        putFile(dir)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            realize: {
              check: "verify",
              crates: [
                { path: "crates/missing_a", request: "reqs/a.json" },
                { path: "crates/missing_b", request: "reqs/b.json" },
              ],
            },
          })
        );
        const checkReport = yield* runCheck({
          cwd: dir,
          auditTimeoutMs: 2_000,
        });
        assert.isFalse(checkReport.ok);
        const realizeTier = Option.getOrUndefined(
          A.findFirst(checkReport.tiers, (t) => t.tier === "realize")
        );
        assert.isDefined(realizeTier);
        const reports = realizeTier.report;
        assert.isTrue(A.isArray(reports));
        if (A.isArray(reports)) {
          assert.strictEqual(reports.length, 3);
          assert.isDefined(reports[1]);
          assert.isDefined(reports[2]);
        }
        assert.isTrue(Str.includes("missing_a")(realizeTier.summary));
        assert.isTrue(Str.includes("missing_b")(realizeTier.summary));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
