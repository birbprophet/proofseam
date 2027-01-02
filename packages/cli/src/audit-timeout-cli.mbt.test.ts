import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as Deferred from "effect/Deferred";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as ChildProcessSpawner from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  auditTimeoutOps,
  BAD_AUDIT_TIMEOUTS,
  BAD_MCP_TIMEOUTS,
  makeLeanSpySpawner,
  seedRealizeCrates,
  seedTraceAuditFixtures,
} from "./audit-timeout-cli/fixtures.fake.ts";
import { runCheck } from "./cli-check.ts";
import { VerifyStepLimit, verifyModulesIsolated } from "./cli-shared.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import { callMcpTool } from "./mcp.ts";
import { runTuiCheck } from "./tui-host.ts";

const { makeSpyRunCheck, withFakeElanHome } = auditTimeoutOps;

it.live(
  "CLI check, verify, realize, and MCP reject invalid and duplicate --audit-timeout-ms fail-closed",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const v = yield* exhaustive({
          axes: {
            cmd: ["check", "verify"] as const,
            val: BAD_AUDIT_TIMEOUTS,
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

        for (const badMcp of BAD_MCP_TIMEOUTS) {
          const called = yield* callMcpTool("spec_audit", {
            cwd: dir,
            auditTimeoutMs: badMcp,
          });
          assert.isTrue(Result.isSuccess(called));
          if (Result.isSuccess(called))
            assert.isTrue(called.success.isError, String(badMcp));
        }

        seedRealizeCrates(dir);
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

        seedTraceAuditFixtures(dir);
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

        const taTamperedOther = yield* runRealizeCli([
          "trace-audit",
          "--manifest",
          "manifest.json",
          "receipt-ok.json",
          "receipt-tampered-other.json",
          "--cwd",
          dir,
          "--audit-timeout-ms",
          "5000",
        ]);
        assert.strictEqual(taTamperedOther.exitCode, 1);
        assert.isDefined(taTamperedOther.traceAudit);
        assert.isFalse(taTamperedOther.traceAudit.ok);
        assert.isTrue(
          A.some(
            taTamperedOther.traceAudit.refusals,
            (r) => r.seamId === "other" && r.reason === "tampered-digest"
          ),
          JSON.stringify(taTamperedOther.traceAudit.refusals)
        );

        const taManyReceipts = Array.from(
          { length: 80 },
          () => "receipt-ok.json"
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
  { timeout: 60_000 }
);

it.live(
  "verifyModulesIsolated runs subsequent Lean roots after first failure and runCheck propagates auditTimeoutMs",
  () =>
    withConsumer((dir) =>
      withFakeElanHome(dir, (fakeLean) =>
        Effect.gen(function* () {
          putFile(dir)(
            "lean/lakefile.toml",
            'name = "demo"\n[[lean_lib]]\nname = "BadMod"\n[[lean_lib]]\nname = "SecondMod"\n'
          );
          putFile(dir)("lean/BadMod.lean", "theorem bad : False := by sorry\n");
          putFile(dir)("lean/SecondMod.lean", "theorem ok : True := trivial\n");
          const observedIsolated: Array<number> = [];
          const observedIsolatedArgs: Array<ReadonlyArray<string>> = [];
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
          }).pipe(
            Effect.provideService(VerifyStepLimit, 200),
            Effect.provideService(
              ChildProcessSpawner.ChildProcessSpawner,
              makeLeanSpySpawner({
                fakeLean,
                observed: observedIsolated,
                observedArgs: observedIsolatedArgs,
                onLean: (args) =>
                  A.contains(args, "SecondMod") ? "succeed" : "sleep",
              })
            )
          );
          assert.strictEqual(isolated.length, 2);
          assert.strictEqual(isolated[0]?.moduleName, "BadMod");
          assert.isFalse(isolated[0]?.ok ?? true);
          assert.isTrue(
            Str.includes("timed out")(isolated[0]?.errorMessage ?? "") &&
              Str.includes("200ms")(isolated[0]?.errorMessage ?? ""),
            isolated[0]?.errorMessage ?? ""
          );
          assert.strictEqual(isolated[1]?.moduleName, "SecondMod");
          assert.isTrue(
            isolated[1]?.ok === true,
            isolated[1]?.errorMessage ?? ""
          );
          if (isolated[1]?.ok === true) {
            assert.strictEqual(isolated[1].receipt.moduleName, "SecondMod");
            assert.strictEqual(isolated[1].receipt.theoremCount, 1);
          }
          assert.strictEqual(observedIsolated.length, 3);
          assert.isTrue(
            A.every(observedIsolated, (ms) => ms === 200),
            JSON.stringify(observedIsolated)
          );
          assert.isTrue(A.contains(observedIsolatedArgs[0] ?? [], "BadMod"));
          assert.isTrue(A.contains(observedIsolatedArgs[0] ?? [], "build"));
          assert.isTrue(A.contains(observedIsolatedArgs[1] ?? [], "SecondMod"));
          assert.isTrue(A.contains(observedIsolatedArgs[1] ?? [], "build"));
          assert.isTrue(A.contains(observedIsolatedArgs[2] ?? [], "SecondMod"));
          assert.isTrue(A.contains(observedIsolatedArgs[2] ?? [], "audit"));

          putFile(dir)("artifact.json", '{"ok":true}\n');
          const validBindingJson = JSON.stringify({
            moduleName: "Mod",
            target: "f",
            theorem: "t",
            entry: "main",
            seed: 1,
            artifactPath: "artifact.json",
          });
          assert.isTrue(
            Result.isSuccess(C.decodeAntiTheaterBindingJson(validBindingJson))
          );
          putFile(dir)("binding.json", validBindingJson);
          putFile(dir)(
            "lean/Mod.lean",
            "def f : Nat := 1\ntheorem t : f = 1 := rfl\ndef main : Nat := f\n"
          );
          const observedWithFlag: Array<number> = [];
          const observedDefault: Array<number> = [];
          const [antiRes, antiDefaultRes] = yield* Effect.all(
            [
              Effect.result(
                runCli([
                  "verify",
                  "Mod",
                  "--cwd",
                  dir,
                  "--anti-theater",
                  "binding.json",
                  "--audit-timeout-ms",
                  "1",
                ]).pipe(
                  Effect.provideService(
                    ChildProcessSpawner.ChildProcessSpawner,
                    makeLeanSpySpawner({
                      fakeLean,
                      observed: observedWithFlag,
                      onLean: "sleep",
                    })
                  )
                )
              ),
              Effect.result(
                runCli([
                  "verify",
                  "Mod",
                  "--cwd",
                  dir,
                  "--anti-theater",
                  "binding.json",
                ]).pipe(
                  Effect.provideService(
                    ChildProcessSpawner.ChildProcessSpawner,
                    makeLeanSpySpawner({
                      fakeLean,
                      observed: observedDefault,
                      onLean: "fail",
                    })
                  )
                )
              ),
            ],
            { concurrency: 1 }
          );
          const antiOut = Result.isSuccess(antiRes)
            ? antiRes.success.output
            : antiRes.failure.message;
          const antiDefaultOut = Result.isSuccess(antiDefaultRes)
            ? antiDefaultRes.success.output
            : antiDefaultRes.failure.message;
          assert.isTrue(Result.isSuccess(antiRes), antiOut);
          if (Result.isSuccess(antiRes))
            assert.strictEqual(antiRes.success.exitCode, 2, antiOut);
          assert.isAbove(observedWithFlag.length, 0, antiOut);
          assert.isTrue(
            A.every(observedWithFlag, (ms) => ms === 1),
            JSON.stringify(observedWithFlag)
          );
          assert.isFalse(
            Str.includes("Invalid anti-theater binding")(antiOut),
            antiOut
          );
          assert.isFalse(
            Str.includes("committed artifact not found")(antiOut),
            antiOut
          );
          assert.isFalse(Str.includes("Missing executable")(antiOut), antiOut);
          assert.isTrue(
            Str.includes("timed out")(antiOut) && Str.includes("1ms")(antiOut),
            antiOut
          );
          assert.isTrue(Result.isSuccess(antiDefaultRes), antiDefaultOut);
          if (Result.isSuccess(antiDefaultRes))
            assert.strictEqual(
              antiDefaultRes.success.exitCode,
              2,
              antiDefaultOut
            );
          assert.isAbove(observedDefault.length, 0, antiDefaultOut);
          assert.isTrue(
            A.every(observedDefault, (ms) => ms === 60_000),
            JSON.stringify(observedDefault)
          );
          assert.isFalse(
            Str.includes("Missing executable")(antiDefaultOut),
            antiDefaultOut
          );
          assert.isFalse(
            Str.includes("timed out")(antiDefaultOut),
            antiDefaultOut
          );

          const aEntered = yield* Deferred.make<void>();
          const releaseA = yield* Deferred.make<void>();
          const bDone = yield* Deferred.make<void>();
          const observedTimeouts = new Map<string, number | undefined>();
          const fiberA = yield* Effect.forkChild(
            runTuiCheck({
              cwd: dir,
              auditTimeoutMs: 11,
              runCheckFn: makeSpyRunCheck({
                label: "a",
                aEntered,
                releaseA,
                bDone,
                observedTimeouts,
              }),
            })
          );
          const fiberB = yield* Effect.forkChild(
            runTuiCheck({
              cwd: dir,
              auditTimeoutMs: 22,
              runCheckFn: makeSpyRunCheck({
                label: "b",
                aEntered,
                releaseA,
                bDone,
                observedTimeouts,
              }),
            })
          );
          yield* Deferred.await(bDone);
          yield* Deferred.succeed(releaseA, undefined);
          yield* Fiber.join(fiberA);
          yield* Fiber.join(fiberB);
          assert.strictEqual(observedTimeouts.get("a"), 11);
          assert.strictEqual(observedTimeouts.get("b"), 22);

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
          const observedCheck: Array<number> = [];
          const checkReport = yield* runCheck({
            cwd: dir,
            auditTimeoutMs: 2_000,
          }).pipe(
            Effect.provideService(
              ChildProcessSpawner.ChildProcessSpawner,
              makeLeanSpySpawner({
                fakeLean,
                observed: observedCheck,
                onLean: "fail",
              })
            )
          );
          assert.isFalse(checkReport.ok);
          assert.isAbove(observedCheck.length, 0);
          assert.isTrue(
            A.every(observedCheck, (ms) => ms === 2_000),
            JSON.stringify(observedCheck)
          );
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
      )
    ).pipe(Effect.provide(NodeServices.layer)),
  { timeout: 60_000 }
);
