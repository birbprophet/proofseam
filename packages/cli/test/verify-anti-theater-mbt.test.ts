import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Num from "effect/Number";
import * as Result from "effect/Result";

describe("@proofseam/cli verify and check anti-theater / Assay CLI MBT", () => {
  it.effect(
    "exhaustively rejects invalid flag combinations, empty check --assay entries, and standalone numeric gate options, and documents Assay in help",
    () =>
      Effect.gen(function* () {
        const mutualRun = yield* exhaustive({
          axes: {
            gateArg: [
              ["--assay", "Mod.emit"],
              ["--check-emitters"],
              ["--anti-theater"],
              ["--assay-samples", "10"],
              ["--min-mutant-pct", "90"],
            ] as const,
            json: [false, true] as const,
          },
          prop: ({ gateArg, json }) =>
            Effect.gen(function* () {
              const args = [
                "verify",
                "Mod",
                "--show",
                ...gateArg,
                ...(json ? ["--json"] : []),
              ];
              const ex = yield* Effect.exit(runCli(args));
              assert.isTrue(Exit.isFailure(ex));
            }),
        });
        assert.strictEqual(mutualRun.runs, 10);

        const emptyCheckAssay = yield* exhaustive({
          axes: {
            raw: [",", " ", "Mod.emit,", ",Mod.emit"] as const,
            json: [false, true] as const,
          },
          prop: ({ raw, json }) =>
            Effect.gen(function* () {
              const ex = yield* Effect.exit(
                runCli(["check", "--assay", raw, ...(json ? ["--json"] : [])])
              );
              assert.isTrue(Exit.isFailure(ex));
            }),
        });
        assert.strictEqual(emptyCheckAssay.runs, 8);

        const standaloneNumeric = yield* exhaustive({
          axes: {
            args: [
              ["verify", "Mod", "--assay-samples", "10"],
              ["verify", "Mod", "--anti-theater", "--assay-samples", "10"],
              ["verify", "Mod", "--min-mutant-pct", "90"],
            ] as const,
            json: [false, true] as const,
          },
          prop: ({ args, json }) =>
            Effect.gen(function* () {
              const ex = yield* Effect.exit(
                runCli([...args, ...(json ? ["--json"] : [])])
              );
              assert.isTrue(Exit.isFailure(ex));
            }),
        });
        assert.strictEqual(standaloneNumeric.runs, 6);

        const helpRun = yield* exhaustive({
          axes: {
            subcommand: ["verify", "check"] as const,
            helpFlag: ["--help", "-h"] as const,
          },
          prop: ({ subcommand, helpFlag }) =>
            Effect.gen(function* () {
              const res = yield* runCli([subcommand, helpFlag]);
              assert.strictEqual(res.exitCode, 0);
              assert.include(res.output, "--assay");
              assert.include(res.output, "--anti-theater");
              assert.include(res.output, "--check-emitters");
              assert.notInclude(res.output, "lean-leanassay");
              if (subcommand === "verify") assert.include(res.output, "Assay");
            }),
        });
        assert.strictEqual(helpRun.runs, 4);
      }).pipe(Effect.provide(NodeServices.layer))
  );

  it.effect(
    "validates verify numeric flag bounds and ProofseamConfig verifier schema under generated inputs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0xc11_185,
          runs: 60,
          gen: (t) => ({
            pct: t.int(-5, 110),
            samples: t.int(-2, 0),
            antiTheater: t.int(0, 1) === 1,
            checkEmitters: t.int(0, 1) === 1,
            target: `Mod.emit_${String(t.int(1, 50))}`,
          }),
          prop: ({ pct, samples, antiTheater, checkEmitters, target }) =>
            Effect.gen(function* () {
              const raw = JSON.stringify({
                version: 1,
                mode: "gate",
                verifier: {
                  antiTheater,
                  checkEmitters,
                  assayTargets: [target],
                  minMutantKillPct: pct,
                },
              });
              const decoded = C.decodeProofseamConfig(raw);
              const valid = Num.between(pct, { minimum: 1, maximum: 100 });
              assert.strictEqual(Result.isSuccess(decoded), valid);

              if (!valid) {
                const badPct = yield* Effect.exit(
                  runCli([
                    "verify",
                    "Mod",
                    "--anti-theater",
                    "--min-mutant-pct",
                    String(pct),
                  ])
                );
                assert.isTrue(Exit.isFailure(badPct));
              }
              const badSamples = yield* Effect.exit(
                runCli([
                  "verify",
                  "Mod",
                  "--assay",
                  target,
                  "--assay-samples",
                  String(samples),
                ])
              );
              assert.isTrue(Exit.isFailure(badSamples));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
        assert.strictEqual(completed, 60);
      }).pipe(Effect.provide(NodeServices.layer))
  );
});
