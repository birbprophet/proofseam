import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as Cli from "../src/index.ts";

const withTempDir = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      return yield* use(dir);
    })
  );

it.effect(
  "validates ProofseamConfig.verifier fail-closed across valid and invalid inputs",
  () =>
    Effect.gen(function* () {
      const badTargets = [[], [""], ["   "], [" emit"], ["emit "]] as const;
      const badSamples = [0, -1, -100, 100_001, 1.5] as const;
      const verdict = yield* checkTape({
        seed: 0xc11_a55a,
        runs: 120,
        gen: (t) => ({
          checkEmitters: t.int(0, 1) === 1,
          samples: t.int(1, 100_000),
          targetIdx: t.int(0, 9),
          badTarget: t.pick(badTargets) ?? [],
          badSample: t.pick(badSamples) ?? 0,
        }),
        prop: (c) =>
          Effect.sync(() => {
            const okRaw = JSON.stringify({
              version: 1,
              verifier: {
                checkEmitters: c.checkEmitters,
                assayTargets: [`emit_${String(c.targetIdx)}`],
                assaySamples: c.samples,
              },
            });
            const ok = C.decodeProofseamConfig(okRaw);
            assert.isTrue(Result.isSuccess(ok), okRaw);
            if (Result.isSuccess(ok)) {
              assert.strictEqual(
                ok.success.verifier?.checkEmitters,
                c.checkEmitters
              );
              assert.strictEqual(ok.success.verifier?.assaySamples, c.samples);
            }
            const badT = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                verifier: { assayTargets: c.badTarget },
              })
            );
            assert.isTrue(Result.isFailure(badT));
            const badS = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                verifier: { checkEmitters: true, assaySamples: c.badSample },
              })
            );
            assert.isTrue(Result.isFailure(badS));
            const excess = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                verifier: { checkEmitters: true, unknownField: 1 },
              })
            );
            assert.isTrue(Result.isFailure(excess));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.live(
  "rejects empty --assay entries, standalone --assay-samples, bad ranges, and missing lakefile fail-closed",
  () =>
    withTempDir("cli-assay-val-", (dir) =>
      Effect.gen(function* () {
        const emptyAssayArgs = [
          "",
          ",",
          "emit,",
          ",emit",
          " , ",
          "a,,b",
        ] as const;
        const badSampleArgs = ["0", "-5", "100001", "abc", "1.5"] as const;
        const run = (av: ReadonlyArray<string>) =>
          Effect.result(
            Cli.runCli(av).pipe(Effect.provide(NodeServices.layer))
          );
        const verdict = yield* checkTape({
          seed: 0xc11_b001,
          runs: 24,
          gen: (t) => ({
            emptyArg: t.pick(emptyAssayArgs) ?? "",
            badSample: t.pick(badSampleArgs) ?? "0",
            goodSample: String(t.int(1, 500)),
          }),
          prop: ({ emptyArg, badSample, goodSample }) =>
            Effect.gen(function* () {
              const vEmpty = yield* run([
                "verify",
                "Demo",
                "--cwd",
                dir,
                "--assay",
                emptyArg,
              ]);
              assert.isTrue(Result.isFailure(vEmpty));
              if (Result.isFailure(vEmpty))
                assert.strictEqual(vEmpty.failure.code, "usage");

              const cEmpty = yield* run([
                "check",
                "--cwd",
                dir,
                "--assay",
                emptyArg,
              ]);
              assert.isTrue(Result.isFailure(cEmpty));
              if (Result.isFailure(cEmpty))
                assert.strictEqual(cEmpty.failure.code, "usage");

              const vAlone = yield* run([
                "verify",
                "Demo",
                "--cwd",
                dir,
                "--assay-samples",
                goodSample,
              ]);
              assert.isTrue(Result.isFailure(vAlone));
              if (Result.isFailure(vAlone))
                assert.strictEqual(vAlone.failure.code, "usage");

              const cAlone = yield* run([
                "check",
                "--cwd",
                dir,
                "--assay-samples",
                goodSample,
              ]);
              assert.isTrue(Result.isFailure(cAlone));
              if (Result.isFailure(cAlone))
                assert.strictEqual(cAlone.failure.code, "usage");

              const vBadSample = yield* run([
                "verify",
                "Demo",
                "--cwd",
                dir,
                "--check-emitters",
                "--assay-samples",
                badSample,
              ]);
              assert.isTrue(Result.isFailure(vBadSample));
              if (Result.isFailure(vBadSample))
                assert.strictEqual(vBadSample.failure.code, "usage");

              const vShowConflict = yield* run([
                "verify",
                "Demo",
                "--cwd",
                dir,
                "--show",
                "--check-emitters",
              ]);
              assert.isTrue(Result.isFailure(vShowConflict));
              if (Result.isFailure(vShowConflict))
                assert.strictEqual(vShowConflict.failure.code, "usage");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const noLakefile = yield* run([
          "check",
          "--cwd",
          dir,
          "--check-emitters",
        ]);
        assert.isTrue(Result.isFailure(noLakefile));
        if (Result.isFailure(noLakefile)) {
          assert.strictEqual(noLakefile.failure.code, "config");
          assert.isTrue(Str.includes("Assay")(noLakefile.failure.message));
        }

        fs.writeFileSync(
          path.join(dir, "proofseam.json"),
          JSON.stringify({ version: 1, verifier: { assaySamples: 50 } })
        );
        const cfgSamplesAlone = yield* run(["check", "--cwd", dir]);
        assert.isTrue(Result.isFailure(cfgSamplesAlone));
        if (Result.isFailure(cfgSamplesAlone))
          assert.strictEqual(cfgSamplesAlone.failure.code, "usage");

        const vHelp = yield* run(["verify", "--help"]);
        assert.isTrue(Result.isSuccess(vHelp));
        if (Result.isSuccess(vHelp)) {
          assert.isTrue(Str.includes("Assay")(vHelp.success.output));
          assert.isFalse(Str.includes("lean-leanassay")(vHelp.success.output));
        }
        const cHelp = yield* run(["check", "--help"]);
        assert.isTrue(Result.isSuccess(cHelp));
        if (Result.isSuccess(cHelp)) {
          assert.isTrue(Str.includes("Assay")(cHelp.success.output));
          assert.isFalse(Str.includes("lean-leanassay")(cHelp.success.output));
        }
      })
    ),
  30_000
);
