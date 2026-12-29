import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { BINDING, plantLive } from "./anti-theater-harness.fake.ts";
import { withConsumer } from "./consumer-harness.fake.ts";
import { runCli, VerifyAntiTheaterReport, VerifyRefusal } from "./index.ts";

const TIMEOUT = 180_000;
const MINTS = ["golden", "foreign pin"] as const;

it.live(
  "mints a sealed anti-theater receipt from verify only against the pinned spec",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const put = plantLive(dir);
        put("golden.json", JSON.stringify(BINDING));
        const mint = (extra: ReadonlyArray<string>) =>
          runCli([
            "verify",
            "Live",
            "--cwd",
            dir,
            "--anti-theater",
            "golden.json",
            "--json",
            ...extra,
          ]);
        const minted = yield* Effect.all(
          {
            golden: mint([]),
            "foreign pin": mint(["--spec-hash", C.sha256Digest("foreign")]),
          },
          { concurrency: 2 }
        );
        const verdict = yield* exhaustive({
          axes: { kind: MINTS },
          prop: ({ kind }) =>
            Effect.gen(function* () {
              const { output, exitCode } = minted[kind];
              assert.strictEqual(exitCode, kind === "golden" ? 0 : 2, output);
              if (kind !== "golden") {
                const { error } = yield* S.decodeEffect(
                  S.fromJsonString(VerifyRefusal)
                )(output);
                assert.include(error.message, "pinned");
                return;
              }
              const report = yield* S.decodeEffect(
                S.fromJsonString(VerifyAntiTheaterReport)
              )(output, { onExcessProperty: "error" });
              assert.strictEqual(
                report.minted.policyDigest,
                report.receipt.policy?.policyDigest
              );
              assert.strictEqual(
                report.minted.specHash,
                report.receipt.specHash
              );
              put("receipt.json", JSON.stringify(report.minted.receipt));
              const gated = yield* runCli([
                "gate",
                "anti-theater",
                path.join(dir, "receipt.json"),
              ]);
              assert.strictEqual(gated.exitCode, 0, gated.output);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
