import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { CheckReport, runCli, VerifyGateReport } from "@proofseam/cli";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

const PINNED_EMITTER_LEAN = `namespace Emitter
inductive Verdict where | pass | fail
deriving DecidableEq, Repr

def emitVerdict : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"

theorem emitVerdict_exact (v : Verdict) :
    emitVerdict v = match v with | .pass => "PASS" | .fail => "FAIL" := by
  cases v <;> rfl
end Emitter
`;

const UNPINNED_EMITTER_LEAN = `namespace Emitter
inductive Verdict where | pass | fail | unknown
deriving DecidableEq, Repr

def emitVerdict : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"
  | .unknown => "UNKNOWN"

theorem emitVerdict_nonempty (v : Verdict) : emitVerdict v ≠ "" := by
  cases v <;> decide
end Emitter
`;

const LAKEFILE_TOML = `name = "cli_assay_probe"
defaultTargets = ["Emitter"]

[[lean_lib]]
name = "Emitter"
`;

describe("@proofseam/cli real Lean and Assay verify/check integration MBT", () => {
  it.live(
    "exhaustively enforces real CLI verify and check gated acceptance (exit 0) and refusal (exit 2) against real Lean and Assay",
    () =>
      Effect.gen(function* () {
        const decodeVerify = S.decodeUnknownEffect(
          S.fromJsonString(VerifyGateReport)
        );
        const decodeCheck = S.decodeUnknownEffect(
          S.fromJsonString(CheckReport)
        );
        const runCase = (
          command: "verify" | "check",
          variant: "pinned" | "unpinned"
        ) =>
          Effect.scoped(
            Effect.gen(function* () {
              const dir = yield* Effect.acquireRelease(
                Effect.sync(() =>
                  fs.realpathSync(
                    fs.mkdtempSync(path.join(os.tmpdir(), "ps-cli-assay-"))
                  )
                ),
                (d) =>
                  Effect.sync(() =>
                    fs.rmSync(d, { recursive: true, force: true })
                  )
              );
              const leanDir = path.join(dir, "lean");
              fs.mkdirSync(leanDir, { recursive: true });
              fs.writeFileSync(
                path.join(leanDir, "lakefile.toml"),
                LAKEFILE_TOML,
                "utf8"
              );
              fs.writeFileSync(
                path.join(leanDir, "Emitter.lean"),
                variant === "pinned"
                  ? PINNED_EMITTER_LEAN
                  : UNPINNED_EMITTER_LEAN,
                "utf8"
              );
              const args =
                command === "verify"
                  ? [
                      "verify",
                      "Emitter",
                      "--cwd",
                      dir,
                      "--assay",
                      "Emitter.emitVerdict",
                      "--assay-samples",
                      "5",
                      "--json",
                    ]
                  : ["check", "--cwd", dir, "--check-emitters", "--json"];
              const res = yield* runCli(args);
              assert.strictEqual(res.exitCode, variant === "pinned" ? 0 : 2);
              if (command === "verify") {
                const rep = yield* decodeVerify(res.output);
                assert.strictEqual(rep.ok, variant === "pinned");
                assert.strictEqual(rep.verdict.accepted, variant === "pinned");
                if (variant === "unpinned") {
                  assert.isTrue(rep.verdict.refusals.length > 0);
                  assert.isTrue((rep.assay[0]?.holes ?? 0) > 0);
                }
              } else {
                const rep = yield* decodeCheck(res.output);
                assert.strictEqual(rep.ok, variant === "pinned");
                const tier = Arr.findFirst(
                  rep.tiers,
                  (t) => t.tier === "verifier"
                );
                assert.strictEqual(tier._tag, "Some");
                if (tier._tag === "Some") {
                  assert.strictEqual(tier.value.ok, variant === "pinned");
                  assert.strictEqual(
                    tier.value.exitCode,
                    variant === "pinned" ? 0 : 2
                  );
                }
              }
            })
          );
        const [verifyRun, checkRun] = yield* Effect.all(
          [
            exhaustive({
              axes: { variant: ["pinned", "unpinned"] as const },
              prop: ({ variant }) => runCase("verify", variant),
            }),
            exhaustive({
              axes: { variant: ["pinned", "unpinned"] as const },
              prop: ({ variant }) => runCase("check", variant),
            }),
          ],
          { concurrency: 2 }
        );
        assert.strictEqual(verifyRun.runs + checkRun.runs, 4);
      }).pipe(Effect.provide(NodeServices.layer)),
    120_000
  );
});
