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

theorem emitVerdict_nonempty (v : Verdict) :
    0 < (emitVerdict v).length := by
  cases v <;> decide
end Emitter
`;

const UNPINNED_DEP_LEAN = `namespace Dep
def hidden (b : Bool) : String := if b then "Y" else "N"

theorem hidden_nonempty (b : Bool) : 0 < (hidden b).length := by
  cases b <;> decide
end Dep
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
        const run = yield* exhaustive({
          axes: { variant: ["pinned", "unpinned"] as const },
          prop: ({ variant }) =>
            Effect.scoped(
              Effect.gen(function* () {
                const pinned = variant === "pinned";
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
                  pinned ? PINNED_EMITTER_LEAN : UNPINNED_EMITTER_LEAN,
                  "utf8"
                );
                const verified = yield* runCli([
                  "verify",
                  "Emitter",
                  "--cwd",
                  dir,
                  "--assay",
                  "Emitter.emitVerdict",
                  "--assay-samples",
                  "5",
                  "--json",
                ]);
                assert.strictEqual(verified.exitCode, pinned ? 0 : 2);
                const rep = yield* decodeVerify(verified.output);
                assert.strictEqual(rep.ok, pinned);
                assert.strictEqual(rep.verdict.accepted, pinned);
                if (!pinned) {
                  assert.isTrue(rep.verdict.refusals.length > 0);
                  assert.isTrue((rep.assay[0]?.holes ?? 0) > 0);
                }
                if (!pinned) {
                  fs.writeFileSync(
                    path.join(leanDir, "Dep.lean"),
                    UNPINNED_DEP_LEAN,
                    "utf8"
                  );
                  fs.writeFileSync(
                    path.join(leanDir, "Emitter.lean"),
                    `import Dep\n${PINNED_EMITTER_LEAN}`,
                    "utf8"
                  );
                }
                const checked = yield* runCli([
                  "check",
                  "--cwd",
                  dir,
                  "--check-emitters",
                  "--assay-samples",
                  "5",
                  "--json",
                ]);
                assert.strictEqual(checked.exitCode, pinned ? 0 : 2);
                const check = yield* decodeCheck(checked.output);
                assert.strictEqual(check.ok, pinned);
                const tier = Arr.findFirst(
                  check.tiers,
                  (t) => t.tier === "verifier"
                );
                assert.strictEqual(tier._tag, "Some");
                if (tier._tag === "Some") {
                  assert.strictEqual(tier.value.ok, pinned);
                  assert.strictEqual(tier.value.exitCode, pinned ? 0 : 2);
                  assert.include(
                    tier.value.summary,
                    "Emitter.emitVerdict=sound"
                  );
                  if (!pinned)
                    assert.include(tier.value.summary, "Dep.hidden=vacuous");
                }
              })
            ),
        });
        assert.strictEqual(run.runs, 2);
      }).pipe(Effect.provide(NodeServices.layer)),
    120_000
  );
});
