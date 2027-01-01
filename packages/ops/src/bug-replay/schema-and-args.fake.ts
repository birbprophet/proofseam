import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  assignEvalSplits,
  BugProvenanceSchema,
  type BugReplayCommand,
  BugReplayCommandSchema,
  type BugReplayEntry,
  BugReplayEntrySchema,
  type BugReplayExportCommand,
  BugReplayExportCommandSchema,
  BugReplayManifestSchema,
  type BugReplayRunCommand,
  BugReplayRunCommandSchema,
  type BugReplaySummaryCommand,
  BugReplaySummaryCommandSchema,
  type BugReplayVerifyCommand,
  BugReplayVerifyCommandSchema,
  BugSplitFilterSchema,
  BugSplitSchema,
  BugSubsystemSchema,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  DEFAULT_EVAL_FRACTION,
  DEFAULT_EVAL_SEED,
  EscalationLadderSchema,
  evalDigestForId,
  type HoldoutEntry,
  HoldoutEntrySchema,
  HoldoutManifestSchema,
  parseBugReplayArgs,
  parseBugReplayManifest,
  runBugReplayCli,
} from "../bug-replay.ts";
import {
  bugReplayOps,
  makeHoldoutEntry,
  makeSampleManifest,
} from "./support.fake.ts";

const { makeHoldoutManifest } = bugReplayOps;

export const testSchemaAndSplits = () =>
  Effect.gen(function* () {
    assert.strictEqual(DEFAULT_EVAL_FRACTION, 0.2);
    assert.strictEqual(
      DEFAULT_BUG_REPLAY_MANIFEST_PATH,
      "packages/ops/src/bug-replay.manifest.json"
    );
    assert.strictEqual(
      yield* S.decodeEffect(BugProvenanceSchema)("pr-590-named"),
      "pr-590-named"
    );
    assert.strictEqual(
      yield* S.decodeEffect(BugSubsystemSchema)("kcheck"),
      "kcheck"
    );
    assert.strictEqual(yield* S.decodeEffect(BugSplitSchema)("eval"), "eval");
    assert.strictEqual(
      Result.isFailure(S.decodeUnknownResult(BugSplitSchema)("sealed-holdout")),
      true
    );
    assert.strictEqual(
      Result.isFailure(
        S.decodeUnknownResult(BugSplitFilterSchema)("sealed-holdout")
      ),
      true
    );
    assert.strictEqual(
      yield* S.decodeEffect(BugSplitFilterSchema)("all"),
      "all"
    );
    assert.strictEqual(
      yield* S.decodeEffect(EscalationLadderSchema)("WontLint"),
      "WontLint"
    );

    const sample = makeSampleManifest();
    const decodedManifest = yield* S.decodeEffect(BugReplayManifestSchema)(
      sample
    );
    const firstEntry: BugReplayEntry = yield* S.decodeEffect(
      BugReplayEntrySchema
    )(decodedManifest.mutations[0]);
    assert.strictEqual(firstEntry.knownBadSoundness, true);

    const holdoutDecoded = yield* S.decodeEffect(HoldoutManifestSchema)(
      makeHoldoutManifest(makeHoldoutEntry())
    );
    const holdoutEntryDecoded: HoldoutEntry = yield* S.decodeEffect(
      HoldoutEntrySchema
    )(holdoutDecoded.mutations[0]);
    assert.strictEqual(holdoutEntryDecoded.id, "priv-sentinel-id-9f2a");

    const verdict = yield* exhaustive({
      axes: {
        size: [4, 5, 6, 10, 25] as const,
        order: ["forward", "reverse"] as const,
        seedKind: ["default", "alt", "empty"] as const,
        duplicate: [false, true] as const,
        fraction: [0.2, 0, 1] as const,
      },
      prop: (c) =>
        Effect.sync(() => {
          const baseIds = Arr.makeBy(c.size, (i) => `m-${String(i)}`);
          let ids: ReadonlyArray<string>;
          if (c.duplicate) {
            ids = [baseIds[0], ...baseIds];
          } else if (c.order === "reverse") {
            ids = Arr.reverse(baseIds);
          } else {
            ids = baseIds;
          }
          let seed = "";
          if (c.seedKind === "default") seed = DEFAULT_EVAL_SEED;
          else if (c.seedKind === "alt") seed = "alt-seed-v2";
          const res = assignEvalSplits({
            ids,
            seed,
            evalFraction: c.fraction,
          });
          const expectOk =
            seed !== "" &&
            c.fraction === 0.2 &&
            !c.duplicate &&
            c.size >= 5 &&
            c.size % 5 === 0;
          assert.strictEqual(Result.isSuccess(res), expectOk);
          if (expectOk && Result.isSuccess(res)) {
            const evalCount = Arr.filter(
              [...res.success.values()],
              (v) => v === "eval"
            ).length;
            assert.strictEqual(evalCount, c.size / 5);
            const ref = assignEvalSplits({
              ids: baseIds,
              seed,
              evalFraction: c.fraction,
            });
            assert(Result.isSuccess(ref));
            for (const id of baseIds) {
              assert.strictEqual(res.success.get(id), ref.success.get(id));
            }
            const d1 = evalDigestForId({ seed, id: baseIds[0] });
            const d2 = evalDigestForId({ seed, id: baseIds[0] });
            assert.strictEqual(d1, d2);
            assert.strictEqual(d1.length, 64);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");
  });

export const testManifestTampering = () =>
  Effect.gen(function* () {
    const sample = makeSampleManifest();
    const verdict = yield* exhaustive({
      axes: {
        tamper: [
          "none",
          "bad_json",
          "excess_prop",
          "duplicate_id",
          "traversal_path",
          "noop_replace",
          "blank_oracle",
          "survived_soundness",
          "flipped_split",
          "legacy_sealed_split",
          "legacy_holdout_keys",
        ] as const,
      },
      prop: (c) =>
        Effect.sync(() => {
          if (c.tamper === "bad_json") {
            assert.strictEqual(
              Result.isFailure(parseBugReplayManifest("{not json")),
              true
            );
            return;
          }
          type MutVal =
            | undefined
            | null
            | boolean
            | number
            | string
            | ReadonlyArray<MutVal>
            | { readonly [key: string]: MutVal };
          const muts: Array<Record<string, MutVal>> = Arr.map(
            sample.mutations,
            (m) => ({ ...m })
          );
          const first = muts[0];
          assert(first !== undefined);
          const clone =
            c.tamper === "legacy_holdout_keys"
              ? {
                  version: sample.version,
                  holdoutSeed: sample.evalSeed,
                  holdoutFraction: sample.evalFraction,
                  mutations: muts,
                }
              : {
                  version: sample.version,
                  evalSeed: sample.evalSeed,
                  evalFraction: sample.evalFraction,
                  mutations: muts,
                  ...(c.tamper === "excess_prop" ? { extra: true } : {}),
                };
          if (c.tamper === "duplicate_id") {
            const second = muts[1];
            if (second !== undefined) muts[1] = { ...second, id: first["id"] };
          }
          if (c.tamper === "traversal_path") first["file"] = "../escape.rs";
          if (c.tamper === "noop_replace") first["replace"] = first["find"];
          if (c.tamper === "blank_oracle") first["oracle"] = "   ";
          if (c.tamper === "survived_soundness") {
            first["expectedOutcome"] = "survived";
          }
          if (c.tamper === "flipped_split") {
            first["split"] = first["split"] === "dev" ? "eval" : "dev";
          }
          if (c.tamper === "legacy_sealed_split") {
            first["split"] = "sealed-holdout";
          }
          const res = parseBugReplayManifest(JSON.stringify(clone));
          assert.strictEqual(Result.isSuccess(res), c.tamper === "none");
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");
  });

export const testCliHelpAndUsage = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        request: [
          "help",
          "missing",
          "unknown",
          "bad_flag",
          "equals",
          "secret",
          "traversal",
          "control",
        ] as const,
      },
      prop: ({ request }) =>
        Effect.gen(function* () {
          const argv = {
            equals: ["replay", "--check-cmd=private-token"],
            secret: ["verify", "--holdout-manifest=private-token"],
            traversal: ["replay", "--check-cmd", "/tmp/../private-token"],
            control: ["replay", "--check-cmd", "private-token\tcmd"],
            help: ["--help"],
            missing: [],
            unknown: ["unknown"],
            bad_flag: ["verify", "--nope"],
          }[request];
          const res = yield* runBugReplayCli({ argv });
          assert.isFalse(Str.includes("private-token")(res.stderr));
          const help = request === "help";
          assert.strictEqual(res.exitCode, help ? 0 : 2);
          assert.strictEqual(help ? res.stderr : res.stdout, "");
          const output = help ? res.stdout : res.stderr;
          for (const token of [
            "Usage:",
            "summary",
            "verify",
            "export-manifest",
            "replay",
            "--help",
            "--manifest",
            "--source-root",
            "--split",
            "--out",
            "--check-cmd",
            "--check-arg",
            "--timeout-ms",
            "--json",
            "--holdout-manifest",
            "--holdout-sha256",
            "--holdout-details",
          ]) {
            assert.strictEqual(Str.includes(token)(output), true, token);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");
  });

export const testParseBugReplayArgs = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        mode: [
          "summary",
          "verify",
          "export-manifest",
          "replay",
          "bogus",
          "missing",
        ] as const,
        split: ["dev", "eval", "all", "sealed-holdout", "invalid"] as const,
        badCase: [
          "none",
          "duplicate_flag",
          "traversal",
          "unknown_flag",
          "bad_timeout",
          "pin_without_holdout",
          "details_without_holdout",
        ] as const,
        json: [false, true] as const,
      },
      prop: (c) =>
        Effect.gen(function* () {
          const argv: Array<string> = [];
          if (c.mode !== "missing") argv.push(c.mode);
          const manifestVal =
            c.badCase === "traversal" ? "../evil.json" : "m.json";
          if (c.mode !== "missing" && c.mode !== "bogus") {
            argv.push("--manifest", manifestVal);
            if (c.badCase === "duplicate_flag") {
              argv.push("--manifest", "m2.json");
            }
            if (c.mode !== "summary") {
              argv.push("--split", c.split);
            }
            if (c.mode === "verify" || c.mode === "replay") {
              argv.push("--source-root", ".");
            }
            if (c.mode === "export-manifest") {
              argv.push("--out", "out.json");
            }
            if (c.mode === "replay") {
              argv.push("--check-cmd", "true", "--check-arg", "-q");
              if (c.badCase === "bad_timeout") {
                argv.push("--timeout-ms", "0");
              } else {
                argv.push("--timeout-ms", "5000");
              }
            }
            if (c.badCase === "pin_without_holdout") {
              argv.push("--holdout-sha256", Str.repeat(64)("a"));
            }
            if (c.badCase === "details_without_holdout") {
              argv.push("--holdout-details");
            }
            if (c.json && c.mode !== "export-manifest") {
              argv.push("--json");
            }
            if (c.badCase === "unknown_flag") {
              argv.push("--nope");
            }
          }
          const res = parseBugReplayArgs(argv);
          const validMode =
            c.mode === "summary" ||
            c.mode === "verify" ||
            c.mode === "export-manifest" ||
            c.mode === "replay";
          const validSplit =
            c.mode === "summary" ||
            (c.split !== "invalid" && c.split !== "sealed-holdout");
          const validBad =
            c.badCase === "none" ||
            (c.badCase === "bad_timeout" && c.mode !== "replay");
          const expectOk = validMode && validSplit && validBad;
          assert.strictEqual(Result.isSuccess(res), expectOk);
          if (expectOk && Result.isSuccess(res)) {
            const cmd: BugReplayCommand = yield* S.decodeEffect(
              BugReplayCommandSchema
            )(res.success);
            if (cmd.mode === "summary") {
              const typed: BugReplaySummaryCommand = yield* S.decodeEffect(
                BugReplaySummaryCommandSchema
              )(cmd);
              assert.strictEqual(typed.manifestPath, "m.json");
            } else if (cmd.mode === "verify") {
              const typed: BugReplayVerifyCommand = yield* S.decodeEffect(
                BugReplayVerifyCommandSchema
              )(cmd);
              assert.strictEqual(typed.split, c.split);
            } else if (cmd.mode === "export-manifest") {
              const typed: BugReplayExportCommand = yield* S.decodeEffect(
                BugReplayExportCommandSchema
              )(cmd);
              assert.strictEqual(typed.outPath, "out.json");
            } else {
              const typed: BugReplayRunCommand = yield* S.decodeEffect(
                BugReplayRunCommandSchema
              )(cmd);
              assert.strictEqual(typed.checkCmd, "true");
              assert.strictEqual(typed.timeoutMs, 5000);
            }
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");

    const holdoutSplitMix = parseBugReplayArgs([
      "verify",
      "--holdout-manifest",
      "/outside/h.json",
      "--split",
      "eval",
    ]);
    assert.strictEqual(Result.isFailure(holdoutSplitMix), true);
  });
