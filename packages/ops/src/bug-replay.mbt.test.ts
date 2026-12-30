import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  BugProvenanceSchema,
  BugReplayCommandSchema,
  BugReplayEntrySchema,
  BugReplayExportCommandSchema,
  BugReplayManifestSchema,
  BugReplayRunCommandSchema,
  BugReplaySummaryCommandSchema,
  BugReplayVerifyCommandSchema,
  BugSplitFilterSchema,
  BugSplitSchema,
  BugSubsystemSchema,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  DEFAULT_HOLDOUT_FRACTION,
  DEFAULT_HOLDOUT_SEED,
  EscalationLadderSchema,
  assignHoldoutSplits,
  computeEscalationSummary,
  filterEntriesBySplit,
  formatEscalationSummary,
  formatTargetVerification,
  holdoutDigestForId,
  parseBugReplayArgs,
  parseBugReplayManifest,
  runBugReplay,
  runBugReplayCli,
  toKcheckBenchManifest,
  verifyBugReplayTargets,
  type BugProvenance,
  type BugReplayCommand,
  type BugReplayEntry,
  type BugReplayExecutionReport,
  type BugReplayExportCommand,
  type BugReplayManifest,
  type BugReplayRunCommand,
  type BugReplaySummaryCommand,
  type BugReplayVerifyCommand,
  type BugSplit,
  type BugSplitFilter,
  type BugSubsystem,
  type EscalationLadder,
  type EscalationSummary,
  type TargetVerificationReport,
  type TargetVerificationRow,
} from "./bug-replay.ts";
import { parseMutationManifest } from "./kcheck-bench.ts";

const TIMEOUT = 60_000;
const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");

const withTempDir = <A, E>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E>
): Effect.Effect<A, E> =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const makeSampleManifest = (seed = DEFAULT_HOLDOUT_SEED): BugReplayManifest => {
  const specs: ReadonlyArray<{
    readonly id: string;
    readonly provenance: BugProvenance;
    readonly subsystem: BugSubsystem;
    readonly ladder: EscalationLadder;
    readonly file: string;
    readonly find: string;
    readonly replace: string;
  }> = [
    {
      id: "case-a",
      provenance: "pr-590-named",
      subsystem: "kcheck",
      ladder: "WontHold",
      file: "src/a.txt",
      find: "ALPHA=1",
      replace: "ALPHA=0",
    },
    {
      id: "case-b",
      provenance: "pr-590-reconstructed",
      subsystem: "kcheck",
      ladder: "WontLint",
      file: "src/b.txt",
      find: "BETA=1",
      replace: "BETA=0",
    },
    {
      id: "case-c",
      provenance: "commit-fix",
      subsystem: "witness",
      ladder: "WontCompile",
      file: "src/c.txt",
      find: "GAMMA=1",
      replace: "GAMMA=0",
    },
    {
      id: "case-d",
      provenance: "soundness-fixture",
      subsystem: "contract",
      ladder: "WontHold",
      file: "src/d.txt",
      find: "DELTA=1",
      replace: "DELTA=0",
    },
    {
      id: "case-e",
      provenance: "soundness-fixture",
      subsystem: "core",
      ladder: "WontHold",
      file: "src/e.txt",
      find: "EPSILON=1",
      replace: "EPSILON=0",
    },
  ];
  const splitsRes = assignHoldoutSplits({
    ids: Arr.map(specs, (s) => s.id),
    seed,
    holdoutFraction: DEFAULT_HOLDOUT_FRACTION,
  });
  if (Result.isFailure(splitsRes)) throw new Error(splitsRes.failure);
  const splits = splitsRes.success;
  const rows: ReadonlyArray<BugReplayEntry> = Arr.map(specs, (s) => {
    const split: BugSplit = splits.get(s.id) ?? "dev";
    return {
      id: s.id,
      sourceRef: "test-ref",
      provenance: s.provenance,
      subsystem: s.subsystem,
      split,
      ladder: s.ladder,
      oracle: "check-oracle",
      knownBadSoundness: true,
      file: s.file,
      find: s.find,
      replace: s.replace,
      expectedOutcome: "killed",
    };
  });
  const [first, ...rest] = rows;
  if (first === undefined) throw new Error("sample manifest empty");
  return {
    version: 1,
    holdoutSeed: seed,
    holdoutFraction: DEFAULT_HOLDOUT_FRACTION,
    mutations: [first, ...rest],
  };
};

it.effect(
  "schema exports round-trip and assignHoldoutSplits enforces exact deterministic 80/20 partitions",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(DEFAULT_HOLDOUT_FRACTION, 0.2);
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
      assert.strictEqual(
        yield* S.decodeEffect(BugSplitSchema)("sealed-holdout"),
        "sealed-holdout"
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
            if (c.seedKind === "default") seed = DEFAULT_HOLDOUT_SEED;
            else if (c.seedKind === "alt") seed = "alt-seed-v2";
            const res = assignHoldoutSplits({
              ids,
              seed,
              holdoutFraction: c.fraction,
            });
            const expectOk =
              seed !== "" &&
              c.fraction === 0.2 &&
              !c.duplicate &&
              c.size >= 5 &&
              c.size % 5 === 0;
            assert.strictEqual(Result.isSuccess(res), expectOk);
            if (!expectOk || Result.isFailure(res)) return;
            const holdoutCount = Arr.filter(
              [...res.success.values()],
              (v) => v === "sealed-holdout"
            ).length;
            assert.strictEqual(holdoutCount, c.size / 5);
            const ref = assignHoldoutSplits({
              ids: baseIds,
              seed,
              holdoutFraction: c.fraction,
            });
            assert.strictEqual(Result.isSuccess(ref), true);
            if (Result.isFailure(ref)) return;
            for (const id of baseIds) {
              assert.strictEqual(res.success.get(id), ref.success.get(id));
            }
            const d1 = holdoutDigestForId({ seed, id: baseIds[0] });
            const d2 = holdoutDigestForId({ seed, id: baseIds[0] });
            assert.strictEqual(d1, d2);
            assert.strictEqual(d1.length, 64);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    }),
  TIMEOUT
);

it.effect(
  "parseBugReplayManifest fails closed on tampering, split skew, survived soundness fixtures, and bad paths",
  () =>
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
            const muts: Array<Record<string, unknown>> = Arr.map(
              sample.mutations,
              (m) => ({ ...m })
            );
            const first = muts[0];
            assert.notStrictEqual(first, undefined);
            if (first === undefined) return;
            const clone = {
              version: sample.version,
              holdoutSeed: sample.holdoutSeed,
              holdoutFraction: sample.holdoutFraction,
              mutations: muts,
              ...(c.tamper === "excess_prop" ? { extra: true } : {}),
            };
            if (c.tamper === "duplicate_id") {
              const second = muts[1];
              if (second !== undefined)
                muts[1] = { ...second, id: first["id"] };
            }
            if (c.tamper === "traversal_path") first["file"] = "../escape.rs";
            if (c.tamper === "noop_replace") first["replace"] = first["find"];
            if (c.tamper === "blank_oracle") first["oracle"] = "   ";
            if (c.tamper === "survived_soundness") {
              first["expectedOutcome"] = "survived";
            }
            if (c.tamper === "flipped_split") {
              first["split"] =
                first["split"] === "dev" ? "sealed-holdout" : "dev";
            }
            const res = parseBugReplayManifest(JSON.stringify(clone));
            assert.strictEqual(Result.isSuccess(res), c.tamper === "none");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    }),
  TIMEOUT
);

it.effect(
  "parseBugReplayArgs validates all subcommands and fails closed on invalid flags",
  () =>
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
          split: ["dev", "sealed-holdout", "all", "invalid"] as const,
          badCase: [
            "none",
            "duplicate_flag",
            "traversal",
            "unknown_flag",
            "bad_timeout",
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
            const validSplit = c.mode === "summary" || c.split !== "invalid";
            const validBad =
              c.badCase === "none" ||
              (c.badCase === "bad_timeout" && c.mode !== "replay");
            const expectOk = validMode && validSplit && validBad;
            assert.strictEqual(Result.isSuccess(res), expectOk);
            if (!expectOk || Result.isFailure(res)) return;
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
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    }),
  TIMEOUT
);

it.effect(
  "committed bug-replay.manifest.json enforces 80/20 split, ladder coverage, PR #590 provenance, and 25/25 exact repo matches",
  () =>
    Effect.sync(() => {
      const manifestPath = path.join(
        REPO_ROOT,
        DEFAULT_BUG_REPLAY_MANIFEST_PATH
      );
      const raw = fs.readFileSync(manifestPath, "utf8");
      const parsed = parseBugReplayManifest(raw);
      assert.strictEqual(Result.isSuccess(parsed), true);
      if (Result.isFailure(parsed)) return;
      const manifest = parsed.success;

      const summary: EscalationSummary = computeEscalationSummary(manifest);
      assert.strictEqual(summary.total, 25);
      assert.strictEqual(summary.devCount, 20);
      assert.strictEqual(summary.holdoutCount, 5);
      assert.strictEqual(summary.holdoutRatio, 0.2);
      assert.strictEqual(summary.knownBadSoundnessCount, 25);
      assert.strictEqual(summary.byProvenance["pr-590-named"], 3);
      assert.strictEqual(summary.byProvenance["pr-590-reconstructed"], 13);
      assert.strictEqual(summary.byLadder.WontCompile > 0, true);
      assert.strictEqual(summary.byLadder.WontLint > 0, true);
      assert.strictEqual(summary.byLadder.WontHold > 0, true);
      assert.strictEqual(
        summary.byLadder.WontCompile +
          summary.byLadder.WontLint +
          summary.byLadder.WontHold,
        summary.total
      );
      assert.strictEqual(
        summary.byProvenance["pr-590-named"] +
          summary.byProvenance["pr-590-reconstructed"] +
          summary.byProvenance["commit-fix"] +
          summary.byProvenance["soundness-fixture"],
        summary.total
      );
      assert.strictEqual(
        summary.bySubsystem.kcheck +
          summary.bySubsystem.witness +
          summary.bySubsystem.verifier +
          summary.bySubsystem.contract +
          summary.bySubsystem.ops +
          summary.bySubsystem.core,
        summary.total
      );

      const devEntries = filterEntriesBySplit({ manifest, split: "dev" });
      const holdoutEntries = filterEntriesBySplit({
        manifest,
        split: "sealed-holdout",
      });
      const allEntries = filterEntriesBySplit({ manifest, split: "all" });
      assert.strictEqual(devEntries.length, 20);
      assert.strictEqual(holdoutEntries.length, 5);
      assert.strictEqual(allEntries.length, 25);
      const devSet = new Set(Arr.map(devEntries, (e) => e.id));
      for (const h of holdoutEntries) {
        assert.strictEqual(devSet.has(h.id), false);
      }

      const filters: ReadonlyArray<BugSplitFilter> = [
        "dev",
        "sealed-holdout",
        "all",
      ];
      for (const split of filters) {
        const projected = toKcheckBenchManifest({ manifest, split });
        assert.strictEqual(Result.isSuccess(projected), true);
        if (Result.isFailure(projected)) return;
        const roundTrip = parseMutationManifest(
          JSON.stringify(projected.success)
        );
        assert.strictEqual(Result.isSuccess(roundTrip), true);
      }

      const verifiedRes = verifyBugReplayTargets({
        manifest,
        sourceRoot: REPO_ROOT,
        split: "all",
      });
      assert.strictEqual(Result.isSuccess(verifiedRes), true);
      if (Result.isFailure(verifiedRes)) return;
      const report: TargetVerificationReport = verifiedRes.success;
      assert.strictEqual(report.total, 25);
      assert.strictEqual(report.passed, 25);
      assert.strictEqual(report.failed, 0);
      assert.strictEqual(report.ok, true);
      const row: TargetVerificationRow | undefined = report.rows[0];
      assert.strictEqual(row?.matchedOnce, true);
      assert.strictEqual(row?.restoredExact, true);

      const formattedSummary = formatEscalationSummary(summary);
      assert.strictEqual(
        Str.includes("total=25 dev=20")(formattedSummary),
        true
      );
      const formattedVerify = formatTargetVerification(report);
      assert.strictEqual(
        Str.includes("passed=25 failed=0")(formattedVerify),
        true
      );
    }),
  TIMEOUT
);

it.effect(
  "runBugReplay and runBugReplayCli isolate mutations, enforce exact restoration, and account kills by ladder",
  () =>
    withTempDir("proofseam-bug-replay-test-", (dir) =>
      Effect.gen(function* () {
        const sample = makeSampleManifest();
        const manifestPath = path.join(dir, "manifest.json");
        const exportedPath = path.join(dir, "exported.json");
        const srcDir = path.join(dir, "src");
        fs.mkdirSync(srcDir, { recursive: true });
        fs.writeFileSync(manifestPath, JSON.stringify(sample, null, 2), "utf8");
        for (const entry of sample.mutations) {
          fs.writeFileSync(
            path.join(dir, entry.file),
            `HEADER\n${entry.find}\nFOOTER\n`,
            "utf8"
          );
        }

        const summaryCli = yield* runBugReplayCli({
          argv: ["summary", "--manifest", manifestPath, "--json"],
        });
        assert.strictEqual(summaryCli.exitCode, 0);
        assert.strictEqual(
          Str.includes('"holdoutCount": 1')(summaryCli.stdout),
          true
        );

        const verifyCli = yield* runBugReplayCli({
          argv: [
            "verify",
            "--manifest",
            manifestPath,
            "--source-root",
            dir,
            "--split",
            "all",
          ],
        });
        assert.strictEqual(verifyCli.exitCode, 0);

        const exportCli = yield* runBugReplayCli({
          argv: [
            "export-manifest",
            "--manifest",
            manifestPath,
            "--split",
            "dev",
            "--out",
            exportedPath,
          ],
        });
        assert.strictEqual(exportCli.exitCode, 0);
        const exportedRaw = fs.readFileSync(exportedPath, "utf8");
        assert.strictEqual(
          Result.isSuccess(parseMutationManifest(exportedRaw)),
          true
        );

        const badCli = yield* runBugReplayCli({ argv: ["unknown"] });
        assert.strictEqual(badCli.exitCode, 2);

        const killedReport: BugReplayExecutionReport = yield* runBugReplay({
          options: {
            mode: "replay",
            manifestPath,
            sourceRoot: dir,
            split: "all",
            checkCmd: "check",
            checkArgs: [],
            timeoutMs: 5000,
            json: true,
          },
          deps: {
            runCheck: () =>
              Result.succeed({ exitCode: 1, signal: null, timedOut: false }),
          },
        });
        assert.strictEqual(killedReport.ok, true);
        assert.strictEqual(killedReport.replay.killed, 5);
        assert.strictEqual(killedReport.byLadder.WontCompile.killed, 1);
        assert.strictEqual(killedReport.byLadder.WontLint.killed, 1);
        assert.strictEqual(killedReport.byLadder.WontHold.killed, 3);

        const survivorCli = yield* runBugReplayCli({
          argv: [
            "replay",
            "--manifest",
            manifestPath,
            "--source-root",
            dir,
            "--split",
            "sealed-holdout",
            "--check-cmd",
            "check",
          ],
          deps: {
            runCheck: () =>
              Result.succeed({ exitCode: 0, signal: null, timedOut: false }),
          },
        });
        assert.strictEqual(survivorCli.exitCode, 1);

        for (const entry of sample.mutations) {
          const live = fs.readFileSync(path.join(dir, entry.file), "utf8");
          assert.strictEqual(live, `HEADER\n${entry.find}\nFOOTER\n`);
        }
      })
    ),
  TIMEOUT
);
