import { ChildProcess, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { channel } from "node:diagnostics_channel";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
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
  DEFAULT_EVAL_FRACTION,
  DEFAULT_EVAL_SEED,
  EscalationLadderSchema,
  HoldoutEntrySchema,
  HoldoutManifestSchema,
  MAX_HOLDOUT_MANIFEST_BYTES,
  assignEvalSplits,
  computeEscalationSummary,
  evalDigestForId,
  filterEntriesBySplit,
  formatEscalationSummary,
  formatTargetVerification,
  parseBugReplayArgs,
  parseBugReplayManifest,
  runBugReplay,
  runBugReplayCli,
  matchesReplayIds,
  matchesRecordedProjection,
  publicReplayVerdict,
  matchesScoredOutcomes,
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
  type HoldoutEntry,
  type HoldoutManifest,
  type TargetVerificationReport,
  type TargetVerificationRow,
} from "./bug-replay.ts";
import {
  equivalenceSummary,
  installCheckStop,
  type MutationReplayReport,
  parseMutationManifest,
  runBenchCli,
} from "./kcheck-bench.ts";

const equivalentIds = ["pr590-fit-bvar-ignore-none"];

const TIMEOUT = 60_000;
const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");

const sha256Hex = (data: string | Uint8Array): string =>
  createHash("sha256").update(data).digest("hex");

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

const makeSampleManifest = (seed = DEFAULT_EVAL_SEED): BugReplayManifest => {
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
  const splitsRes = assignEvalSplits({
    ids: Arr.map(specs, (s) => s.id),
    seed,
    evalFraction: DEFAULT_EVAL_FRACTION,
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
    evalSeed: seed,
    evalFraction: DEFAULT_EVAL_FRACTION,
    mutations: [first, ...rest],
  };
};

const observedCheck = (entry?: HoldoutEntry) =>
  Result.succeed({
    exitCode: entry === undefined ? 0 : 1,
    signal: null,
    timedOut: false,
    evidence:
      entry === undefined
        ? ""
        : JSON.stringify([entry.ladder, entry.oracle]) + "\n",
  });

const makeHoldoutEntry = (overrides?: Partial<HoldoutEntry>): HoldoutEntry => ({
  id: overrides?.id ?? "priv-sentinel-id-9f2a",
  sourceRef: overrides?.sourceRef ?? "priv-ref-7c1d",
  provenance: overrides?.provenance ?? "soundness-fixture",
  subsystem: overrides?.subsystem ?? "core",
  ladder: overrides?.ladder ?? "WontHold",
  oracle: overrides?.oracle ?? "priv-oracle-cmd-4b8f",
  knownBadSoundness: overrides?.knownBadSoundness ?? true,
  file: overrides?.file ?? "secret_dir/priv_target_8e4b.txt",
  find: overrides?.find ?? "PRIV_FIND_TOKEN_3a6c",
  replace: overrides?.replace ?? "PRIV_REPLACE_TOKEN_5d2e",
  expectedOutcome: overrides?.expectedOutcome ?? "killed",
});

const makeHoldoutManifest = (
  first: HoldoutEntry,
  ...rest: ReadonlyArray<HoldoutEntry>
): HoldoutManifest => ({
  version: 1,
  mutations: [first, ...rest],
});

it.effect(
  "schema exports round-trip and assignEvalSplits enforces exact deterministic 80/20 partitions",
  () =>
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
        Result.isFailure(
          S.decodeUnknownResult(BugSplitSchema)("sealed-holdout")
        ),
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
            if (!expectOk || Result.isFailure(res)) return;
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
            assert.strictEqual(Result.isSuccess(ref), true);
            if (Result.isFailure(ref)) return;
            for (const id of baseIds) {
              assert.strictEqual(res.success.get(id), ref.success.get(id));
            }
            const d1 = evalDigestForId({ seed, id: baseIds[0] });
            const d2 = evalDigestForId({ seed, id: baseIds[0] });
            assert.strictEqual(d1, d2);
            assert.strictEqual(d1.length, 64);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    }),
  TIMEOUT
);

it.effect(
  "parseBugReplayManifest fails closed on tampering, split skew, legacy split, survived soundness fixtures, and bad paths",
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
            const muts: Array<Record<string, unknown>> = Arr.map(
              sample.mutations,
              (m) => ({ ...m })
            );
            const first = muts[0];
            assert.notStrictEqual(first, undefined);
            if (first === undefined) return;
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
    }),
  TIMEOUT
);

it.effect(
  "CLI help and usage errors list every command and flag on the expected stream",
  () =>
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
    }),
  TIMEOUT
);

it.effect(
  "parseBugReplayArgs validates all subcommands and fails closed on invalid or legacy flags",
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

      const holdoutSplitMix = parseBugReplayArgs([
        "verify",
        "--holdout-manifest",
        "/outside/h.json",
        "--split",
        "eval",
      ]);
      assert.strictEqual(Result.isFailure(holdoutSplitMix), true);
    }),
  TIMEOUT
);

it.effect(
  "committed bug-replay.manifest.json enforces 80/20 dev/eval split, ladder coverage, PR #590 provenance, and 25/25 exact repo matches",
  () =>
    Effect.sync(() => {
      const manifestPath = path.join(
        REPO_ROOT,
        DEFAULT_BUG_REPLAY_MANIFEST_PATH
      );
      const raw = fs.readFileSync(manifestPath, "utf8");
      assert.strictEqual(Str.includes("sealed-holdout")(raw), false);
      assert.strictEqual(Str.includes("holdout")(raw), false);
      const parsed = parseBugReplayManifest(raw);
      assert.strictEqual(Result.isSuccess(parsed), true);
      if (Result.isFailure(parsed)) return;
      const manifest = parsed.success;

      const summary: EscalationSummary = computeEscalationSummary(manifest);
      assert.strictEqual(summary.total, 25);
      assert.strictEqual(summary.devCount, 20);
      assert.strictEqual(summary.evalCount, 5);
      assert.strictEqual(summary.evalRatio, 0.2);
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
      const evalEntries = filterEntriesBySplit({ manifest, split: "eval" });
      const allEntries = filterEntriesBySplit({ manifest, split: "all" });
      assert.strictEqual(devEntries.length, 20);
      assert.strictEqual(evalEntries.length, 5);
      assert.strictEqual(allEntries.length, 25);
      const devSet = new Set(Arr.map(devEntries, (e) => e.id));
      for (const e of evalEntries) {
        assert.strictEqual(devSet.has(e.id), false);
      }

      const filters: ReadonlyArray<BugSplitFilter> = ["dev", "eval", "all"];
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
        Str.includes("total=25 dev=20 eval=5")(formattedSummary),
        true
      );
      assert.strictEqual(Str.includes("sealed")(formattedSummary), false);
      assert.strictEqual(Str.includes("holdout")(formattedSummary), false);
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
          Str.includes('"evalCount": 1')(summaryCli.stdout),
          true
        );
        assert.strictEqual(Str.includes("holdout")(summaryCli.stdout), false);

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

        const link = path.join(dir, "export-link");
        fs.symlinkSync(exportedPath, link);
        const refused = yield* runBugReplayCli({
          argv: [
            "export-manifest",
            "--manifest",
            manifestPath,
            "--split",
            "all",
            "--out",
            link,
          ],
        });
        assert.strictEqual(refused.exitCode, 1);
        assert.strictEqual(fs.readFileSync(exportedPath, "utf8"), exportedRaw);
        fs.unlinkSync(link);
        const first = sample.mutations[0];
        const firstPath = path.join(dir, first.file);
        const bytes = fs.readFileSync(firstPath);
        fs.writeFileSync(firstPath, Buffer.concat([bytes, Buffer.from([255])]));
        const invalid = yield* runBugReplayCli({
          argv: ["verify", "--manifest", manifestPath, "--source-root", dir],
        });
        assert.strictEqual(invalid.exitCode, 1);
        fs.writeFileSync(firstPath, bytes);
        const badCli = yield* runBugReplayCli({ argv: ["unknown"] });
        assert.strictEqual(badCli.exitCode, 2);

        const killed = yield* Effect.result(
          runBugReplay({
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
              runCheck: ({ mutationId }) =>
                observedCheck(
                  Arr.findFirst(
                    sample.mutations,
                    (e) => e.id === mutationId
                  ).pipe(Option.getOrUndefined)
                ),
            },
          })
        );
        assert.isTrue(Result.isSuccess(killed));
        if (Result.isFailure(killed)) return;
        const killedReport: BugReplayExecutionReport = killed.success;
        assert.strictEqual(killedReport.ok, true);
        assert.strictEqual(killedReport.replay.killed, 5);
        assert.isTrue(killedReport.replay.sourceUnchanged);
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
            "eval",
            "--check-cmd",
            "check",
          ],
          deps: {
            runCheck: () =>
              Result.succeed({ exitCode: 0, signal: null, timedOut: false }),
          },
        });
        assert.strictEqual(survivorCli.exitCode, 1);
        const argv = [
          "replay",
          "--manifest",
          manifestPath,
          "--source-root",
          dir,
          "--split",
          "all",
          "--check-cmd",
          "check",
          "--compare-recorded",
          "--json",
        ];
        const incomplete = yield* runBugReplayCli({ argv });
        assert.strictEqual(incomplete.exitCode, 1);
        assert.include(incomplete.stderr, "missing recorded outcome");
        const parsed = parseBugReplayManifest(
          fs.readFileSync(
            path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH),
            "utf8"
          )
        );
        if (Result.isFailure(parsed)) return assert.fail(parsed.failure);
        const corpus = parsed.success;
        const rows = corpus.mutations;
        const unchanged = equivalentIds;
        const original = new Map(Arr.map(rows, (e) => [e.id, e] as const));
        const reduced = path.join(dir, "reduced");
        for (const e of rows) {
          const file = path.join(reduced, e.file);
          fs.mkdirSync(path.dirname(file), { recursive: true });
          fs.copyFileSync(path.join(REPO_ROOT, e.file), file);
        }
        const replayArgs = [
          "replay",
          "--manifest",
          manifestPath,
          "--source-root",
          reduced,
          "--check-cmd",
          "check",
          "--json",
          "--split",
        ];
        for (const entries of [
          Arr.map(rows, (e, i) => (i === 0 ? { ...e, id: "renamed626" } : e)),
          Arr.take(rows, 20),
          [
            ...rows,
            ...Arr.map(Arr.take(rows, 5), (e) => ({
              ...e,
              id: e.id + "-extra",
            })),
          ],
          [...rows, rows[0]],
          [...Arr.drop(rows, 1), rows[1] ?? rows[0]],
        ]) {
          assert.isFalse(
            matchesReplayIds({ rows: entries, expected: original })
          );
          const labels = assignEvalSplits({
            ids: Arr.map(entries, (e) => e.id),
            seed: corpus.evalSeed,
          });
          const mutations = Result.isSuccess(labels)
            ? Arr.map(entries, (e) => ({
                ...e,
                split: labels.success.get(e.id),
              }))
            : entries;
          const raw = JSON.stringify({ ...corpus, mutations });
          fs.writeFileSync(manifestPath, raw);
          assert.strictEqual(
            Result.isSuccess(parseBugReplayManifest(raw)),
            Result.isSuccess(labels)
          );
          let invoked = false;
          const invalidIds = yield* runBugReplayCli({
            argv: [...replayArgs, "all", "--compare-recorded"],
            deps: {
              runCheck: () => {
                invoked = true;
                return observedCheck();
              },
            },
          });
          assert.strictEqual(invalidIds.exitCode, 1);
          assert.isFalse(invoked);
        }
        fs.writeFileSync(manifestPath, JSON.stringify(corpus));
        const extra = rows[0].id;
        for (const survivors of [
          unchanged,
          [],
          Arr.drop(unchanged, 1),
          [...unchanged, extra],
          [...Arr.drop(unchanged, 1), extra],
        ]) {
          for (const compare of [true, false]) {
            const res = yield* runBugReplayCli({
              argv: [
                ...replayArgs,
                "all",
                ...(compare ? ["--compare-recorded"] : []),
              ],
              deps: {
                runCheck: ({ mutationId }) =>
                  observedCheck(
                    survivors.includes(mutationId)
                      ? undefined
                      : original.get(mutationId)
                  ),
              },
            });
            const rejected = !survivors.includes("pr590-fit-bvar-ignore-none");
            const misses = Arr.filter(
              survivors,
              (id) => !unchanged.includes(id)
            ).length;
            const expected = !rejected && misses === 0;
            assert.include(res.stdout, '"equivalent": 1');
            assert.strictEqual(res.exitCode, expected ? 0 : 1, res.stderr);
            assert.include(res.stdout, '"survived": ' + String(misses));
            assert.include(res.stdout, '"killed": ' + String(24 - misses));
            assert.include(
              res.stdout,
              '"mismatchedExpected": ' + String(misses + Number(rejected))
            );
            const changed = Arr.filter(
              rows,
              (e) => unchanged.includes(e.id) !== survivors.includes(e.id)
            );
            assert.deepStrictEqual(
              (yield* S.decodeEffect(
                S.fromJsonString(
                  S.Struct({ changedOutcomes: S.Array(S.String) })
                )
              )(res.stdout)).changedOutcomes,
              Arr.map(changed, (e) => e.id)
            );
          }
        }
        for (const compare of [true, false]) {
          for (const caught of [23, 24]) {
            assert.strictEqual(
              matchesScoredOutcomes({
                replay: { killed: caught, total: 24 },
                changedOutcomes: [extra],
                compareRecorded: compare,
              }),
              !compare && caught === 24
            );
          }
        }
        const repaired = yield* runBugReplayCli({
          argv: [...replayArgs, "dev"],
          deps: {
            runCheck: ({ mutationId }) =>
              observedCheck(original.get(mutationId)),
          },
        });
        assert.strictEqual(repaired.exitCode, 0, repaired.stderr);
        assert.include(repaired.stdout, '"killed": 20');

        const exported = yield* runBugReplayCli({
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
        assert.strictEqual(exported.exitCode, 0);
        const decoded = parseMutationManifest(
          fs.readFileSync(exportedPath, "utf8")
        );
        if (Result.isFailure(decoded)) return assert.fail(decoded.failure);
        assert.strictEqual(decoded.success.version, 2);
        assert.strictEqual(decoded.success.mutations.length, 20);
        for (const e of decoded.success.mutations) {
          assert.strictEqual(e.ladder, original.get(e.id)?.ladder);
          assert.strictEqual(e.oracle, original.get(e.id)?.oracle);
        }
        const benchArgs = [
          "mutate",
          "--manifest",
          exportedPath,
          "--source-root",
          reduced,
          "--check-cmd",
          "false",
        ];
        const failed = yield* runBenchCli({ argv: benchArgs });
        assert.strictEqual(failed.exitCode, 1);
        assert.include(failed.stderr, "baseline failed");
        assert.strictEqual(failed.stdout, "");
        for (const kind of ["valid", "stage", "oracle", "absent"]) {
          const bench = yield* runBenchCli({
            argv: benchArgs,
            deps: {
              mutate: {
                runCheck: ({ mutationId }) => {
                  const e = original.get(mutationId);
                  if (e === undefined) return observedCheck();
                  if (kind === "absent")
                    return Result.succeed({
                      exitCode: 1,
                      signal: null,
                      timedOut: false,
                    });
                  if (kind === "stage")
                    return observedCheck({
                      ...e,
                      ladder:
                        e.ladder === "WontHold" ? "WontCompile" : "WontHold",
                    });
                  if (kind === "oracle")
                    return observedCheck({ ...e, oracle: "wrong" });
                  return observedCheck(e);
                },
              },
            },
          });
          assert.strictEqual(
            bench.exitCode,
            kind === "valid" ? 0 : 1,
            bench.stderr
          );
          if (kind !== "valid") assert.strictEqual(bench.stdout, "");
        }
        for (const version of [1, 2]) {
          const stripped = Arr.map(
            decoded.success.mutations,
            ({ id, file, find, replace, expectedOutcome }) => ({
              id,
              file,
              find,
              replace,
              expectedOutcome,
            })
          );
          fs.writeFileSync(
            exportedPath,
            JSON.stringify({ version, mutations: stripped })
          );
          const refusedExport = yield* runBenchCli({ argv: benchArgs });
          assert.strictEqual(refusedExport.exitCode, 1);
          assert.include(refusedExport.stderr, "schema");
          assert.strictEqual(refusedExport.stdout, "");
        }
        const fifo = path.join(dir, "out.fifo");
        assert.strictEqual(spawnSync("mkfifo", [fifo]).status, 0);
        const reader = fs.openSync(
          fifo,
          fs.constants.O_RDONLY | fs.constants.O_NONBLOCK
        );
        try {
          const refusedPipe = yield* runBugReplayCli({
            argv: [
              "export-manifest",
              "--manifest",
              manifestPath,
              "--out",
              fifo,
            ],
          });
          assert.strictEqual(refusedPipe.exitCode, 1);
        } finally {
          fs.closeSync(reader);
        }
        const target = path.join(reduced, rows[0].file);
        fs.chmodSync(target, 0o644);
        const chmod = yield* runBugReplayCli({
          argv: [...replayArgs, "all"],
          deps: {
            runCheck: ({ mutationId }) => {
              if (mutationId !== "") fs.chmodSync(target, 0o600);
              return observedCheck(original.get(mutationId));
            },
          },
        });
        assert.strictEqual(chmod.exitCode, 1);
        assert.include(chmod.stderr, "source bytes changed");

        for (const entry of sample.mutations) {
          const live = fs.readFileSync(path.join(dir, entry.file), "utf8");
          assert.strictEqual(live, `HEADER\n${entry.find}\nFOOTER\n`);
        }
      })
    ),
  TIMEOUT
);

it.effect(
  "private holdout hook verifies and replays temp manifests with and without SHA-256 pin and refuses bad digests",
  () =>
    withTempDir("proofseam-holdout-pin-", (root) =>
      Effect.gen(function* () {
        const repoDir = path.join(root, "repo");
        const srcDir = path.join(root, "source");
        const privDir = path.join(root, "private");
        fs.mkdirSync(repoDir, { recursive: true });
        fs.mkdirSync(path.join(srcDir, "secret_dir"), { recursive: true });
        fs.mkdirSync(privDir, { recursive: true });

        const pubManifestPath = path.join(repoDir, "public.json");
        fs.writeFileSync(
          pubManifestPath,
          JSON.stringify(makeSampleManifest(), null, 2),
          "utf8"
        );

        const entry = makeHoldoutEntry();
        const targetPath = path.join(srcDir, entry.file);
        const originalContent = `HEADER\n${entry.find}\nFOOTER\n`;
        fs.writeFileSync(targetPath, originalContent, "utf8");

        const holdoutBytes = Buffer.from(
          JSON.stringify(makeHoldoutManifest(entry), null, 2),
          "utf8"
        );
        const holdoutPath = path.join(privDir, "holdout.json");
        fs.writeFileSync(holdoutPath, holdoutBytes);
        const validDigest = sha256Hex(holdoutBytes);

        const holdoutWhitespacePath = path.join(privDir, "holdout-ws.json");
        fs.writeFileSync(
          holdoutWhitespacePath,
          Buffer.concat([holdoutBytes, Buffer.from("\n", "utf8")])
        );

        const verdict = yield* exhaustive({
          axes: {
            mode: ["verify", "replay"] as const,
            pin: [
              "none",
              "valid",
              "wrong",
              "malformed",
              "upper",
              "prefixed",
            ] as const,
            json: [false, true] as const,
          },
          prop: (c) =>
            Effect.gen(function* () {
              const argv: Array<string> = [
                c.mode,
                "--manifest",
                pubManifestPath,
                "--source-root",
                srcDir,
                "--holdout-manifest",
                holdoutPath,
              ];
              if (c.pin === "valid") argv.push("--holdout-sha256", validDigest);
              if (c.pin === "wrong")
                argv.push("--holdout-sha256", Str.repeat(64)("0"));
              if (c.pin === "malformed")
                argv.push("--holdout-sha256", "not-a-digest");
              if (c.pin === "upper")
                argv.push("--holdout-sha256", Str.toUpperCase(validDigest));
              if (c.pin === "prefixed")
                argv.push("--holdout-sha256", `sha256:${validDigest}`);
              if (c.mode === "replay") argv.push("--check-cmd", "check");
              if (c.json) argv.push("--json");

              const res = yield* runBugReplayCli({
                argv,
                repoRoot: repoDir,
                deps: {
                  runCheck: ({ mutationId }) =>
                    observedCheck(mutationId === "" ? undefined : entry),
                },
              });
              const expectOk = c.pin === "none" || c.pin === "valid";
              let expectedExit = 2;
              if (expectOk) expectedExit = 0;
              else if (c.pin === "wrong") expectedExit = 1;
              assert.strictEqual(res.exitCode, expectedExit);
              if (expectOk) {
                assert.strictEqual(Str.includes(validDigest)(res.stdout), true);
              } else {
                assert.strictEqual(res.stdout, "");
                assert.strictEqual(Str.includes(entry.id)(res.stderr), false);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");

        const wsMismatch = yield* runBugReplayCli({
          argv: [
            "verify",
            "--manifest",
            pubManifestPath,
            "--source-root",
            srcDir,
            "--holdout-manifest",
            holdoutWhitespacePath,
            "--holdout-sha256",
            validDigest,
          ],
          repoRoot: repoDir,
        });
        assert.strictEqual(wsMismatch.exitCode, 1);

        assert.strictEqual(
          fs.readFileSync(targetPath, "utf8"),
          originalContent
        );
      })
    ),
  TIMEOUT
);

it.effect(
  "private holdout hook fails closed when an entry ID or mutation overlaps the public corpus",
  () =>
    withTempDir("proofseam-holdout-overlap-", (root) =>
      Effect.gen(function* () {
        const repoDir = path.join(root, "repo");
        const srcDir = path.join(root, "source");
        const privDir = path.join(root, "private");
        fs.mkdirSync(repoDir, { recursive: true });
        fs.mkdirSync(path.join(srcDir, "src"), { recursive: true });
        fs.mkdirSync(path.join(srcDir, "secret_dir"), { recursive: true });
        fs.mkdirSync(privDir, { recursive: true });

        const pubManifest = makeSampleManifest();
        const pubManifestPath = path.join(repoDir, "public.json");
        fs.writeFileSync(
          pubManifestPath,
          JSON.stringify(pubManifest, null, 2),
          "utf8"
        );
        const pubFirst = pubManifest.mutations[0];
        const baseHoldout = makeHoldoutEntry();
        fs.writeFileSync(
          path.join(srcDir, pubFirst.file),
          `HEADER\n${pubFirst.find}\nFOOTER\n`,
          "utf8"
        );
        fs.writeFileSync(
          path.join(srcDir, baseHoldout.file),
          `HEADER\n${baseHoldout.find}\nFOOTER\n`,
          "utf8"
        );

        const verdict = yield* exhaustive({
          axes: {
            mode: ["verify", "replay"] as const,
            overlap: [
              "none",
              "same_id",
              "same_mutation",
              "different_replace",
            ] as const,
          },
          prop: (c) =>
            Effect.gen(function* () {
              let entry = baseHoldout;
              if (c.overlap === "same_id") {
                entry = makeHoldoutEntry({ id: pubFirst.id });
              } else if (c.overlap === "same_mutation") {
                entry = makeHoldoutEntry({
                  id: "priv-dup-mut-9a1b",
                  file: pubFirst.file,
                  find: pubFirst.find,
                  replace: pubFirst.replace,
                });
              } else if (c.overlap === "different_replace") {
                entry = makeHoldoutEntry({
                  id: "priv-diff-rep-2c3d",
                  file: pubFirst.file,
                  find: pubFirst.find,
                  replace: "OTHER_VAL=9",
                });
              }
              const hPath = path.join(privDir, `${c.mode}-${c.overlap}.json`);
              fs.writeFileSync(
                hPath,
                JSON.stringify(makeHoldoutManifest(entry), null, 2),
                "utf8"
              );
              const argv: Array<string> = [
                c.mode,
                "--manifest",
                pubManifestPath,
                "--source-root",
                srcDir,
                "--holdout-manifest",
                hPath,
              ];
              if (c.mode === "replay") argv.push("--check-cmd", "check");
              const res = yield* runBugReplayCli({
                argv,
                repoRoot: repoDir,
                deps: {
                  runCheck: ({ mutationId }) =>
                    observedCheck(mutationId === "" ? undefined : entry),
                },
              });
              const expectOk =
                c.overlap === "none" || c.overlap === "different_replace";
              assert.strictEqual(res.exitCode, expectOk ? 0 : 1);
              if (!expectOk) {
                assert.strictEqual(Str.includes(entry.id)(res.stderr), false);
                assert.strictEqual(Str.includes(entry.file)(res.stderr), false);
                assert.strictEqual(Str.includes(entry.find)(res.stderr), false);
                assert.strictEqual(
                  Str.includes(entry.replace)(res.stderr),
                  false
                );
                assert.strictEqual(
                  Str.includes(entry.oracle)(res.stderr),
                  false
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
    ),
  TIMEOUT
);

it.effect(
  "private holdout hook fails closed on inside-repo paths, symlinks, bad files, duplicate or unknown keys, and empty manifests",
  () =>
    withTempDir("proofseam-holdout-refusals-", (root) =>
      Effect.acquireUseRelease(
        Effect.sync(() => {
          const repoDir = path.join(root, "repo");
          const srcDir = path.join(root, "source");
          const privDir = path.join(root, "private");
          fs.mkdirSync(repoDir, { recursive: true });
          fs.mkdirSync(path.join(srcDir, "secret_dir"), { recursive: true });
          fs.mkdirSync(privDir, { recursive: true });

          const pubManifestPath = path.join(repoDir, "public.json");
          fs.writeFileSync(
            pubManifestPath,
            JSON.stringify(makeSampleManifest(), null, 2),
            "utf8"
          );
          const entry = makeHoldoutEntry();
          fs.writeFileSync(
            path.join(srcDir, entry.file),
            `HEADER\n${entry.find}\nFOOTER\n`,
            "utf8"
          );
          const validJson = JSON.stringify(makeHoldoutManifest(entry), null, 2);
          const validFile = path.join(privDir, "valid.json");
          fs.writeFileSync(validFile, validJson, "utf8");

          const unreadableFile = path.join(privDir, "unreadable.json");
          fs.writeFileSync(unreadableFile, validJson, "utf8");
          fs.chmodSync(unreadableFile, 0o000);

          const hardlinkFile = path.join(privDir, "hardlink.json");
          fs.linkSync(validFile, hardlinkFile);
          const symlinkFile = path.join(privDir, "link.json");
          fs.symlinkSync(validFile, symlinkFile);

          const dirLinkToRepo = path.join(privDir, "repo-link");
          fs.symlinkSync(repoDir, dirLinkToRepo);
          const insideRepoFile = path.join(repoDir, "inside.json");
          fs.writeFileSync(insideRepoFile, validJson, "utf8");

          const insideSourceFile = path.join(srcDir, "inside-source.json");
          fs.writeFileSync(insideSourceFile, validJson, "utf8");

          const subDir = path.join(privDir, "subdir");
          fs.mkdirSync(subDir, { recursive: true });

          const oversizedFile = path.join(privDir, "oversized.json");
          fs.writeFileSync(
            oversizedFile,
            Buffer.alloc(MAX_HOLDOUT_MANIFEST_BYTES + 1, 0x20)
          );

          const emptyFile = path.join(privDir, "empty.json");
          fs.writeFileSync(emptyFile, "", "utf8");

          const emptyMutationsFile = path.join(privDir, "empty-muts.json");
          fs.writeFileSync(
            emptyMutationsFile,
            JSON.stringify({ version: 1, mutations: [] }),
            "utf8"
          );

          const badUtf8File = path.join(privDir, "bad-utf8.json");
          fs.writeFileSync(badUtf8File, Buffer.from([0xff, 0xfe, 0xfd]));

          const malformedJsonFile = path.join(privDir, "malformed.json");
          fs.writeFileSync(malformedJsonFile, "{bad json", "utf8");

          const dupKeyFile = path.join(privDir, "dup-key.json");
          fs.writeFileSync(
            dupKeyFile,
            `{"version":1,"version":1,"mutations":[${JSON.stringify(entry)}]}`,
            "utf8"
          );

          const unknownTopKeyFile = path.join(privDir, "unknown-top.json");
          fs.writeFileSync(
            unknownTopKeyFile,
            JSON.stringify({
              version: 1,
              extra: true,
              mutations: [entry],
            }),
            "utf8"
          );

          const unknownEntryKeyFile = path.join(privDir, "unknown-entry.json");
          fs.writeFileSync(
            unknownEntryKeyFile,
            JSON.stringify({
              version: 1,
              mutations: [{ ...entry, extra: true }],
            }),
            "utf8"
          );

          const dupIdFile = path.join(privDir, "dup-id.json");
          fs.writeFileSync(
            dupIdFile,
            JSON.stringify(makeHoldoutManifest(entry, entry)),
            "utf8"
          );

          const noopFile = path.join(privDir, "noop.json");
          fs.writeFileSync(
            noopFile,
            JSON.stringify(
              makeHoldoutManifest(makeHoldoutEntry({ replace: entry.find }))
            ),
            "utf8"
          );

          const traversalTargetFile = path.join(privDir, "traversal.json");
          fs.writeFileSync(
            traversalTargetFile,
            JSON.stringify(
              makeHoldoutManifest(makeHoldoutEntry({ file: "../escape.txt" }))
            ),
            "utf8"
          );

          const blankOracleFile = path.join(privDir, "blank-oracle.json");
          fs.writeFileSync(
            blankOracleFile,
            JSON.stringify(
              makeHoldoutManifest(makeHoldoutEntry({ oracle: "   " }))
            ),
            "utf8"
          );

          const labelled = path.join(privDir, "labelled.json");
          const labelledEntry = {
            ...entry,
            label: "equivalent-mutant",
            reason: "private-reason",
            review: "private-review",
          };
          fs.writeFileSync(
            labelled,
            JSON.stringify(makeHoldoutManifest(labelledEntry))
          );
          const survivedSoundnessFile = path.join(privDir, "survived.json");
          fs.writeFileSync(
            survivedSoundnessFile,
            JSON.stringify(
              makeHoldoutManifest(
                makeHoldoutEntry({ expectedOutcome: "survived" })
              )
            ),
            "utf8"
          );

          const paths = {
            missing: path.join(privDir, "does-not-exist.json"),
            unreadable: unreadableFile,
            hardlink: hardlinkFile,
            symlink: symlinkFile,
            symlink_dir_to_repo: path.join(dirLinkToRepo, "inside.json"),
            directory: subDir,
            oversized: oversizedFile,
            empty_file: emptyFile,
            empty_mutations: emptyMutationsFile,
            bad_utf8: badUtf8File,
            malformed_json: malformedJsonFile,
            duplicate_key: dupKeyFile,
            unknown_key: unknownTopKeyFile,
            unknown_entry_key: unknownEntryKeyFile,
            inside_repo: insideRepoFile,
            inside_source_root: insideSourceFile,
            duplicate_id: dupIdFile,
            noop_mutation: noopFile,
            traversal_target: traversalTargetFile,
            blank_oracle: blankOracleFile,
            labelled,
            survived_soundness: survivedSoundnessFile,
          };

          return {
            repoDir,
            srcDir,
            pubManifestPath,
            unreadableFile,
            entry,
            paths,
          };
        }),
        ({ repoDir, srcDir, pubManifestPath, entry, paths }) =>
          Effect.gen(function* () {
            const verdict = yield* exhaustive({
              axes: {
                caseKind: [
                  "missing",
                  "unreadable",
                  "hardlink",
                  "symlink",
                  "symlink_dir_to_repo",
                  "directory",
                  "oversized",
                  "empty_file",
                  "empty_mutations",
                  "bad_utf8",
                  "malformed_json",
                  "duplicate_key",
                  "unknown_key",
                  "unknown_entry_key",
                  "inside_repo",
                  "inside_source_root",
                  "duplicate_id",
                  "noop_mutation",
                  "traversal_target",
                  "blank_oracle",
                  "labelled",
                  "survived_soundness",
                ] as const,
              },
              prop: (c) =>
                Effect.gen(function* () {
                  const target = paths[c.caseKind];
                  const res = yield* runBugReplayCli({
                    argv: [
                      "verify",
                      "--manifest",
                      pubManifestPath,
                      "--source-root",
                      srcDir,
                      "--holdout-manifest",
                      target,
                    ],
                    repoRoot: repoDir,
                  });
                  assert.strictEqual(res.exitCode, 1, c.caseKind);
                  assert.notInclude(res.stderr, "private-reason");
                  assert.strictEqual(res.stdout, "", c.caseKind);
                  assert.strictEqual(
                    Str.includes(entry.id)(res.stderr),
                    false,
                    c.caseKind
                  );
                  assert.strictEqual(
                    Str.includes(entry.file)(res.stderr),
                    false,
                    c.caseKind
                  );
                  assert.strictEqual(
                    Str.includes(entry.find)(res.stderr),
                    false,
                    c.caseKind
                  );
                  assert.strictEqual(
                    Str.includes(entry.replace)(res.stderr),
                    false,
                    c.caseKind
                  );
                  assert.strictEqual(
                    Str.includes(entry.oracle)(res.stderr),
                    false,
                    c.caseKind
                  );
                }),
            });
            assert.strictEqual(verdict._tag, "Passed");

            const pinOnly = yield* runBugReplayCli({
              argv: [
                "verify",
                "--manifest",
                pubManifestPath,
                "--source-root",
                srcDir,
                "--holdout-sha256",
                Str.repeat(64)("a"),
              ],
              repoRoot: repoDir,
            });
            assert.strictEqual(pinOnly.exitCode, 2);
          }),
        ({ unreadableFile }) =>
          Effect.sync(() => {
            fs.chmodSync(unreadableFile, 0o644);
          })
      )
    ),
  TIMEOUT
);

it.effect(
  "private holdout hook redacts all entry details from output, errors, and receipts unless --holdout-details is set and restores files byte for byte",
  () =>
    withTempDir("proofseam-holdout-redact-", (root) =>
      Effect.gen(function* () {
        const repoDir = path.join(root, "repo");
        const srcFull = path.join(root, "src-full");
        const srcEmpty = path.join(root, "src-empty");
        const privDir = path.join(root, "private");
        fs.mkdirSync(repoDir, { recursive: true });
        fs.mkdirSync(path.join(srcFull, "secret_dir"), { recursive: true });
        fs.mkdirSync(srcEmpty, { recursive: true });
        fs.mkdirSync(privDir, { recursive: true });

        const pubManifestPath = path.join(repoDir, "public.json");
        fs.writeFileSync(
          pubManifestPath,
          JSON.stringify(makeSampleManifest(), null, 2),
          "utf8"
        );

        const entry = makeHoldoutEntry();
        const targetPath = path.join(srcFull, entry.file);
        const originalBytes = Buffer.from(
          `HEADER\n${entry.find}\nFOOTER\n`,
          "utf8"
        );
        fs.writeFileSync(targetPath, originalBytes);

        const holdoutBytes = Buffer.from(
          JSON.stringify(makeHoldoutManifest(entry), null, 2),
          "utf8"
        );
        const holdoutPath = path.join(privDir, "holdout.json");
        fs.writeFileSync(holdoutPath, holdoutBytes);
        const digest = sha256Hex(holdoutBytes);

        const sentinels: ReadonlyArray<string> = [
          entry.id,
          entry.sourceRef,
          entry.file,
          entry.find,
          entry.replace,
          entry.oracle,
        ];

        const verdict = yield* exhaustive({
          axes: {
            mode: ["verify", "replay"] as const,
            outcome: [
              "pass",
              "missing_target",
              "check_crash",
              "survived",
            ] as const,
            json: [false, true] as const,
            details: [false, true] as const,
          },
          prop: (c) =>
            Effect.gen(function* () {
              if (
                c.mode === "verify" &&
                (c.outcome === "check_crash" || c.outcome === "survived")
              ) {
                return;
              }
              const srcDir =
                c.outcome === "missing_target" ? srcEmpty : srcFull;
              const argv: Array<string> = [
                c.mode,
                "--manifest",
                pubManifestPath,
                "--source-root",
                srcDir,
                "--holdout-manifest",
                holdoutPath,
                "--holdout-sha256",
                digest,
              ];
              if (c.mode === "replay") argv.push("--check-cmd", "check");
              if (c.json) argv.push("--json");
              if (c.details) argv.push("--holdout-details");

              const res = yield* runBugReplayCli({
                argv,
                repoRoot: repoDir,
                deps: {
                  runCheck: ({ mutationId }) => {
                    if (mutationId === "") return observedCheck();
                    if (c.outcome === "check_crash") {
                      return Result.fail(
                        `boom ${entry.id} ${entry.file} ${entry.find}`
                      );
                    }
                    return observedCheck(
                      c.outcome === "survived" ? undefined : entry
                    );
                  },
                },
              });

              const expectExit = c.outcome === "pass" ? 0 : 1;
              assert.strictEqual(res.exitCode, expectExit);

              const combined = `${res.stdout}${res.stderr}`;
              if (!c.details) {
                for (const sentinel of sentinels) {
                  assert.strictEqual(
                    Str.includes(sentinel)(combined),
                    false,
                    `leaked ${sentinel} in ${c.mode}/${c.outcome}/json=${String(c.json)}`
                  );
                }
                if (
                  c.outcome === "pass" ||
                  c.outcome === "survived" ||
                  (c.mode === "verify" && c.outcome === "missing_target")
                ) {
                  assert.strictEqual(Str.includes(digest)(res.stdout), true);
                }
              } else {
                assert.strictEqual(
                  Str.includes(entry.id)(combined) ||
                    Str.includes(entry.file)(combined),
                  true
                );
              }

              const liveBytes = fs.readFileSync(targetPath);
              assert.strictEqual(Buffer.compare(liveBytes, originalBytes), 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
    ),
  TIMEOUT
);

it.live(
  "requires baseline success and matching stage and oracle across process lifecycles",
  () =>
    withTempDir("proofseam-lifecycle-", (root) =>
      Effect.gen(function* () {
        const src = path.join(root, "source");
        const tmp = path.join(root, "tmp");
        fs.mkdirSync(tmp);
        const entry = makeHoldoutEntry();
        const target = path.join(src, entry.file);
        fs.mkdirSync(path.dirname(target), { recursive: true });
        fs.writeFileSync(target, entry.find);
        const manifest = path.join(root, "private.json");
        fs.writeFileSync(manifest, JSON.stringify(makeHoldoutManifest(entry)));
        const victim = path.join(root, "victim");
        fs.writeFileSync(victim, "safe");
        const marker = path.join(root, "survived");
        const observed = JSON.stringify([entry.ladder, entry.oracle]);
        const mutateOnly = `grep -q '${entry.find}' '${entry.file}' && exit 0; `;
        const background = `(sleep 0.5; touch "$1") & `;
        const report = `printf '%s\\n' '${observed}' >&3; exit 1`;
        const cases = [
          ["false", 1],
          ["kill -TERM $$", 1],
          [mutateOnly + "exit 1", 1],
          [mutateOnly + "exit 127", 1],
          [mutateOnly + "kill -TERM $$", 1],
          [mutateOnly + Str.replace("WontHold", "WontCompile")(report), 1],
          [mutateOnly + Str.replace(entry.oracle, "other")(report), 1],
          [mutateOnly + background + "kill -INT $PPID; wait", 1],
          [mutateOnly + background + "kill -TERM $PPID; wait", 1],
          [mutateOnly + background + "wait", 1],
          [
            mutateOnly +
              `rm '${entry.file}'; ln -s "$2" '${entry.file}'; exit 1`,
            1,
          ],
          [mutateOnly + 'rm -rf secret_dir; ln -s "$3" secret_dir; exit 1', 1],
          [mutateOnly + "head -c 2097152 /dev/zero; " + report, 0],
        ] as const;
        for (const [script, expected] of cases) {
          const child = spawnSync(
            "bun",
            [
              "run",
              path.join(REPO_ROOT, "packages/ops/src/bug-replay.ts"),
              "replay",
              "--source-root",
              src,
              "--holdout-manifest",
              manifest,
              "--timeout-ms",
              "250",
              "--check-cmd",
              "/bin/sh",
              "--check-arg",
              "-c",
              "--check-arg",
              script,
              "--check-arg",
              "sh",
              "--check-arg",
              marker,
              "--check-arg",
              victim,
              "--check-arg",
              path.dirname(target),
            ],
            {
              cwd: REPO_ROOT,
              env: { ...process.env, TMPDIR: tmp },
              encoding: "utf8",
              timeout: 6000,
            }
          );
          assert.strictEqual(child.status, expected, script + child.stderr);
          assert.deepStrictEqual(fs.readdirSync(tmp), []);
          assert.strictEqual(fs.readFileSync(target, "utf8"), entry.find);
          assert.strictEqual(fs.readFileSync(victim, "utf8"), "safe");
          assert.isFalse(
            Str.includes(entry.oracle)(child.stderr + child.stdout)
          );
        }
        const changed = yield* runBugReplayCli({
          argv: [
            "replay",
            "--manifest",
            path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH),
            "--source-root",
            src,
            "--holdout-manifest",
            manifest,
            "--check-cmd",
            "check",
            "--holdout-details",
          ],
          deps: {
            runCheck: ({ mutationId }) => {
              if (mutationId === "") return observedCheck();
              fs.writeFileSync(target, "concurrent edit");
              return observedCheck(entry);
            },
          },
        });
        assert.strictEqual(changed.exitCode, 1);
        assert.include(changed.stderr, "source bytes changed");
        assert.strictEqual(fs.readFileSync(target, "utf8"), "concurrent edit");
        yield* Effect.sleep(600);
        assert.isFalse(fs.existsSync(marker));
      })
    ),
  TIMEOUT
);

it.effect(
  "check cancellation stops the process group across every registration order",
  () =>
    Effect.sync(() => {
      for (const reason of ["timeout", "SIGINT", "SIGTERM", "none"]) {
        for (const early of [false, true]) {
          let stops = 0;
          let timedOut = false;
          const cancellation = { aborted: false, stop: (): void => undefined };
          const cancel = () => {
            if (reason === "none") return;
            if (reason === "timeout") timedOut = true;
            else cancellation.aborted = true;
            cancellation.stop();
          };
          if (early) cancel();
          installCheckStop({
            cancellation,
            stop: () => {
              stops += 1;
            },
            timedOut,
          });
          if (!early) cancel();
          assert.strictEqual(stops, reason === "none" ? 0 : 1);
        }
      }
    })
);

it.effect(
  "comparison checks projected and completed membership independently of totals",
  () =>
    Effect.sync(() => {
      const parsed = parseBugReplayManifest(
        fs.readFileSync(
          path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH),
          "utf8"
        )
      );
      if (Result.isFailure(parsed)) return assert.fail(parsed.failure);
      const projection = toKcheckBenchManifest({
        manifest: parsed.success,
        split: "all",
      });
      if (Result.isFailure(projection)) return assert.fail(projection.failure);
      const projected = projection.success;
      const [first, ...rest] = projected.mutations;
      const outcome = ({ id, file, expectedOutcome }: typeof first) => {
        const caught = !equivalentIds.includes(id) && id !== "new626";
        return {
          id,
          file,
          expectedOutcome,
          actualOutcome: caught ? ("killed" as const) : ("survived" as const),
          matchesExpected: caught || equivalentIds.includes(id),
          exitCode: caught ? 1 : 0,
          signal: null,
          timedOut: false,
          restoredExact: true,
        };
      };
      const results = Arr.map(projected.mutations, outcome);
      const replay: MutationReplayReport = {
        ...equivalenceSummary(projected.mutations),
        total: 25,
        killed: 24,
        survived: 0,
        mismatchedExpected: 0,
        timedOut: 0,
        sourceUnchanged: true,
        ok: true,
        results,
      };
      const options = { compareRecorded: true };
      assert.isTrue(matchesRecordedProjection(projected));
      assert.isTrue(
        publicReplayVerdict({ prepared: { projected }, options, replay }).ok
      );
      const head = results[0];
      for (const corrupt of [
        Arr.drop(results, 1),
        [...results, head],
        [...results, { ...head, id: "new626" }],
        Arr.map(results, (row, i) => (i === 1 ? head : row)),
        Arr.map(results, (row, i) =>
          i === 0 ? { ...row, id: "renamed626" } : row
        ),
      ]) {
        const verdict = publicReplayVerdict({
          prepared: { projected },
          options,
          replay: { ...replay, results: corrupt },
        });
        assert.isFalse(verdict.ok);
      }
      for (const tail of [
        Arr.drop(rest, 1),
        Arr.filter(rest, (e) => e.id !== "pr590-fit-bvar-ignore-none"),
        [...rest, { ...first, id: "new626" }],
      ]) {
        const faulty = { ...projected, mutations: [first, ...tail] as const };
        assert.isFalse(matchesRecordedProjection(faulty));
        const altered = Arr.map(faulty.mutations, outcome);
        const killed = Arr.filter(
          altered,
          (e) => e.actualOutcome === "killed"
        ).length;
        const labels = equivalenceSummary(faulty.mutations);
        const survived = altered.length - killed - labels.equivalent;
        assert.isFalse(
          publicReplayVerdict({
            prepared: { projected: faulty },
            options,
            replay: {
              ...replay,
              ...labels,
              total: altered.length,
              killed,
              survived,
              mismatchedExpected: survived,
              results: altered,
            },
          }).ok
        );
      }
    })
);

it.effect(
  "direct and exported checks require named stages and exit one with exact evidence",
  () =>
    withTempDir("proofseam-verdict-", (dir) =>
      Effect.gen(function* () {
        const sample = makeSampleManifest();
        const [first, ...rest] = sample.mutations;
        const root = path.join(dir, "source");
        fs.mkdirSync(path.join(root, "src"), { recursive: true });
        for (const e of sample.mutations)
          fs.writeFileSync(path.join(root, e.file), e.find);
        const file = path.join(dir, "manifest.json");
        const projection = toKcheckBenchManifest({
          manifest: sample,
          split: "all",
        });
        if (Result.isFailure(projection))
          return assert.fail(projection.failure);
        const row = projection.success.mutations[0];
        for (const change of [
          { oracle: "   " },
          { oracle: "\t\n" },
          { ladder: "   " },
          { ladder: "WontRun" },
          { ladder: " WontHold " },
        ]) {
          for (const bench of [true, false]) {
            const candidate = bench
              ? { version: 2, mutations: [{ ...row, ...change }] }
              : { ...sample, mutations: [{ ...first, ...change }, ...rest] };
            fs.writeFileSync(file, JSON.stringify(candidate));
            const args = [
              "--manifest",
              file,
              "--source-root",
              root,
              "--check-cmd",
              "check",
            ];
            let invocations = 0;
            const runCheck = ({
              mutationId,
            }: {
              readonly mutationId: string;
            }) => {
              invocations += 1;
              return mutationId === ""
                ? observedCheck()
                : Result.succeed({
                    exitCode: 1,
                    signal: null,
                    timedOut: false,
                    evidence:
                      JSON.stringify([
                        change.ladder ?? first.ladder,
                        change.oracle ?? first.oracle,
                      ]) + "\n",
                  });
            };
            const result = bench
              ? yield* runBenchCli({
                  argv: ["mutate", ...args],
                  deps: { mutate: { runCheck } },
                })
              : yield* runBugReplayCli({
                  argv: ["replay", "--split", "all", ...args],
                  deps: { runCheck },
                });
            assert.strictEqual(result.exitCode, 1);
            assert.strictEqual(result.stdout, "");
            assert.strictEqual(invocations, 0);
          }
        }
        fs.writeFileSync(
          file,
          JSON.stringify({ version: 2, mutations: [row] })
        );
        for (const code of [1, 2, 127]) {
          const script = `grep -q 'ALPHA=1' src/a.txt && exit 0; printf '%s\\n' '${JSON.stringify([row.ladder, row.oracle])}' >&3; exit ${String(code)}`;
          const res = yield* runBenchCli({
            argv: [
              "mutate",
              "--manifest",
              file,
              "--source-root",
              root,
              "--check-cmd",
              "/bin/sh",
              "--check-arg",
              "-c",
              "--check-arg",
              script,
            ],
          });
          assert.strictEqual(res.exitCode, code === 1 ? 0 : 1, res.stderr);
          if (code !== 1) {
            assert.include(res.stderr, "unrecognized check failure");
            assert.strictEqual(res.stdout, "");
          }
        }
      })
    )
);

it.effect(
  "runner stops a child when interruption precedes stop registration",
  () =>
    withTempDir("proofseam-registration-", (dir) =>
      Effect.gen(function* () {
        const projection = toKcheckBenchManifest({
          manifest: makeSampleManifest(),
          split: "all",
        });
        if (Result.isFailure(projection))
          return assert.fail(projection.failure);
        const row = projection.success.mutations[0];
        const file = path.join(dir, "manifest.json");
        fs.writeFileSync(
          file,
          JSON.stringify({ version: 2, mutations: [row] })
        );
        fs.mkdirSync(path.join(dir, "src"));
        fs.writeFileSync(path.join(dir, row.file), row.find);
        const children = channel("child_process");
        for (const signal of ["SIGINT", "SIGTERM"] as const) {
          const existing = new Set(process.listeners(signal));
          const spawned: Array<ChildProcess> = [];
          const interrupt = (message: unknown) => {
            if (
              typeof message !== "object" ||
              message === null ||
              !("process" in message) ||
              !(message.process instanceof ChildProcess)
            )
              return;
            spawned.push(message.process);
            for (const listener of process.listeners(signal))
              if (!existing.has(listener)) listener(signal);
          };
          children.subscribe(interrupt);
          try {
            const res = yield* runBenchCli({
              argv: [
                "mutate",
                "--manifest",
                file,
                "--source-root",
                dir,
                "--check-cmd",
                "/bin/sleep",
                "--check-arg",
                "1",
                "--timeout-ms",
                "10000",
              ],
            });
            assert.strictEqual(res.exitCode, 1);
            assert.strictEqual(res.stdout, "");
            assert.strictEqual(spawned.length, 1);
            assert.strictEqual(spawned[0]?.signalCode, "SIGKILL");
          } finally {
            children.unsubscribe(interrupt);
          }
        }
      })
    )
);

it.effect(
  "comparison rejects projection drift before invoking the baseline",
  () =>
    withTempDir("proofseam-projection-", (root) =>
      Effect.gen(function* () {
        const manifestPath = path.join(
          REPO_ROOT,
          DEFAULT_BUG_REPLAY_MANIFEST_PATH
        );
        const corpus = yield* Effect.fromResult(
          parseBugReplayManifest(fs.readFileSync(manifestPath, "utf8"))
        );
        for (const e of corpus.mutations) {
          const target = path.join(root, e.file);
          fs.mkdirSync(path.dirname(target), { recursive: true });
          fs.copyFileSync(path.join(REPO_ROOT, e.file), target);
        }
        for (const fault of [
          "remove",
          "append",
          "duplicate",
          "rename",
          "identity",
        ]) {
          const calls: Array<string> = [];
          const result = yield* Effect.result(
            runBugReplay({
              options: {
                mode: "replay",
                manifestPath,
                sourceRoot: root,
                split: "all",
                compareRecorded: true,
                checkCmd: "check",
                checkArgs: [],
                timeoutMs: 5000,
                json: true,
              },
              deps: {
                project: (input) =>
                  Result.map(toKcheckBenchManifest(input), (manifest) => {
                    const [first, ...tail] = manifest.mutations;
                    if (fault === "remove") tail.pop();
                    if (fault === "append")
                      tail.push({ ...first, id: "new658" });
                    if (fault === "duplicate") tail.push(first);
                    const head =
                      fault === "rename"
                        ? { ...first, id: "renamed658" }
                        : first;
                    return { ...manifest, mutations: [head, ...tail] as const };
                  }),
                runCheck: ({ mutationId }) => {
                  calls.push(mutationId);
                  return Result.fail("baseline invoked");
                },
              },
            })
          );
          assert.deepStrictEqual(calls, fault === "identity" ? [""] : []);
          assert.isTrue(Result.isFailure(result));
          if (Result.isFailure(result))
            assert.strictEqual(
              result.failure,
              fault === "identity"
                ? "baseline invoked"
                : "projected mutation IDs differ from recorded IDs"
            );
        }
      })
    )
);

it.effect(
  "equivalent edits require reviewed evidence and exact membership before baseline",
  () =>
    withTempDir("proofseam-equivalence-", (root) =>
      Effect.gen(function* () {
        const source = path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH);
        const corpus = yield* Effect.fromResult(
          parseBugReplayManifest(fs.readFileSync(source, "utf8"))
        );
        const rows = corpus.mutations;
        const reviewed = Arr.findFirst(
          rows,
          (row) => row.id === "pr590-fit-bvar-ignore-none"
        );
        if (Option.isNone(reviewed))
          return assert.fail("missing reviewed edit");
        const entry = reviewed.value;
        assert.strictEqual(entry.label, "equivalent-mutant");
        const reason = entry.reason ?? "";
        const review = entry.review ?? "";
        assert.isAtLeast(reason.length, 120);
        assert.include(review, "#issuecomment-8229022559");
        const file = path.join(root, "manifest.json");
        const args = [
          "--manifest",
          file,
          "--source-root",
          root,
          "--split",
          "all",
        ];
        for (const row of rows) {
          const target = path.join(root, row.file);
          fs.mkdirSync(path.dirname(target), { recursive: true });
          fs.copyFileSync(path.join(REPO_ROOT, row.file), target);
        }
        const patch = (fields: Partial<BugReplayEntry>) =>
          Arr.map(rows, (e) => (e.id === entry.id ? { ...e, ...fields } : e));
        for (const entries of [
          patch({ reason: "" }),
          patch({ reason: "   " }),
          patch({
            reason:
              "Val::NONE value.rs can_push_slot fits_ready new_app1 new_app2 new_app_fixed new_app_n",
          }),
          patch({ reason: Str.repeat(150)("x") }),
          patch({ review: "" }),
          patch({ review: review + "0" }),
          patch({ find: "other edit" }),
          patch({ id: "renamed" }),
          Arr.take(
            Arr.filter(rows, (e) => e.id !== entry.id),
            20
          ),
          Arr.map(rows, (e, i) =>
            i === 0 ? { ...e, label: entry.label, reason, review } : e
          ),
          Arr.map(rows, (e) =>
            e.id === entry.id
              ? { ...e, label: undefined, reason: undefined, review: undefined }
              : e
          ),
        ]) {
          const assignment = yield* Effect.fromResult(
            assignEvalSplits({
              ids: Arr.map(entries, (e) => e.id),
              seed: corpus.evalSeed,
            })
          );
          const mutations = Arr.map(entries, (e) => ({
            ...e,
            split: assignment.get(e.id),
          }));
          fs.writeFileSync(file, JSON.stringify({ ...corpus, mutations }));
          for (const compare of [true, false]) {
            const calls: Array<string> = [];
            const out = yield* runBugReplayCli({
              argv: [
                "replay",
                ...args,
                "--check-cmd",
                "check",
                ...(compare ? ["--compare-recorded"] : []),
              ],
              deps: {
                runCheck: ({ mutationId }) => {
                  calls.push(mutationId);
                  return observedCheck();
                },
              },
            });
            assert.strictEqual(out.exitCode, 1);
            assert.deepStrictEqual(calls, []);
          }
        }
        fs.writeFileSync(file, JSON.stringify(corpus));
        const byId = new Map(Arr.map(rows, (e) => [e.id, e] as const));
        const exported = yield* runBugReplayCli({
          argv: ["export-manifest", "--manifest", file, "--split", "all"],
        });
        assert.strictEqual(exported.exitCode, 0);
        const projected = yield* Effect.fromResult(
          parseMutationManifest(exported.stdout)
        );
        const exportedPath = path.join(root, "export.json");
        fs.writeFileSync(exportedPath, exported.stdout);
        assert.strictEqual(
          equivalenceSummary(projected.mutations).equivalent,
          1
        );
        for (const json of [true, false]) {
          const flags = json ? ["--json"] : [];
          for (const caught of [true, false]) {
            for (const mode of ["ordinary", "compare", "exported"]) {
              const calls: Array<string> = [];
              const runCheck = ({
                mutationId,
              }: {
                readonly mutationId: string;
              }) => {
                calls.push(mutationId);
                return observedCheck(
                  !caught && mutationId === entry.id
                    ? undefined
                    : byId.get(mutationId)
                );
              };
              const out =
                mode === "exported"
                  ? yield* runBenchCli({
                      argv: [
                        "mutate",
                        "--manifest",
                        exportedPath,
                        "--source-root",
                        root,
                        "--check-cmd",
                        "check",
                        ...flags,
                      ],
                      deps: { mutate: { runCheck } },
                    })
                  : yield* runBugReplayCli({
                      argv: [
                        "replay",
                        ...args,
                        "--check-cmd",
                        "check",
                        ...flags,
                        ...(mode === "compare" ? ["--compare-recorded"] : []),
                      ],
                      deps: { runCheck },
                    });
              assert.deepStrictEqual(calls, [
                "",
                ...Arr.map(rows, (e) => e.id),
              ]);
              assert.strictEqual(out.exitCode, caught ? 1 : 0, out.stderr);
              assert.include(out.stdout, entry.id);
              assert.include(out.stdout, reason);
              assert.include(out.stdout, review);
              assert.include(
                out.stdout,
                json ? '"equivalent": 1' : "equivalent=1"
              );
              assert.include(out.stdout, json ? '"killed": 24' : "killed=24");
              assert.include(out.stdout, json ? '"survived": 0' : "survived=0");
            }
          }
          for (const argv of [
            ["summary", "--manifest", file],
            ["verify", ...args],
          ]) {
            const out = yield* runBugReplayCli({ argv: [...argv, ...flags] });
            assert.strictEqual(out.exitCode, 0, out.stderr);
            assert.include(
              out.stdout,
              json ? '"equivalent": 1' : "equivalent=1"
            );
            assert.include(out.stdout, reason);
            assert.include(out.stdout, review);
          }
        }
      })
    ),
  TIMEOUT
);
