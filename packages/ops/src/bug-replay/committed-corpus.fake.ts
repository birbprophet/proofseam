import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  type BugSplitFilter,
  computeEscalationSummary,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  type EscalationSummary,
  filterEntriesBySplit,
  formatEscalationSummary,
  formatTargetVerification,
  matchesRecordedProjection,
  parseBugReplayManifest,
  publicReplayVerdict,
  runBugReplay,
  type TargetVerificationReport,
  type TargetVerificationRow,
  toKcheckBenchManifest,
  verifyBugReplayTargets,
} from "../bug-replay.ts";
import {
  equivalenceSummary,
  type MutationReplayReport,
  parseMutationManifest,
} from "../kcheck-bench.ts";
import { bugReplayOps, equivalentIds, REPO_ROOT } from "./support.fake.ts";

const { withTempDir } = bugReplayOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testCommittedManifest = () =>
  Effect.sync(() => {
    const manifestPath = path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH);
    const raw = readUtf8(manifestPath);
    assert.strictEqual(Str.includes("sealed-holdout")(raw), false);
    assert.strictEqual(Str.includes("holdout")(raw), false);
    const parsed = parseBugReplayManifest(raw);
    assert(Result.isSuccess(parsed));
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
      assert(Result.isSuccess(projected));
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
    assert(Result.isSuccess(verifiedRes));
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
  });

export const testComparisonMembership = () =>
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
  });

export const testProjectionDrift = () =>
  withTempDir("proofseam-projection-", (root) =>
    Effect.gen(function* () {
      const manifestPath = path.join(
        REPO_ROOT,
        DEFAULT_BUG_REPLAY_MANIFEST_PATH
      );
      const corpus = yield* Effect.fromResult(
        parseBugReplayManifest(readUtf8(manifestPath))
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
  );
