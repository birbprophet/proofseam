import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import {
  assignEvalSplits,
  type BugProvenance,
  type BugReplayEntry,
  type BugReplayManifest,
  type BugSplit,
  type BugSubsystem,
  DEFAULT_EVAL_FRACTION,
  DEFAULT_EVAL_SEED,
  type EscalationLadder,
  type HoldoutEntry,
  type HoldoutManifest,
} from "../bug-replay.ts";

export const equivalentIds = ["pr590-fit-bvar-ignore-none"];

export const TIMEOUT = 60_000;
export const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");

export const sha256Hex = (data: string | Uint8Array): string =>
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

export const makeSampleManifest = (
  seed = DEFAULT_EVAL_SEED
): BugReplayManifest => {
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

export const observedCheck = (entry?: HoldoutEntry) =>
  Result.succeed({
    exitCode: entry === undefined ? 0 : 1,
    signal: null,
    timedOut: false,
    evidence:
      entry === undefined
        ? ""
        : JSON.stringify([entry.ladder, entry.oracle]) + "\n",
  });

export const makeHoldoutEntry = (
  overrides?: Partial<HoldoutEntry>
): HoldoutEntry => ({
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

export const bugReplayOps = { makeHoldoutManifest, withTempDir };
