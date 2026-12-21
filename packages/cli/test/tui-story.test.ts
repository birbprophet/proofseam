import * as OpenTuiCommand from "@effect/ui-opentui/OpenTuiCommand";
import { assert, describe, it } from "@effect/vitest";
import {
  buildCheckSnapshot,
  emptySnapshot,
  ProofseamWatchTui,
  RunVerification,
  WatchMsg,
} from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Component from "effect/ui/Component";
import { Story } from "effect/ui/testing";

const passSnap = buildCheckSnapshot({
  cwd: "/repo",
  report: {
    tool: "proofseam",
    command: "check",
    mode: "gate",
    config: "proofseam.json",
    ok: true,
    ran: ["formal", "verifier"],
    skipped: ["witness", "realize"],
    tiers: [
      { tier: "formal", ok: true, exitCode: 0, summary: "all 4 specs sealed" },
      { tier: "verifier", ok: true, exitCode: 0, summary: "A: 3 theorems" },
    ],
  },
});
const failSnap = buildCheckSnapshot({
  cwd: "/repo",
  report: {
    tool: "proofseam",
    command: "check",
    mode: "gate",
    config: "proofseam.json",
    ok: false,
    ran: ["formal", "witness", "verifier"],
    skipped: ["realize"],
    tiers: [
      {
        tier: "formal",
        ok: false,
        exitCode: 2,
        summary: "z3 counterexample x=7",
      },
      { tier: "witness", ok: false, exitCode: 2, summary: "drift in seam A" },
      { tier: "verifier", ok: true, exitCode: 0, summary: "A: 3 theorems" },
    ],
  },
});
const bypassedSnap = {
  ...failSnap,
  cache: { ...failSnap.cache, bypassed: true, hits: 3 },
};
const baseProps = {
  cwd: "/repo",
  watchEnabled: true,
  autoRun: false,
  initial: emptySnapshot({ cwd: "/repo" }),
};
const inv = (story: {
  readonly model: {
    readonly running: boolean;
    readonly queuedRerun: boolean;
    readonly selectedWitness: number;
    readonly snapshot: typeof passSnap;
  };
  readonly pending: ReadonlyArray<{
    readonly command: { readonly name: string };
  }>;
}) => {
  const runs = A.filter(
    story.pending,
    (p) => p.command.name === "@proofseam/cli/tui/RunVerification"
  ).length;
  if (runs > 1 || story.model.running !== (runs === 1)) return false;
  if (!story.model.running && story.model.queuedRerun) return false;
  const wLen = story.model.snapshot.witnesses.length;
  if (
    wLen === 0
      ? story.model.selectedWitness !== 0
      : story.model.selectedWitness < 0 || story.model.selectedWitness >= wLen
  )
    return false;
  if (
    story.model.snapshot.cache.bypassed &&
    story.model.snapshot.cache.hits !== 0
  )
    return false;
  return !story.model.running && story.model.snapshot.ok
    ? story.model.snapshot.exitCode === 0 &&
        !A.some(story.model.snapshot.lanes, (l) => l.status === "failed")
    : true;
};

describe("ProofseamWatchTui Effect UI stories", () => {
  it("explores verification lifecycle, witness bounds, and cache bypass via Story.explore", () => {
    const explored = Story.explore(ProofseamWatchTui, baseProps, {
      messages: [
        WatchMsg.RequestedRun(),
        WatchMsg.LaneUpdated({
          lane: "lean4",
          status: "running",
          detail: "checking",
          exitCode: 0,
        }),
        WatchMsg.CycledTab(),
        WatchMsg.SelectedWitness({ index: 1 }),
        WatchMsg.SelectedWitness({ index: 99 }),
        WatchMsg.ToggledDiffView(),
        WatchMsg.ToggledWatch(),
      ],
      commands: [
        [
          RunVerification,
          {
            success: [
              WatchMsg.CompletedRun({ snapshot: passSnap }),
              WatchMsg.CompletedRun({ snapshot: failSnap }),
              WatchMsg.CompletedRun({ snapshot: bypassedSnap }),
              WatchMsg.FailedRun({ message: "io" }),
            ],
          },
        ],
      ],
      transition: ({ before, message, after }) => {
        if (
          message._tag === "SelectedTab" ||
          message._tag === "CycledTab" ||
          message._tag === "SelectedWitness" ||
          message._tag === "ToggledDiffView" ||
          message._tag === "ToggledWatch"
        ) {
          return (
            after.running === before.running &&
            after.queuedRerun === before.queuedRerun &&
            after.snapshot === before.snapshot
          );
        }
        if (message._tag === "LaneUpdated" && !before.running) {
          return after.snapshot === before.snapshot;
        }
        return true;
      },
      invariant: inv,
      depth: 4,
      states: 10_000,
    });
    assert.isAbove(explored.states, 100);
  });
  it.effect(
    "verifies random interleaved messages and command settlements via Story.check",
    () =>
      Story.check(
        ProofseamWatchTui,
        { ...baseProps, autoRun: true },
        {
          messages: S.Union([
            WatchMsg.cases.RequestedRun,
            WatchMsg.cases.LaneUpdated,
            WatchMsg.cases.SelectedTab,
            WatchMsg.cases.CycledTab,
            WatchMsg.cases.SelectedWitness,
            WatchMsg.cases.ToggledDiffView,
            WatchMsg.cases.ToggledWatch,
            WatchMsg.cases.RequestedCopy,
            WatchMsg.cases.RequestedQuit,
          ]),
          commands: [
            [
              RunVerification,
              {
                success: S.Union([
                  WatchMsg.cases.CompletedRun,
                  WatchMsg.cases.FailedRun,
                ]),
              },
            ],
            [
              OpenTuiCommand.WriteClipboardText,
              {
                success: S.Struct({
                  status: S.Literals([
                    "written",
                    "sent",
                    "unsupported",
                    "failed",
                  ]),
                }),
              },
            ],
            [OpenTuiCommand.Quit, { success: Component.Noop }],
          ],
          invariant: inv,
          runs: 60,
        }
      ).pipe(E.asVoid)
  );
});
