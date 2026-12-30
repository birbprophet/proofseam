import * as OpenTuiCommand from "@effect/ui-opentui/OpenTuiCommand";
import { assert, describe, it } from "@effect/vitest";
import {
  activeInspectorKind,
  assuranceLedger,
  buildCheckSnapshot,
  emptySnapshot,
  formatDuration,
  ProofseamWatchTui,
  RunVerification,
  WatchMsg,
} from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Component from "effect/ui/Component";
import { Story } from "effect/ui/testing";

const passSnap = buildCheckSnapshot({
  cwd: "/repo",
  durations: new Map([
    ["formal", 42],
    ["verifier", 1350],
  ]),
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
  durations: new Map([
    ["formal", 180],
    ["witness", 64],
    ["verifier", 910],
  ]),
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
    readonly elapsedMs: number;
    readonly spinnerFrame: number;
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
  if (story.model.spinnerFrame < 0 || story.model.spinnerFrame >= 10)
    return false;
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
  const ledger = assuranceLedger(story.model.snapshot);
  if (
    ledger.proven < 0 ||
    ledger.tested < 0 ||
    ledger.trustedTcb < 0 ||
    ledger.na < 0
  )
    return false;
  if (activeInspectorKind(story.model.snapshot) === "witness" && wLen === 0)
    return false;
  return !story.model.running && story.model.snapshot.ok
    ? story.model.snapshot.exitCode === 0 &&
        !A.some(story.model.snapshot.lanes, (l) => l.status === "failed")
    : true;
};

const parseRenderedMs = (rendered: string): number => {
  if (Str.endsWith("ms")(rendered)) return Number(Str.slice(0, -2)(rendered));
  if (Str.endsWith("s")(rendered))
    return Number(Str.slice(0, -1)(rendered)) * 1000;
  return Number.NaN;
};

const durationPropertyHolds = (): boolean => {
  const samples: Array<number> = [
    -1000, -5, -1, -0.6, -0.1, 0, 0.4, 0.5, 42, 999, 999.4, 999.5, 1000, 1049,
    1050, 1350, 9999, 60_000,
  ];
  let state = 0x9e37_79b9;
  for (let i = 0; i < 64; i += 1) {
    state = (Math.imul(state ^ (state >>> 15), 0x85eb_ca6b) >>> 0) % 120_000;
    samples.push(state - 20_000 + (i % 10) * 0.1);
  }
  const sorted = A.sort(samples, Num.Order);
  let prev = -1;
  for (const ms of sorted) {
    const out = formatDuration(ms);
    const rounded = Math.max(0, Math.round(ms));
    if (rounded === 0 && out !== "0ms") return false;
    if (rounded > 0 && rounded < 1000) {
      if (!/^[0-9]+ms$/u.test(out) || parseRenderedMs(out) !== rounded)
        return false;
    }
    if (rounded >= 1000) {
      if (!/^[0-9]+\.[0-9]s$/u.test(out)) return false;
      if (Math.abs(parseRenderedMs(out) - rounded) > 50.0001) return false;
    }
    const parsed = parseRenderedMs(out);
    if (!Number.isFinite(parsed) || parsed < prev) return false;
    prev = parsed;
  }
  return true;
};

describe("ProofseamWatchTui cockpit Effect UI stories", () => {
  it("explores cockpit views, inspector auto-selection, durations, and shortcuts via Story.explore", () => {
    assert.strictEqual(durationPropertyHolds(), true);

    const s = Story.start(ProofseamWatchTui, baseProps);
    assert.strictEqual(activeInspectorKind(s.model.snapshot), "cache");
    assert.strictEqual(formatDuration(42), "42ms");
    assert.strictEqual(formatDuration(1350), "1.4s");
    assert.strictEqual(formatDuration(-5), "0ms");
    s.send(WatchMsg.RequestedRun())
      .keepPending(RunVerification)
      .send(
        WatchMsg.LaneUpdated({
          lane: "lean4",
          status: "passed",
          detail: "3 theorems",
          exitCode: 0,
          durationMs: 1350,
        })
      )
      .send(WatchMsg.Ticked())
      .resolve(RunVerification, WatchMsg.CompletedRun({ snapshot: failSnap }));
    assert.strictEqual(activeInspectorKind(s.model.snapshot), "witness");
    assert.strictEqual(assuranceLedger(s.model.snapshot).trustedTcb, 2);
    assert.strictEqual(s.model.snapshot.lanes[0]?.durationMs, 910);
    s.send(WatchMsg.MovedWitness({ delta: 1 }))
      .send(WatchMsg.MovedWitness({ delta: 9 }))
      .send(WatchMsg.ToggledDiffView())
      .send(WatchMsg.CycledView())
      .send(WatchMsg.CycledView())
      .send(WatchMsg.CycledView())
      .send(WatchMsg.Ticked());
    assert.strictEqual(s.model.selectedWitness, 1);
    assert.strictEqual(s.model.diffView, "split");
    assert.strictEqual(s.model.view, "overview");
    assert.strictEqual(s.model.spinnerFrame, 0);

    const watching = s.model.watching;
    s.send(WatchMsg.ToggledWatch());
    assert.strictEqual(s.model.watching, !watching);
    s.send(WatchMsg.ToggledWatch());
    assert.strictEqual(s.model.watching, watching);

    const explored = Story.explore(ProofseamWatchTui, baseProps, {
      messages: [
        WatchMsg.RequestedRun(),
        WatchMsg.LaneUpdated({
          lane: "lean4",
          status: "running",
          detail: "checking",
          exitCode: 0,
          durationMs: 42,
        }),
        WatchMsg.Ticked(),
        WatchMsg.CycledView(),
        WatchMsg.MovedWitness({ delta: 1 }),
        WatchMsg.MovedWitness({ delta: -1 }),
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
          message._tag === "SelectedView" ||
          message._tag === "CycledView" ||
          message._tag === "SelectedWitness" ||
          message._tag === "MovedWitness" ||
          message._tag === "ToggledDiffView" ||
          message._tag === "ToggledWatch"
        ) {
          if (
            after.running !== before.running ||
            after.queuedRerun !== before.queuedRerun ||
            after.snapshot !== before.snapshot
          ) {
            return false;
          }
          if (message._tag === "MovedWitness") {
            const last = before.snapshot.witnesses.length - 1;
            return (
              after.selectedWitness ===
              Num.clamp(before.selectedWitness + message.delta, {
                minimum: 0,
                maximum: Math.max(0, last),
              })
            );
          }
          if (message._tag === "ToggledWatch") {
            return after.watching === !before.watching;
          }
          if (message._tag === "ToggledDiffView") {
            return after.diffView !== before.diffView;
          }
          return true;
        }
        if (message._tag === "CompletedRun") {
          const expectedKind =
            after.snapshot.witnesses.length > 0 ? "witness" : "cache";
          return activeInspectorKind(after.snapshot) === expectedKind;
        }
        if (message._tag === "Ticked" && !before.running) {
          return (
            after.spinnerFrame === before.spinnerFrame &&
            after.elapsedMs === before.elapsedMs
          );
        }
        if (message._tag === "LaneUpdated" && !before.running) {
          return after.snapshot === before.snapshot;
        }
        return true;
      },
      invariant: inv,
      depth: 4,
      states: 12_000,
    });
    assert.isAbove(explored.states, 100);
  });

  it.effect(
    "verifies random interleaved cockpit messages and settlements via Story.check",
    () =>
      Story.check(
        ProofseamWatchTui,
        { ...baseProps, autoRun: true },
        {
          messages: S.Union([
            WatchMsg.cases.RequestedRun,
            WatchMsg.cases.LaneUpdated,
            WatchMsg.cases.SelectedView,
            WatchMsg.cases.CycledView,
            WatchMsg.cases.SelectedWitness,
            WatchMsg.cases.MovedWitness,
            WatchMsg.cases.ToggledDiffView,
            WatchMsg.cases.ToggledWatch,
            WatchMsg.cases.Ticked,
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
