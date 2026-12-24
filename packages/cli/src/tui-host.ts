import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import { FileSystem } from "effect/FileSystem";
import * as Layer from "effect/Layer";
import { Path } from "effect/Path";
import { ChildProcessSpawner } from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

import * as Ch from "./cli-check.ts";
import * as Sh from "./cli-shared.ts";
import * as Tui from "./tui.ts";

export interface LaunchTuiInput {
  readonly watch: boolean;
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly cacheDir?: string | undefined;
}

const IGNORED = [
  ".git",
  "node_modules",
  "dist",
  ".proofseam-cache",
  ".lake",
  "target",
];
const isIgnored = (n: string) =>
  A.some(
    IGNORED,
    (s) => n === s || T.startsWith(`${s}/`)(n) || T.includes(`/${s}/`)(n)
  );
const TIER_LANE: Record<Sh.Tier, Tui.LaneKind> = {
  verifier: "lean4",
  formal: "z3",
  witness: "witness",
  realize: "quorum",
};
const laneStatus = (ev: Ch.TierProgressEvent): Tui.LaneStatus => {
  if (ev.status === "running") return "running";
  return ev.outcome?.ok === true ? "passed" : "failed";
};

const watchStream = (cwd: string): Stream.Stream<Tui.WatchMsg> =>
  Stream.unwrap(
    E.gen(function* () {
      const q = yield* Queue.unbounded<Tui.WatchMsg>();
      yield* E.acquireRelease(
        E.sync(() =>
          fs.watch(cwd, { recursive: true }, (_ev, f) => {
            if (typeof f !== "string" || !isIgnored(f))
              Queue.offerUnsafe(q, Tui.WatchMsg.RequestedRun());
          })
        ),
        (w) => E.sync(() => w.close())
      );
      return Stream.fromQueue(q).pipe(Stream.debounce(Duration.millis(120)));
    })
  );

export const launchTui = async (input: LaunchTuiInput): Promise<number> => {
  const OpenTuiHost = await import("@effect/ui-opentui/OpenTuiHost");
  const cwd = path.resolve(input.cwd);
  let lastExitCode = 0;
  const runLayer = Layer.unwrap(
    E.gen(function* () {
      const bus = yield* Queue.unbounded<Tui.WatchMsg>();
      const base = Stream.fromQueue(bus);
      const events =
        input.watch && Sh.isDir(cwd)
          ? Stream.merge(base, watchStream(cwd))
          : base;
      const cmd = Tui.RunVerification.toLayer(
        E.gen(function* () {
          const ctx = yield* E.context<Sh.CliServices>();
          const svcs = Context.pick(ChildProcessSpawner, FileSystem, Path)(ctx);
          return () =>
            E.gen(function* () {
              const clock = yield* Clock.Clock;
              const started = new Map<Sh.Tier, number>();
              const durations = new Map<Sh.Tier, number>();
              const ex = yield* E.exit(
                Ch.runCheck({
                  cwd,
                  config: input.config,
                  onTier: (ev) => {
                    const now = Number(clock.monotonicTimeNanosUnsafe()) / 1e6;
                    let durationMs = 0;
                    if (ev.status === "running") {
                      started.set(ev.tier, now);
                    } else {
                      const t0 = started.get(ev.tier) ?? now;
                      durationMs = Math.max(0, Math.round(now - t0));
                      durations.set(ev.tier, durationMs);
                    }
                    Queue.offerUnsafe(
                      bus,
                      Tui.WatchMsg.LaneUpdated({
                        lane: TIER_LANE[ev.tier],
                        status: laneStatus(ev),
                        detail:
                          ev.status === "running"
                            ? "running..."
                            : (ev.outcome?.summary ?? "done"),
                        exitCode: ev.outcome?.exitCode ?? 0,
                        durationMs,
                      })
                    );
                  },
                })
              );
              if (Exit.isFailure(ex)) {
                lastExitCode = 1;
                return Tui.WatchMsg.FailedRun({
                  message: Sh.errorMessage(ex.cause),
                });
              }
              const snapshot = Tui.buildCheckSnapshot({
                cwd,
                cacheDir: input.cacheDir,
                report: ex.value,
                durations,
              });
              lastExitCode = snapshot.exitCode;
              return Tui.WatchMsg.CompletedRun({ snapshot });
            }).pipe(E.provideContext(svcs));
        })
      );
      return Layer.merge(cmd, Layer.succeed(Tui.WatchEvents, events));
    })
  ).pipe(Layer.provide(NodeServices.layer));
  return OpenTuiHost.run(Tui.ProofseamWatchTui, {
    cwd,
    watchEnabled: input.watch,
    autoRun: true,
    initial: Tui.emptySnapshot({ cwd, cacheDir: input.cacheDir }),
  }).pipe(
    E.map(() => lastExitCode),
    E.provide(runLayer),
    E.runPromise
  );
};
