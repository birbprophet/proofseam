import * as fs from "node:fs";
import { Module } from "node:module";

import type * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as Stream from "effect/Stream";
import * as Head from "effect/ui/Head";
import * as Subscription from "effect/ui/Subscription";

import { getCachedReceipt, readHmacOption } from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";
import {
  activeInspectorKind,
  assuranceLedger,
  type CacheInfo,
  type CacheItem,
  type CopyStatus,
  LaneKind,
  LaneStatus,
  RunVerification,
  shouldLaunchTui,
  SPINNER,
  TICK_MS,
  tuiModelOps,
  WatchEvents,
  WatchMsg,
  WatchSnapshot,
} from "./tui-model.ts";
import { tuiViewOps } from "./tui-view.ts";

export {
  activeInspectorKind,
  assuranceLedger,
  LaneKind,
  LaneStatus,
  RunVerification,
  shouldLaunchTui,
  WatchEvents,
  WatchMsg,
  WatchSnapshot,
};

const ENTRY_FILE = /^([0-9a-f]{64})\.json$/u;

export const formatDuration = (ms: number): string => {
  const safe = Math.max(0, Math.round(ms));
  return safe < 1000 ? `${safe}ms` : `${(safe / 1000).toFixed(1)}s`;
};

export const inspectMerkleCache = (i: {
  readonly cacheDir: string;
  readonly receipts: ReadonlyArray<C.VerificationReceipt>;
  readonly bypassed?: boolean | undefined;
}): typeof CacheInfo.Type => {
  const bypassed = i.bypassed === true;
  const bySpec = new Map<string, string>();
  const specOf = (r: C.VerificationReceipt) =>
    `${r.moduleName}:${r.specHash}:${r.policy?.policyDigest ?? ""}`;
  const hmac = E.runSyncExit(readHmacOption);
  const names = R.try(() => fs.readdirSync(i.cacheDir));
  if (Exit.isSuccess(hmac) && R.isSuccess(names)) {
    for (const name of names.success) {
      const hex = ENTRY_FILE.exec(name)?.[1];
      if (hex === undefined) continue;
      const found = getCachedReceipt({
        cacheDir: i.cacheDir,
        cacheKey: `sha256:${hex}`,
        ...hmac.value,
      });
      if (R.isFailure(found) || found.success._tag !== "Hit") continue;
      const { key, receipt } = found.success.entry;
      bySpec.set(specOf(receipt), key.cacheKey);
    }
  }
  const entries: Array<typeof CacheItem.Type> = [];
  let hits = 0;
  let misses = 0;
  for (const r of i.receipts) {
    const key = bySpec.get(specOf(r));
    if (bypassed) {
      entries.push({
        target: r.moduleName,
        status: "bypassed",
        digest: r.specHash,
      });
    } else if (key !== undefined) {
      hits += 1;
      entries.push({ target: r.moduleName, status: "hit", digest: key });
    } else {
      misses += 1;
      entries.push({
        target: r.moduleName,
        status: "miss",
        digest: r.specHash,
      });
    }
  }
  return { cacheDir: i.cacheDir, hits, misses, bypassed, entries };
};

export const emptySnapshot = (i: {
  readonly cwd: string;
  readonly cacheDir?: string | undefined;
  readonly bypassed?: boolean | undefined;
}): WatchSnapshot => tuiModelOps.buildEmptySnapshot(i, inspectMerkleCache);

export const buildCheckSnapshot = (i: {
  readonly cwd: string;
  readonly cacheDir?: string | undefined;
  readonly report: Sh.CheckReport;
  readonly bypassed?: boolean | undefined;
  readonly durations?: ReadonlyMap<Sh.Tier, number> | undefined;
}): WatchSnapshot => tuiModelOps.buildSnapshotFromReport(i, inspectMerkleCache);

const terminalModule = (request: string, fromDir?: string) => {
  const { file } = Runtime.resolveRuntime("@effect/ui-opentui")(
    request,
    fromDir
  );
  const loader = new Module(file);
  loader.filename = file;
  return loader;
};

const loadBindings = (fromDir?: string) => {
  const view = terminalModule("@effect/ui-opentui/OpenTui", fromDir);
  const command = terminalModule("@effect/ui-opentui/OpenTuiCommand", fromDir);
  const subscription = terminalModule(
    "@effect/ui-opentui/OpenTuiSubscription",
    fromDir
  );
  return {
    vocabulary: tuiModelOps.decodeVocabulary(
      typeof Bun === "undefined"
        ? view.require("@effect/ui-opentui/OpenTui")
        : require("@effect/ui-opentui/OpenTui")
    ).vocabulary,
    commands: tuiModelOps.decodeCommands(
      typeof Bun === "undefined"
        ? command.require("@effect/ui-opentui/OpenTuiCommand")
        : require("@effect/ui-opentui/OpenTuiCommand")
    ),
    subscriptions: tuiModelOps.decodeSubscriptions(
      typeof Bun === "undefined"
        ? subscription.require("@effect/ui-opentui/OpenTuiSubscription")
        : require("@effect/ui-opentui/OpenTuiSubscription")
    ),
  };
};
let terminal: ReturnType<typeof loadBindings> | undefined;
export const prepareTerminal = (fromDir?: string) => {
  try {
    const bindings = loadBindings(fromDir);
    const quit = bindings.commands.quit();
    const shortcuts = bindings.subscriptions.shortcuts([
      { key: "q", message: WatchMsg.RequestedQuit() },
    ]);
    if (!Sh.isRec(quit) || !Sh.isRec(shortcuts))
      throw Runtime.failure("@effect/ui-opentui")("invalid terminal bindings");
    terminal = bindings;
    return bindings;
  } catch (cause) {
    throw Runtime.failure("@effect/ui-opentui")(cause);
  }
};
const vocabulary = () => (terminal ?? prepareTerminal()).vocabulary;
const commands = () => (terminal ?? prepareTerminal()).commands;
const subscriptions = () => (terminal ?? prepareTerminal()).subscriptions;

export const ProofseamWatchTui = tuiViewOps
  .defineWatchSpec({
    get name() {
      return vocabulary().name;
    },
    get tags() {
      return vocabulary().tags;
    },
    get textParents() {
      return vocabulary().textParents;
    },
  })
  .make({
    init: ($) => {
      const initSnap = tuiModelOps.norm($.props.initial);
      const base = {
        view: "overview" as const,
        running: $.props.autoRun,
        queuedRerun: false,
        watching: $.props.watchEnabled,
        diffView: "unified" as const,
        selectedWitness: 0,
        spinnerFrame: 0,
        elapsedMs: 0,
        lastError: O.none<string>(),
        copyStatus: O.none<typeof CopyStatus.Type>(),
        snapshot: $.props.autoRun ? tuiModelOps.markRun(initSnap) : initSnap,
      };
      return $.props.autoRun
        ? $.set(base).run(RunVerification.make({ cwd: $.props.cwd }))
        : base;
    },
    update: {
      RequestedRun: ($) =>
        $.model.running
          ? $.evolve({ queuedRerun: true })
          : $.evolve({
              running: true,
              queuedRerun: false,
              spinnerFrame: 0,
              elapsedMs: 0,
              lastError: O.none<string>(),
              snapshot: tuiModelOps.markRun,
            }).run(RunVerification.make({ cwd: $.props.cwd })),
      LaneUpdated: ($, { lane: k, status, detail, exitCode, durationMs }) =>
        $.model.running
          ? $.evolve({
              snapshot: (s) => ({
                ...s,
                lanes: A.map(s.lanes, (l) =>
                  l.lane === k
                    ? { ...l, status, detail, exitCode, durationMs }
                    : l
                ),
              }),
            })
          : $.model,
      CompletedRun: ($, { snapshot }) => {
        const next = tuiModelOps.norm(snapshot);
        const selectedWitness = tuiModelOps.clampIdx(
          $.model.selectedWitness,
          next.witnesses.length
        );
        return $.model.queuedRerun
          ? $.evolve({
              running: true,
              queuedRerun: false,
              spinnerFrame: 0,
              elapsedMs: 0,
              lastError: O.none<string>(),
              selectedWitness,
              snapshot: tuiModelOps.markRun(next),
            }).run(RunVerification.make({ cwd: $.props.cwd }))
          : $.evolve({
              running: false,
              queuedRerun: false,
              spinnerFrame: 0,
              lastError: O.none<string>(),
              selectedWitness,
              snapshot: next,
            });
      },
      FailedRun: ($, { message }) =>
        $.model.queuedRerun
          ? $.evolve({
              running: true,
              queuedRerun: false,
              spinnerFrame: 0,
              elapsedMs: 0,
              lastError: O.some(message),
            }).run(RunVerification.make({ cwd: $.props.cwd }))
          : $.evolve({
              running: false,
              queuedRerun: false,
              spinnerFrame: 0,
              lastError: O.some(message),
              snapshot: (s) =>
                tuiModelOps.norm({
                  ...s,
                  ok: false,
                  exitCode: 1,
                  lanes: A.map(s.lanes, (l) =>
                    l.status === "running"
                      ? {
                          ...l,
                          status: "failed" as const,
                          detail: message,
                          exitCode: 1,
                        }
                      : l
                  ),
                }),
            }),
      SelectedView: ($, { view }) => $.evolve({ view }),
      CycledView: ($) => $.evolve({ view: tuiModelOps.nextView }),
      SelectedWitness: ($, { index }) =>
        $.evolve({
          selectedWitness: tuiModelOps.clampIdx(
            index,
            $.model.snapshot.witnesses.length
          ),
        }),
      MovedWitness: ($, { delta }) =>
        $.evolve({
          selectedWitness: tuiModelOps.clampIdx(
            $.model.selectedWitness + delta,
            $.model.snapshot.witnesses.length
          ),
        }),
      ToggledDiffView: ($) =>
        $.evolve({ diffView: (v) => (v === "unified" ? "split" : "unified") }),
      ToggledWatch: ($) => $.evolve({ watching: (w) => !w }),
      Ticked: ($) =>
        $.model.running
          ? $.evolve({
              spinnerFrame: (f) => (f + 1) % SPINNER.length,
              elapsedMs: (ms) => ms + TICK_MS,
            })
          : $.model,
      RequestedCopy: ($) => {
        const verdict = tuiModelOps.verdictOf(false, $.model.snapshot);
        return $.run(
          commands().writeClipboardText(
            $.model.snapshot.witnesses[$.model.selectedWitness]?.diff ??
              `proofseam ${verdict.label}`,
            ({ status }) => WatchMsg.CompletedCopy({ status })
          )
        );
      },
      CompletedCopy: ($, { status }) =>
        $.evolve({ copyStatus: O.some(status) }),
      RequestedQuit: ($) => $.run(commands().quit()),
    },
    subscriptions: ({ model }) => [
      subscriptions().shortcuts([
        { key: "q", message: WatchMsg.RequestedQuit() },
        { key: "escape", message: WatchMsg.RequestedQuit() },
        { key: "r", message: WatchMsg.RequestedRun() },
        { key: "1", message: WatchMsg.SelectedView({ view: "overview" }) },
        { key: "2", message: WatchMsg.SelectedView({ view: "witness" }) },
        { key: "3", message: WatchMsg.SelectedView({ view: "cache" }) },
        { key: "tab", message: WatchMsg.CycledView(), whileTyping: true },
        { key: "j", message: WatchMsg.MovedWitness({ delta: 1 }) },
        { key: "k", message: WatchMsg.MovedWitness({ delta: -1 }) },
        { key: "v", message: WatchMsg.ToggledDiffView() },
        { key: "w", message: WatchMsg.ToggledWatch() },
        { key: "c", message: WatchMsg.RequestedCopy() },
      ]),
      (model.watching || model.running) &&
        Subscription.make("watch-events", Stream.unwrap(WatchEvents)),
      model.running &&
        Subscription.make(
          "spinner-tick",
          Stream.tick(Duration.millis(TICK_MS)).pipe(
            Stream.as(WatchMsg.Ticked())
          )
        ),
    ],
    head: ({ model }) => [
      Head.title(
        `proofseam ${tuiModelOps.verdictOf(model.running, model.snapshot).label}`
      ),
    ],
    view: tuiViewOps.makeWatchView(formatDuration),
  });
