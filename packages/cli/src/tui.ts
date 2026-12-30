import * as fs from "node:fs";
import { Module } from "node:module";
import * as path from "node:path";

import type * as OpenTui from "@effect/ui-opentui/OpenTui";
import type * as OpenTuiCommand from "@effect/ui-opentui/OpenTuiCommand";
import type * as OpenTuiSubscription from "@effect/ui-opentui/OpenTuiSubscription";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as T from "effect/String";
import * as Command from "effect/ui/Command";
import * as Component from "effect/ui/Component";
import * as Head from "effect/ui/Head";
import * as Subscription from "effect/ui/Subscription";
import * as UiSchema from "effect/ui/UiSchema";

import {
  DEFAULT_MERKLE_CACHE_DIR,
  getCachedReceipt,
  readHmacOption,
} from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

const THEME = {
  canvas: "#070d1b",
  surface: "#0e1c34",
  elevated: "#132441",
  driftBg: "#30212a",
  runBg: "#243557",
  border: "#35496a",
  borderMuted: "#5b7ca6",
  borderFocus: "#99caff",
  text: "#f2f6ff",
  dim: "#b1c3dc",
  ice: "#99caff",
  copper: "#ffaf80",
  pass: "#7ee787",
  fail: "#ff7b72",
  diffAddBg: "#0d261a",
  diffDelBg: "#30212a",
  diffCtxBg: "#0e1c34",
  diffNumAddBg: "#113322",
  diffNumDelBg: "#3d2430",
} as const;

const ATTR_DIM = 2;
const TICK_MS = 120;
const SPINNER = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];

const TuiView = S.Literals(["overview", "witness", "cache"]);
type TuiView = typeof TuiView.Type;
export const LaneKind = S.Literals(["lean4", "z3", "witness", "quorum"]);
export type LaneKind = typeof LaneKind.Type;
export const LaneStatus = S.Literals([
  "idle",
  "running",
  "passed",
  "failed",
  "skipped",
]);
export type LaneStatus = typeof LaneStatus.Type;

const Lane = S.Struct({
  lane: LaneKind,
  label: S.String,
  status: LaneStatus,
  detail: S.String,
  exitCode: S.Int,
  durationMs: S.Int,
});
const Witness = S.Struct({
  title: S.String,
  source: S.String,
  verdict: S.String,
  diff: S.String,
});
const CacheItem = S.Struct({
  target: S.String,
  status: S.Literals(["hit", "miss", "bypassed"]),
  digest: S.String,
});
const CacheInfo = S.Struct({
  cacheDir: S.String,
  hits: S.Int,
  misses: S.Int,
  bypassed: S.Boolean,
  entries: S.Array(CacheItem),
});
const CopyStatus = S.Literals(["written", "sent", "unsupported", "failed"]);

export const WatchSnapshot = S.Struct({
  ok: S.Boolean,
  mode: C.ProofseamMode,
  lanes: S.Array(Lane),
  witnesses: S.Array(Witness),
  cache: CacheInfo,
  exitCode: S.Int,
});
export type WatchSnapshot = typeof WatchSnapshot.Type;

export const WatchMsg = UiSchema.TaggedEnum({
  RequestedRun: {},
  LaneUpdated: {
    lane: LaneKind,
    status: LaneStatus,
    detail: S.String,
    exitCode: S.Int,
    durationMs: S.Int,
  },
  CompletedRun: { snapshot: WatchSnapshot },
  FailedRun: { message: S.String },
  SelectedView: { view: TuiView },
  CycledView: {},
  SelectedWitness: { index: S.Int },
  MovedWitness: { delta: S.Int },
  ToggledDiffView: {},
  ToggledWatch: {},
  Ticked: {},
  RequestedCopy: {},
  CompletedCopy: { status: CopyStatus },
  RequestedQuit: {},
});
export type WatchMsg = typeof WatchMsg.Type;

export class RunVerification extends Command.Service<RunVerification>()(
  "@proofseam/cli/tui/RunVerification",
  { args: { cwd: S.String }, success: WatchMsg }
) {}
export const WatchEvents = Context.Reference<Stream.Stream<WatchMsg>>(
  "@proofseam/cli/tui/WatchEvents",
  { defaultValue: () => Stream.empty }
);

export const shouldLaunchTui = (i: {
  readonly tui: boolean;
  readonly json: boolean;
  readonly isTTY: boolean;
}) => i.tui && !i.json && i.isTTY;

const VIEWS: ReadonlyArray<TuiView> = ["overview", "witness", "cache"];
const VIEW_LABELS: Record<TuiView, string> = {
  overview: "1 overview",
  witness: "2 witness",
  cache: "3 cache",
};
const ENTRY_FILE = /^([0-9a-f]{64})\.json$/u;
const decRecs = S.decodeUnknownResult(S.Array(C.VerificationReceipt));

const clampIdx = (i: number, len: number) =>
  len <= 0 ? 0 : Num.clamp(i, { minimum: 0, maximum: len - 1 });
const nextView = (v: TuiView): TuiView => {
  if (v === "overview") return "witness";
  return v === "witness" ? "cache" : "overview";
};
const firstLine = (s: string, fb: string) =>
  O.getOrElse(A.head(A.filter(T.split("\n")(s), (l) => l !== "")), () => fb);
const clip = (s: string, max: number) =>
  s.length <= max ? s : `${T.slice(0, max - 1)(s)}…`;

export const formatDuration = (ms: number): string => {
  const safe = Math.max(0, Math.round(ms));
  return safe < 1000 ? `${safe}ms` : `${(safe / 1000).toFixed(1)}s`;
};

const hitBar = (c: typeof CacheInfo.Type, width = 8): string => {
  if (c.bypassed) return `${T.repeat(width)("░")} bypassed`;
  const total = c.hits + c.misses;
  if (total === 0) return `${T.repeat(width)("░")} n/a`;
  const ratio = c.hits / total;
  const filled = Num.clamp(Math.round(ratio * width), {
    minimum: 0,
    maximum: width,
  });
  return `${T.repeat(filled)("▓")}${T.repeat(width - filled)("░")} ${Math.round(ratio * 100)}%`;
};

const laneGlyph = (status: LaneStatus, frame: number): string => {
  if (status === "running") return SPINNER[frame % SPINNER.length] ?? "◐";
  if (status === "passed") return "◆";
  if (status === "failed") return "▲";
  return status === "idle" ? "◇" : "○";
};

const laneColor = (status: LaneStatus): string => {
  if (status === "passed") return THEME.ice;
  if (status === "failed") return THEME.fail;
  if (status === "running") return THEME.copper;
  return THEME.dim;
};

export const assuranceLedger = (snap: WatchSnapshot) => {
  const proven = A.filter(snap.lanes, (l) => l.status === "passed").length;
  const tested = snap.cache.hits + snap.cache.misses;
  const trustedTcb =
    snap.witnesses.length > 0
      ? snap.witnesses.length
      : A.filter(snap.lanes, (l) => l.status === "failed").length;
  const na = A.filter(
    snap.lanes,
    (l) => l.status === "skipped" || l.status === "idle"
  ).length;
  return { proven, tested, trustedTcb, na };
};

export const activeInspectorKind = (snap: WatchSnapshot): "witness" | "cache" =>
  snap.witnesses.length > 0 ? "witness" : "cache";

const verdictOf = (running: boolean, snap: WatchSnapshot) => {
  if (running) {
    return { label: "VERIFYING", bg: THEME.runBg, fg: THEME.copper };
  }
  if (snap.ok) {
    return { label: "◆ SEALED", bg: THEME.elevated, fg: THEME.ice };
  }
  return {
    label: `▲ DRIFT DETECTED (${snap.exitCode})`,
    bg: THEME.driftBg,
    fg: THEME.copper,
  };
};

const mkLane = (
  lane: LaneKind,
  label: string,
  status: LaneStatus,
  detail: string,
  exitCode = 0,
  durationMs = 0
): typeof Lane.Type => ({ lane, label, status, detail, exitCode, durationMs });

const markRun = (s: WatchSnapshot): WatchSnapshot => ({
  ...s,
  lanes: A.map(s.lanes, (l) =>
    l.status === "skipped"
      ? l
      : {
          ...l,
          status: "running" as const,
          detail: "running...",
          durationMs: 0,
        }
  ),
});

const norm = (s: WatchSnapshot): WatchSnapshot => {
  const hits = s.cache.bypassed ? 0 : Math.max(0, s.cache.hits);
  const misses = Math.max(0, s.cache.misses);
  const cache = {
    ...s.cache,
    hits,
    misses,
    entries: s.cache.bypassed
      ? A.map(s.cache.entries, (e) => ({ ...e, status: "bypassed" as const }))
      : s.cache.entries,
  };
  const lanes = A.map(s.lanes, (l) => ({
    ...l,
    durationMs: Math.max(0, l.durationMs),
  }));
  const ok =
    s.ok && !A.some(lanes, (l) => l.status === "failed") && s.exitCode === 0;
  let exitCode = 0;
  if (!ok) exitCode = s.exitCode === 0 ? 2 : s.exitCode;
  return { ...s, ok, exitCode, lanes, cache };
};

const udiff = (bLbl: string, aLbl: string, before: string, after: string) => {
  const lines = (s: string, p: string) => {
    const xs = A.filter(T.split("\n")(s), (l) => l !== "");
    return xs.length === 0 ? [`${p}none`] : A.map(xs, (l) => `${p}${l}`);
  };
  return A.join(
    [
      `--- ${bLbl}`,
      `+++ ${aLbl}`,
      "@@",
      ...lines(before, "-"),
      ...lines(after, "+"),
    ],
    "\n"
  );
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
}): WatchSnapshot => ({
  ok: true,
  mode: "advisory",
  lanes: [
    mkLane("lean4", "Lean 4", "idle", "awaiting run"),
    mkLane("z3", "Z3 SMT", "idle", "awaiting run"),
    mkLane("witness", "Witness", "idle", "awaiting run"),
    mkLane("quorum", "Quorum", "idle", "awaiting run"),
  ],
  witnesses: [],
  cache: inspectMerkleCache({
    cacheDir: i.cacheDir ?? path.join(i.cwd, DEFAULT_MERKLE_CACHE_DIR),
    receipts: [],
    bypassed: i.bypassed,
  }),
  exitCode: 0,
});

export const buildCheckSnapshot = (i: {
  readonly cwd: string;
  readonly cacheDir?: string | undefined;
  readonly report: Sh.CheckReport;
  readonly bypassed?: boolean | undefined;
  readonly durations?: ReadonlyMap<Sh.Tier, number> | undefined;
}): WatchSnapshot => {
  const byTier = new Map<Sh.Tier, Sh.TierOutcome>(
    A.map(i.report.tiers, (t) => [t.tier, t] as const)
  );
  const toLane = (tier: Sh.Tier, k: LaneKind, label: string) => {
    const h = byTier.get(tier);
    const ms = i.durations?.get(tier) ?? 0;
    if (h === undefined) return mkLane(k, label, "skipped", "not enabled");
    return mkLane(
      k,
      label,
      h.ok ? "passed" : "failed",
      firstLine(h.summary, h.ok ? "sealed" : "drift"),
      h.exitCode,
      ms
    );
  };
  const vr = byTier.get("verifier")?.report;
  const receipts: ReadonlyArray<C.VerificationReceipt> =
    vr === undefined ? [] : R.getOrElse(decRecs(vr), () => []);
  const witnesses: Array<typeof Witness.Type> = [
    ...A.filterMap(i.report.tiers, (t) =>
      t.ok
        ? R.fail(undefined)
        : R.succeed({
            title: `${t.tier} failure (exit ${t.exitCode})`,
            source: t.tier,
            verdict: "DRIFT",
            diff: udiff(
              `expected/${t.tier}`,
              `observed/${t.tier}`,
              "PASS (exit 0)",
              t.summary === "" ? `FAIL (exit ${t.exitCode})` : t.summary
            ),
          })
    ),
    ...A.filterMap(i.report.checks ?? [], (c) =>
      c.ok
        ? R.fail(undefined)
        : R.succeed({
            title: `${c.kind} (${c.id}) failure (exit ${c.exitCode})`,
            source: c.kind,
            verdict: "DRIFT",
            diff: udiff(
              `expected/${c.kind}/${c.id}`,
              `observed/${c.kind}/${c.id}`,
              "PASS (exit 0)",
              c.summary === "" ? `FAIL (exit ${c.exitCode})` : c.summary
            ),
          })
    ),
    ...A.flatMap(receipts, (r) =>
      A.filterMap(r.claims, (c) =>
        c.status === "proven"
          ? R.fail(undefined)
          : R.succeed({
              title: `${r.moduleName}.${c.name} (${c.status})`,
              source: r.backend,
              verdict: c.status,
              diff: udiff(
                `spec/${c.name}`,
                `kernel/${c.name}`,
                "status: proven",
                `status: ${c.status}`
              ),
            })
      )
    ),
  ];
  return norm({
    ok: i.report.ok,
    mode: i.report.mode,
    lanes: [
      toLane("verifier", "lean4", "Lean 4"),
      toLane("formal", "z3", "Z3 SMT"),
      toLane("witness", "witness", "Witness"),
      toLane("realize", "quorum", "Quorum"),
    ],
    witnesses,
    cache: inspectMerkleCache({
      cacheDir: i.cacheDir ?? path.join(i.cwd, DEFAULT_MERKLE_CACHE_DIR),
      receipts,
      bypassed: i.bypassed,
    }),
    exitCode: i.report.ok ? 0 : 2,
  });
};

const decodeVocabulary = S.decodeUnknownSync(
  S.declare(
    (value): value is Pick<typeof OpenTui, "vocabulary"> =>
      Sh.isRec(value) &&
      Sh.isRec(value["vocabulary"]) &&
      value["vocabulary"]["name"] === "opentui" &&
      Runtime.functions(value["vocabulary"]["tags"])([
        "box",
        "scrollbox",
        "text",
        "span",
        "b",
      ]) &&
      Sh.isRec(value["vocabulary"]["tags"]) &&
      Runtime.functions(value["vocabulary"]["tags"]["select"])(["prop"]) &&
      Runtime.functions(value["vocabulary"]["tags"]["diff"])(["prop"]) &&
      S.is(S.Array(S.String))(value["vocabulary"]["textParents"])
  )
);
const decodeCommands = S.decodeUnknownSync(
  S.declare(
    (
      value
    ): value is Pick<typeof OpenTuiCommand, "quit" | "writeClipboardText"> =>
      Sh.isRec(value) &&
      typeof value["quit"] === "function" &&
      typeof value["writeClipboardText"] === "function"
  )
);
const decodeSubscriptions = S.decodeUnknownSync(
  S.declare(
    (value): value is Pick<typeof OpenTuiSubscription, "shortcuts"> =>
      Sh.isRec(value) && typeof value["shortcuts"] === "function"
  )
);
const terminalModule = (request: string) => {
  const { file } = Runtime.resolveRuntime("@effect/ui-opentui")(request);
  const loader = new Module(file);
  loader.filename = file;
  return loader;
};

const loadBindings = () => {
  const view = terminalModule("@effect/ui-opentui/OpenTui");
  const command = terminalModule("@effect/ui-opentui/OpenTuiCommand");
  const subscription = terminalModule("@effect/ui-opentui/OpenTuiSubscription");
  return {
    vocabulary: decodeVocabulary(
      typeof Bun === "undefined"
        ? view.require("@effect/ui-opentui/OpenTui")
        : require("@effect/ui-opentui/OpenTui")
    ).vocabulary,
    commands: decodeCommands(
      typeof Bun === "undefined"
        ? command.require("@effect/ui-opentui/OpenTuiCommand")
        : require("@effect/ui-opentui/OpenTuiCommand")
    ),
    subscriptions: decodeSubscriptions(
      typeof Bun === "undefined"
        ? subscription.require("@effect/ui-opentui/OpenTuiSubscription")
        : require("@effect/ui-opentui/OpenTuiSubscription")
    ),
  };
};
let terminal: ReturnType<typeof loadBindings> | undefined;
export const prepareTerminal = () => {
  try {
    const bindings = loadBindings();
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

export const ProofseamWatchTui = Component.withElements<OpenTui.Elements>({
  get name() {
    return vocabulary().name;
  },
  get tags() {
    return vocabulary().tags;
  },
  get textParents() {
    return vocabulary().textParents;
  },
})({
  name: "ProofseamWatchTui",
  props: S.Struct({
    cwd: S.String,
    watchEnabled: S.Boolean,
    autoRun: S.Boolean,
    initial: WatchSnapshot,
  }),
  model: S.Struct({
    view: TuiView,
    running: S.Boolean,
    queuedRerun: S.Boolean,
    watching: S.Boolean,
    diffView: S.Literals(["unified", "split"]),
    selectedWitness: S.Int,
    spinnerFrame: S.Int,
    elapsedMs: S.Int,
    lastError: S.Option(S.String),
    copyStatus: S.Option(CopyStatus),
    snapshot: WatchSnapshot,
  }),
  message: WatchMsg,
}).make({
  init: ($) => {
    const initSnap = norm($.props.initial);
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
      snapshot: $.props.autoRun ? markRun(initSnap) : initSnap,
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
            snapshot: markRun,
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
      const next = norm(snapshot);
      const selectedWitness = clampIdx(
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
            snapshot: markRun(next),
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
              norm({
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
    CycledView: ($) => $.evolve({ view: nextView }),
    SelectedWitness: ($, { index }) =>
      $.evolve({
        selectedWitness: clampIdx(index, $.model.snapshot.witnesses.length),
      }),
    MovedWitness: ($, { delta }) =>
      $.evolve({
        selectedWitness: clampIdx(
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
      const verdict = verdictOf(false, $.model.snapshot);
      return $.run(
        commands().writeClipboardText(
          $.model.snapshot.witnesses[$.model.selectedWitness]?.diff ??
            `proofseam ${verdict.label}`,
          ({ status }) => WatchMsg.CompletedCopy({ status })
        )
      );
    },
    CompletedCopy: ($, { status }) => $.evolve({ copyStatus: O.some(status) }),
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
        Stream.tick(Duration.millis(TICK_MS)).pipe(Stream.as(WatchMsg.Ticked()))
      ),
  ],
  head: ({ model }) => [
    Head.title(`proofseam ${verdictOf(model.running, model.snapshot).label}`),
  ],
  view: (h, model) => {
    const snap = model.snapshot;
    const verdict = verdictOf(model.running, snap);
    const hasDrift = activeInspectorKind(snap) === "witness";
    const active = snap.witnesses[model.selectedWitness];
    const ledger = assuranceLedger(snap);
    const bar = hitBar(snap.cache);
    const dim = (text: string) =>
      h.span(text).prop("fg", THEME.dim).prop("attributes", ATTR_DIM);
    const chip = (key: string, label: string) => [
      h.b(key).prop("fg", THEME.text),
      dim(` ${label}  `),
    ];
    const accentRail = (color: string, bg: string = THEME.surface) =>
      h.box
        .prop("backgroundColor", bg)
        .prop("border", ["left"])
        .prop("borderColor", color)
        .prop("flexDirection", "column")
        .prop("paddingLeft", 1)
        .prop("paddingRight", 1);
    const ledgerCard = () =>
      accentRail(hasDrift ? THEME.copper : THEME.ice)
        .prop("paddingTop", 1)
        .prop("paddingBottom", 1)
        .children(
          h.text(h.b("ASSURANCE LEDGER").prop("fg", THEME.text)),
          h.text(
            h.b(`◆ Proven      ${ledger.proven}`).prop("fg", THEME.ice),
            dim("  lanes")
          ),
          h.text(
            h.b(`● Tested      ${ledger.tested}`).prop("fg", THEME.pass),
            dim("  cached")
          ),
          h.text(
            h.b(`▲ Trusted TCB ${ledger.trustedTcb}`).prop("fg", THEME.copper),
            dim("  drift")
          ),
          h.text(
            h.span(`○ N/A         ${ledger.na}`).prop("fg", THEME.dim),
            dim("  idle")
          )
        );
    const witnessPane = (focused: boolean) =>
      accentRail(
        focused ? THEME.borderFocus : THEME.borderMuted,
        focused ? THEME.elevated : THEME.surface
      )
        .prop("flexGrow", 1)
        .prop("paddingTop", 1)
        .prop("paddingBottom", 1)
        .children(
          h.text(
            h.b(`WITNESSES (${snap.witnesses.length})`).prop("fg", THEME.text)
          ),
          snap.witnesses.length === 0
            ? h.text(
                h.span("◆ No drift witnesses.").prop("fg", THEME.ice),
                dim(`  cache ${bar}`)
              )
            : h.select
                .prop("flexGrow", 1)
                .prop("backgroundColor", THEME.surface)
                .prop("focusedBackgroundColor", THEME.elevated)
                .prop("textColor", THEME.text)
                .prop("descriptionColor", THEME.dim)
                .prop("selectedBackgroundColor", THEME.driftBg)
                .prop("selectedTextColor", THEME.copper)
                .prop("selectedDescriptionColor", THEME.text)
                .prop("showDescription", true)
                .prop("showSelectionIndicator", true)
                .options(
                  A.map(snap.witnesses, (w) => ({
                    name: clip(w.title, 34),
                    description: `${w.source} · ${w.verdict}`,
                  }))
                )
                .selectedIndex(model.selectedWitness)
                .focused(focused)
                .on("selectionChanged", ({ index }) =>
                  WatchMsg.SelectedWitness({ index })
                )
        );
    const cacheStage = () =>
      h.box
        .prop("border", true)
        .prop("borderStyle", "rounded")
        .prop("borderColor", THEME.border)
        .prop("backgroundColor", THEME.surface)
        .prop("flexDirection", "column")
        .prop("flexGrow", 1)
        .prop("padding", 1)
        .prop("gap", 1)
        .title("Quorum & Merkle Receipt Ledger")
        .prop("titleColor", THEME.ice)
        .children(
          h.text(
            h.b("◆ SEALED ").prop("fg", THEME.ice),
            h.span(bar).prop("fg", THEME.ice),
            dim(`  hits=${snap.cache.hits} misses=${snap.cache.misses}`)
          ),
          h.text(
            dim("dir "),
            h.span(snap.cache.cacheDir).prop("fg", THEME.dim)
          ),
          snap.cache.entries.length === 0
            ? h.text(dim("No receipt cache lookups recorded yet."))
            : h.scrollbox
                .prop("flexGrow", 1)
                .prop("backgroundColor", THEME.canvas)
                .children(
                  ...A.map(snap.cache.entries, (e) =>
                    h.text(
                      h
                        .b(`[${T.toUpperCase(e.status)}] `)
                        .prop(
                          "fg",
                          e.status === "hit" ? THEME.ice : THEME.copper
                        ),
                      h.span(e.target).prop("fg", THEME.text),
                      dim(`  ${T.slice(0, 24)(e.digest)}`)
                    )
                  )
                )
        );
    const diffStage = () =>
      h.box
        .prop("border", true)
        .prop("borderStyle", "rounded")
        .prop("borderColor", THEME.copper)
        .prop("backgroundColor", THEME.driftBg)
        .prop("flexDirection", "column")
        .prop("flexGrow", 1)
        .prop("padding", 1)
        .prop("gap", 1)
        .title(
          active === undefined
            ? "Counterexample Diff"
            : `▲ ${active.title} [${model.diffView}]`
        )
        .prop("titleColor", THEME.copper)
        .children(
          active === undefined
            ? h.text(dim("Select a witness to inspect its diff."))
            : h.text(
                h.b(active.verdict).prop("fg", THEME.copper),
                dim(`  source=${active.source}  view=${model.diffView} (v)`)
              ),
          active !== undefined &&
            h.diff
              .prop("diff", active.diff)
              .prop("view", model.diffView)
              .prop("showLineNumbers", true)
              .prop("fg", THEME.text)
              .prop("addedBg", THEME.diffAddBg)
              .prop("removedBg", THEME.diffDelBg)
              .prop("contextBg", THEME.diffCtxBg)
              .prop("addedSignColor", THEME.pass)
              .prop("removedSignColor", THEME.fail)
              .prop("addedLineNumberBg", THEME.diffNumAddBg)
              .prop("removedLineNumberBg", THEME.diffNumDelBg)
              .prop("flexGrow", 1)
        );
    const inspector = () => (hasDrift ? diffStage() : cacheStage());
    const pipeline = () =>
      h.box
        .prop("flexDirection", "row")
        .prop("gap", 1)
        .children(
          ...A.map(snap.lanes, (l) => {
            const color = laneColor(l.status);
            const bg = l.status === "failed" ? THEME.driftBg : THEME.surface;
            const dur =
              l.status === "running"
                ? formatDuration(model.elapsedMs)
                : formatDuration(l.durationMs);
            return accentRail(color, bg)
              .prop("flexGrow", 1)
              .children(
                h.text(
                  h
                    .b(`${laneGlyph(l.status, model.spinnerFrame)} ${l.label}`)
                    .prop("fg", color),
                  dim(`  ${dur}`)
                ),
                h.text(dim(clip(l.detail, 26)))
              );
          })
        );
    return h.box
      .prop("backgroundColor", THEME.canvas)
      .prop("flexDirection", "column")
      .prop("flexGrow", 1)
      .children(
        h.box
          .prop("backgroundColor", THEME.surface)
          .prop("border", ["bottom"])
          .prop("borderColor", THEME.border)
          .prop("flexDirection", "column")
          .prop("paddingLeft", 1)
          .prop("paddingRight", 1)
          .children(
            h.text(
              h.b("◈ proofseam").prop("fg", THEME.text),
              "  ",
              h
                .b(` ${verdict.label} `)
                .prop("fg", verdict.fg)
                .prop("bg", verdict.bg),
              dim(`  mode=${snap.mode}  cache `),
              h.span(bar).prop("fg", THEME.ice),
              "  ",
              h
                .span(model.watching ? "◉ watch" : "○ paused")
                .prop("fg", model.watching ? THEME.ice : THEME.dim),
              model.running ? dim(`  ${formatDuration(model.elapsedMs)}`) : "",
              O.isSome(model.copyStatus)
                ? dim(`  copy=${model.copyStatus.value}`)
                : ""
            ),
            O.isSome(model.lastError)
              ? h.text(
                  h.b("▲ error ").prop("fg", THEME.fail),
                  h.span(model.lastError.value).prop("fg", THEME.text)
                )
              : h.text(
                  ...A.flatMap(VIEWS, (v) => [
                    v === model.view
                      ? h.b(`[${VIEW_LABELS[v]}]`).prop("fg", THEME.ice)
                      : dim(` ${VIEW_LABELS[v]} `),
                    "  ",
                  ])
                )
          ),
        h.box
          .prop("flexDirection", "column")
          .prop("padding", 1)
          .prop("gap", 1)
          .prop("flexGrow", 1)
          .children(
            pipeline(),
            model.view === "overview" &&
              h.box
                .prop("flexDirection", "row")
                .prop("gap", 1)
                .prop("flexGrow", 1)
                .children(
                  h.box
                    .prop("width", "34%")
                    .prop("flexDirection", "column")
                    .prop("gap", 1)
                    .children(ledgerCard(), witnessPane(hasDrift)),
                  inspector()
                ),
            model.view === "witness" &&
              h.box
                .prop("flexDirection", "row")
                .prop("gap", 1)
                .prop("flexGrow", 1)
                .children(witnessPane(true).prop("width", "34%"), diffStage()),
            model.view === "cache" && cacheStage()
          ),
        h.box
          .prop("backgroundColor", THEME.canvas)
          .prop("border", ["top"])
          .prop("borderColor", THEME.border)
          .prop("paddingLeft", 1)
          .children(
            h.text(
              ...chip("r", "rerun"),
              ...chip("v", "diff"),
              ...chip("j/k", "select"),
              ...chip("1-3/Tab", "view"),
              ...chip("w", "watch"),
              ...chip("c", "copy"),
              ...chip("q", "quit")
            )
          )
      );
  },
});
