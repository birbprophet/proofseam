import * as path from "node:path";

import type * as OpenTui from "@effect/ui-opentui/OpenTui";
import type * as OpenTuiCommand from "@effect/ui-opentui/OpenTuiCommand";
import type * as OpenTuiSubscription from "@effect/ui-opentui/OpenTuiSubscription";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Context from "effect/Context";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as T from "effect/String";
import * as Command from "effect/ui/Command";
import * as UiSchema from "effect/ui/UiSchema";

import { DEFAULT_MERKLE_CACHE_DIR } from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

export const THEME = {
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

export const ATTR_DIM = 2;
export const TICK_MS = 120;
export const SPINNER = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];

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
export const CacheItem = S.Struct({
  target: S.String,
  status: S.Literals(["hit", "miss", "bypassed"]),
  digest: S.String,
});
export const CacheInfo = S.Struct({
  cacheDir: S.String,
  hits: S.Int,
  misses: S.Int,
  bypassed: S.Boolean,
  entries: S.Array(CacheItem),
});
export const CopyStatus = S.Literals([
  "written",
  "sent",
  "unsupported",
  "failed",
]);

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

export const TuiProps = S.Struct({
  cwd: S.String,
  watchEnabled: S.Boolean,
  autoRun: S.Boolean,
  initial: WatchSnapshot,
});

export const TuiModel = S.Struct({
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
});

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

export const VIEWS: ReadonlyArray<TuiView> = ["overview", "witness", "cache"];
export const VIEW_LABELS: Record<TuiView, string> = {
  overview: "1 overview",
  witness: "2 witness",
  cache: "3 cache",
};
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

type CacheInspector = (i: {
  readonly cacheDir: string;
  readonly receipts: ReadonlyArray<C.VerificationReceipt>;
  readonly bypassed?: boolean | undefined;
}) => typeof CacheInfo.Type;

const buildEmptySnapshot = (
  i: {
    readonly cwd: string;
    readonly cacheDir?: string | undefined;
    readonly bypassed?: boolean | undefined;
  },
  inspectCache: CacheInspector
): WatchSnapshot => ({
  ok: true,
  mode: "advisory",
  lanes: [
    mkLane("lean4", "Lean 4", "idle", "awaiting run"),
    mkLane("z3", "Z3 SMT", "idle", "awaiting run"),
    mkLane("witness", "Witness", "idle", "awaiting run"),
    mkLane("quorum", "Quorum", "idle", "awaiting run"),
  ],
  witnesses: [],
  cache: inspectCache({
    cacheDir: i.cacheDir ?? path.join(i.cwd, DEFAULT_MERKLE_CACHE_DIR),
    receipts: [],
    bypassed: i.bypassed,
  }),
  exitCode: 0,
});

const buildSnapshotFromReport = (
  i: {
    readonly cwd: string;
    readonly cacheDir?: string | undefined;
    readonly report: Sh.CheckReport;
    readonly bypassed?: boolean | undefined;
    readonly durations?: ReadonlyMap<Sh.Tier, number> | undefined;
  },
  inspectCache: CacheInspector
): WatchSnapshot => {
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
    cache: inspectCache({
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

export const tuiModelOps = {
  buildEmptySnapshot,
  buildSnapshotFromReport,
  clampIdx,
  clip,
  decodeCommands,
  decodeSubscriptions,
  decodeVocabulary,
  hitBar,
  laneColor,
  laneGlyph,
  markRun,
  nextView,
  norm,
  verdictOf,
};
