import * as fs from "node:fs";
import * as path from "node:path";

import * as OpenTui from "@effect/ui-opentui/OpenTui";
import * as OpenTuiCommand from "@effect/ui-opentui/OpenTuiCommand";
import * as OpenTuiSubscription from "@effect/ui-opentui/OpenTuiSubscription";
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
import * as Head from "effect/ui/Head";
import * as Subscription from "effect/ui/Subscription";
import * as UiSchema from "effect/ui/UiSchema";

import { DEFAULT_MERKLE_CACHE_DIR, MerkleReceiptCacheEntry } from "./cache.ts";
import type * as Sh from "./cli-shared.ts";

const TuiTab = S.Literals(["progress", "witness", "cache"]);
type TuiTab = typeof TuiTab.Type;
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
  },
  CompletedRun: { snapshot: WatchSnapshot },
  FailedRun: { message: S.String },
  SelectedTab: { tab: TuiTab },
  CycledTab: {},
  SelectedWitness: { index: S.Int },
  ToggledDiffView: {},
  ToggledWatch: {},
  RequestedCopy: {},
  CompletedCopy: { status: CopyStatus },
  RequestedQuit: {},
});
export type WatchMsg = typeof WatchMsg.Type;

export class RunVerification extends Command.Service<RunVerification>()(
  "@proofseam/cli/tui/RunVerification",
  {
    args: { cwd: S.String },
    success: WatchMsg,
  }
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

const TABS: ReadonlyArray<TuiTab> = ["progress", "witness", "cache"];
const TAB_OPTS = [
  {
    name: "1 Progress",
    description: "Lean 4 / Z3 / quorum",
    value: "progress",
  },
  { name: "2 Witness", description: "Counterexample diffs", value: "witness" },
  { name: "3 Cache", description: "Merkle hits", value: "cache" },
];
const BADGE: Record<LaneStatus, string> = {
  idle: "[IDLE]",
  running: "[RUN ]",
  passed: "[PASS]",
  failed: "[FAIL]",
  skipped: "[SKIP]",
};
const decCache = S.decodeUnknownResult(
  S.fromJsonString(MerkleReceiptCacheEntry)
);
const decRecs = S.decodeUnknownResult(S.Array(C.VerificationReceipt));
const clampIdx = (i: number, len: number) =>
  len <= 0 ? 0 : Num.clamp(i, { minimum: 0, maximum: len - 1 });
const nextTab = (t: TuiTab): TuiTab => {
  if (t === "progress") return "witness";
  return t === "witness" ? "cache" : "progress";
};
const firstLine = (s: string, fb: string) =>
  O.getOrElse(A.head(A.filter(T.split("\n")(s), (l) => l !== "")), () => fb);
const statusOf = (running: boolean, snap: WatchSnapshot) => {
  if (running) return "RUNNING";
  return snap.ok ? "PASS" : `FAIL (exit ${snap.exitCode})`;
};
const rateOf = (c: typeof CacheInfo.Type) => {
  if (c.bypassed) return "bypassed";
  const n = c.hits + c.misses;
  return n === 0 ? "n/a" : `${Math.round((c.hits / n) * 100)}%`;
};
const mkLane = (
  k: LaneKind,
  label: string,
  status: LaneStatus,
  detail: string,
  exitCode = 0
): typeof Lane.Type => ({ lane: k, label, status, detail, exitCode });
const markRun = (s: WatchSnapshot): WatchSnapshot => ({
  ...s,
  lanes: A.map(s.lanes, (l) =>
    l.status === "skipped"
      ? l
      : { ...l, status: "running" as const, detail: "running..." }
  ),
});
const norm = (s: WatchSnapshot): WatchSnapshot => {
  const cache = s.cache.bypassed
    ? {
        ...s.cache,
        hits: 0,
        entries: A.map(s.cache.entries, (e) => ({
          ...e,
          status: "bypassed" as const,
        })),
      }
    : s.cache;
  const ok =
    s.ok && !A.some(s.lanes, (l) => l.status === "failed") && s.exitCode === 0;
  let exitCode = 0;
  if (!ok) exitCode = s.exitCode === 0 ? 2 : s.exitCode;
  return { ...s, ok, exitCode, cache };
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
  if (fs.existsSync(i.cacheDir)) {
    for (const d of fs.readdirSync(i.cacheDir, { withFileTypes: true })) {
      if (!d.isFile() || !T.endsWith(".json")(d.name)) continue;
      const dec = decCache(
        fs.readFileSync(path.join(i.cacheDir, d.name), "utf8")
      );
      if (R.isSuccess(dec))
        bySpec.set(
          `${dec.success.receipt.moduleName}:${dec.success.receipt.specHash}`,
          dec.success.key.cacheKey
        );
    }
  }
  const entries: Array<typeof CacheItem.Type> = [];
  let hits = 0;
  let misses = 0;
  for (const r of i.receipts) {
    const key = bySpec.get(`${r.moduleName}:${r.specHash}`);
    if (bypassed)
      entries.push({
        target: r.moduleName,
        status: "bypassed",
        digest: r.specHash,
      });
    else if (key !== undefined) {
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
    mkLane("lean4", "Lean 4 Kernel", "idle", "awaiting run"),
    mkLane("z3", "Z3 / Formal", "idle", "awaiting run"),
    mkLane("witness", "Witness Scan", "idle", "awaiting run"),
    mkLane("quorum", "Quorum / Realize", "idle", "awaiting run"),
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
}): WatchSnapshot => {
  const byTier = new Map<Sh.Tier, Sh.TierOutcome>(
    A.map(i.report.tiers, (t) => [t.tier, t] as const)
  );
  const toLane = (tier: Sh.Tier, k: LaneKind, label: string) => {
    const h = byTier.get(tier);
    return h === undefined
      ? mkLane(k, label, "skipped", "not enabled")
      : mkLane(
          k,
          label,
          h.ok ? "passed" : "failed",
          firstLine(h.summary, h.ok ? "ok" : "failed"),
          h.exitCode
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
            verdict: "FAIL",
            diff: udiff(
              `expected/${t.tier}`,
              `observed/${t.tier}`,
              "PASS (exit 0)",
              t.summary === "" ? `FAIL (exit ${t.exitCode})` : t.summary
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
      toLane("verifier", "lean4", "Lean 4 Kernel"),
      toLane("formal", "z3", "Z3 / Formal"),
      toLane("witness", "witness", "Witness Scan"),
      toLane("realize", "quorum", "Quorum / Realize"),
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

export const ProofseamWatchTui = OpenTui.component({
  name: "ProofseamWatchTui",
  props: S.Struct({
    cwd: S.String,
    watchEnabled: S.Boolean,
    autoRun: S.Boolean,
    initial: WatchSnapshot,
  }),
  model: S.Struct({
    tab: TuiTab,
    running: S.Boolean,
    queuedRerun: S.Boolean,
    watching: S.Boolean,
    diffView: S.Literals(["unified", "split"]),
    selectedWitness: S.Int,
    lastError: S.Option(S.String),
    copyStatus: S.Option(CopyStatus),
    snapshot: WatchSnapshot,
  }),
  message: WatchMsg,
}).make({
  init: ($) => {
    const initSnap = norm($.props.initial);
    const base = {
      tab: "progress" as const,
      running: $.props.autoRun,
      queuedRerun: false,
      watching: $.props.watchEnabled,
      diffView: "unified" as const,
      selectedWitness: 0,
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
            lastError: O.none<string>(),
            snapshot: markRun,
          }).run(RunVerification.make({ cwd: $.props.cwd })),
    LaneUpdated: ($, { lane: k, status, detail, exitCode }) =>
      $.model.running
        ? $.evolve({
            snapshot: (s) => ({
              ...s,
              lanes: A.map(s.lanes, (l) =>
                l.lane === k ? { ...l, status, detail, exitCode } : l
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
            lastError: O.none<string>(),
            selectedWitness,
            snapshot: markRun(next),
          }).run(RunVerification.make({ cwd: $.props.cwd }))
        : $.evolve({
            running: false,
            queuedRerun: false,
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
            lastError: O.some(message),
          }).run(RunVerification.make({ cwd: $.props.cwd }))
        : $.evolve({
            running: false,
            queuedRerun: false,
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
    SelectedTab: ($, { tab }) => $.evolve({ tab }),
    CycledTab: ($) => $.evolve({ tab: nextTab }),
    SelectedWitness: ($, { index }) =>
      $.evolve({
        selectedWitness: clampIdx(index, $.model.snapshot.witnesses.length),
      }),
    ToggledDiffView: ($) =>
      $.evolve({ diffView: (v) => (v === "unified" ? "split" : "unified") }),
    ToggledWatch: ($) => $.evolve({ watching: (w) => !w }),
    RequestedCopy: ($) =>
      $.run(
        OpenTuiCommand.writeClipboardText(
          $.model.snapshot.witnesses[$.model.selectedWitness]?.diff ??
            `proofseam ${statusOf(false, $.model.snapshot)}`,
          ({ status }) => WatchMsg.CompletedCopy({ status })
        )
      ),
    CompletedCopy: ($, { status }) => $.evolve({ copyStatus: O.some(status) }),
    RequestedQuit: ($) => $.run(OpenTuiCommand.quit()),
  },
  subscriptions: ({ model }) => [
    OpenTuiSubscription.shortcuts([
      { key: "q", message: WatchMsg.RequestedQuit() },
      { key: "escape", message: WatchMsg.RequestedQuit() },
      { key: "r", message: WatchMsg.RequestedRun() },
      { key: "1", message: WatchMsg.SelectedTab({ tab: "progress" }) },
      { key: "2", message: WatchMsg.SelectedTab({ tab: "witness" }) },
      { key: "3", message: WatchMsg.SelectedTab({ tab: "cache" }) },
      { key: "tab", message: WatchMsg.CycledTab(), whileTyping: true },
      { key: "v", message: WatchMsg.ToggledDiffView() },
      { key: "w", message: WatchMsg.ToggledWatch() },
      { key: "c", message: WatchMsg.RequestedCopy() },
    ]),
    (model.watching || model.running) &&
      Subscription.make("watch-events", Stream.unwrap(WatchEvents)),
  ],
  head: ({ model }) => [
    Head.title(`proofseam ${statusOf(model.running, model.snapshot)}`),
  ],
  view: (h, model) => {
    const snap = model.snapshot;
    const rate = rateOf(snap.cache);
    const active = snap.witnesses[model.selectedWitness];
    const panel = () =>
      h.box
        .prop("border", true)
        .prop("flexDirection", "column")
        .prop("padding", 1)
        .prop("flexGrow", 1);
    return h.box
      .prop("flexDirection", "column")
      .prop("padding", 1)
      .prop("gap", 1)
      .prop("flexGrow", 1)
      .children(
        h.box
          .prop("border", true)
          .prop("padding", 1)
          .prop("flexDirection", "column")
          .title("Proofseam Watch TUI")
          .children(
            h.text(
              h.b(statusOf(model.running, snap)),
              `  mode=${snap.mode}  watch=${model.watching ? "on" : "off"}  cache=${rate}`,
              O.isSome(model.copyStatus)
                ? `  copy=${model.copyStatus.value}`
                : ""
            ),
            O.isSome(model.lastError) &&
              h.text(`error: ${model.lastError.value}`)
          ),
        h.tabSelect
          .prop("height", 2)
          .options(TAB_OPTS)
          .selectedIndex(Math.max(0, TABS.indexOf(model.tab)))
          .focused(model.tab !== "witness")
          .on("selectionChanged", ({ index }) =>
            WatchMsg.SelectedTab({ tab: TABS[index] ?? "progress" })
          ),
        model.tab === "progress" &&
          panel()
            .title("Lean 4 / Z3 / Witness / Quorum")
            .children(
              ...A.map(snap.lanes, (l) =>
                h.text(
                  h.b(BADGE[l.status]),
                  ` ${l.label}: ${l.detail} (exit ${l.exitCode})`
                )
              )
            ),
        model.tab === "witness" &&
          h.box
            .prop("flexDirection", "row")
            .prop("gap", 1)
            .prop("flexGrow", 1)
            .children(
              panel()
                .prop("flexGrow", 0)
                .prop("width", "35%")
                .title(`Witnesses (${snap.witnesses.length})`)
                .children(
                  snap.witnesses.length === 0
                    ? h.text("No counterexample witnesses.")
                    : h.select
                        .prop("flexGrow", 1)
                        .options(
                          A.map(snap.witnesses, (w) => ({
                            name: w.title,
                            description: `${w.source} ${w.verdict}`,
                          }))
                        )
                        .selectedIndex(model.selectedWitness)
                        .focused(true)
                        .on("selectionChanged", ({ index }) =>
                          WatchMsg.SelectedWitness({ index })
                        )
                ),
              panel()
                .title(
                  active === undefined
                    ? "Diff Explorer"
                    : `${active.title} [${model.diffView}]`
                )
                .children(
                  active === undefined
                    ? h.text("Select a witness to inspect its diff.")
                    : h.diff
                        .prop("diff", active.diff)
                        .prop("view", model.diffView)
                        .prop("showLineNumbers", true)
                        .prop("flexGrow", 1)
                )
            ),
        model.tab === "cache" &&
          panel()
            .title("Merkle Receipt Cache")
            .children(
              h.text(
                h.b("dir: "),
                snap.cache.cacheDir,
                `  hits=${snap.cache.hits}  misses=${snap.cache.misses}  rate=${rate}`
              ),
              snap.cache.entries.length === 0
                ? h.text("No receipt cache lookups recorded yet.")
                : h.scrollbox
                    .prop("flexGrow", 1)
                    .children(
                      ...A.map(snap.cache.entries, (e) =>
                        h.text(
                          h.b(`[${T.toUpperCase(e.status)}] `),
                          `${e.target}  ${T.slice(0, 24)(e.digest)}`
                        )
                      )
                    )
            ),
        h.text(
          h.b("1-3/Tab"),
          " views  ",
          h.b("r"),
          " rerun  ",
          h.b("v"),
          " diff  ",
          h.b("w"),
          " watch  ",
          h.b("c"),
          " copy  ",
          h.b("q"),
          " quit"
        )
      );
  },
});
