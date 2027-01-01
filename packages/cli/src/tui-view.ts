import type * as OpenTui from "@effect/ui-opentui/OpenTui";
import * as A from "effect/Array";
import * as O from "effect/Option";
import * as T from "effect/String";
import * as Component from "effect/ui/Component";

import {
  activeInspectorKind,
  assuranceLedger,
  ATTR_DIM,
  THEME,
  TuiModel,
  tuiModelOps,
  TuiProps,
  VIEW_LABELS,
  VIEWS,
  WatchMsg,
} from "./tui-model.ts";

const defineWatchSpec = (
  elements: Parameters<typeof Component.withElements<OpenTui.Elements>>[0]
) =>
  Component.withElements<OpenTui.Elements>(elements)({
    name: "ProofseamWatchTui",
    props: TuiProps,
    model: TuiModel,
    message: WatchMsg,
  });

type WatchViewFn = Parameters<
  ReturnType<typeof defineWatchSpec>["make"]
>[0]["view"];
type WatchViewH = Parameters<WatchViewFn>[0];

const makeWatchView =
  (formatDuration: (ms: number) => string) =>
  (h: WatchViewH, model: typeof TuiModel.Type) => {
    const snap = model.snapshot;
    const verdict = tuiModelOps.verdictOf(model.running, snap);
    const hasDrift = activeInspectorKind(snap) === "witness";
    const active = snap.witnesses[model.selectedWitness];
    const ledger = assuranceLedger(snap);
    const bar = tuiModelOps.hitBar(snap.cache);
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
                    name: tuiModelOps.clip(w.title, 34),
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
            const color = tuiModelOps.laneColor(l.status);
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
                    .b(
                      `${tuiModelOps.laneGlyph(l.status, model.spinnerFrame)} ${l.label}`
                    )
                    .prop("fg", color),
                  dim(`  ${dur}`)
                ),
                h.text(dim(tuiModelOps.clip(l.detail, 26)))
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
  };

export const tuiViewOps = {
  defineWatchSpec,
  makeWatchView,
};
