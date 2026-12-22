import * as Arr from "effect/Array";
import * as Str from "effect/String";
import type { Html } from "effect/ui/html";
import type * as View from "effect/ui/View";

import { copyButton } from "./chrome.ts";
import {
  badge,
  button,
  choice,
  fileTab,
  insetRing,
  mono,
  toolbar,
  transcript,
} from "./ui.ts";

export interface Verdict {
  readonly verdict: string;
  readonly exit: number;
  readonly blocking: boolean;
}

export interface Comparison extends Verdict {
  readonly id: string;
  readonly original: string;
  readonly revised: string;
  readonly base: string;
  readonly head: string;
  readonly detail: string;
}

const shell =
  "w-full overflow-hidden rounded-panel border border-line bg-surface-sunken font-plex shadow-raised";
const stack = "grid grid-cols-1 *:col-start-1 *:row-start-1";
const panel = "group/panel invisible data-active:visible";
const outcome = ({ verdict, exit }: Verdict) => `${verdict} · exit ${exit}`;
const tone = ({ blocking }: Verdict) =>
  blocking ? "text-revised" : "text-pass";

export interface VerdictOptions<M> {
  readonly h: Html.H<M>;
  readonly item: Verdict;
}

export const verdictBadge = <M>({ h, item }: VerdictOptions<M>) =>
  h.span.class(`${badge} gap-1.5 ${tone(item)}`).children(
    h.svg
      .attr("width", "12")
      .attr("height", "12")
      .attr("fill", "none")
      .attr("stroke", "currentColor")
      .attr("stroke-width", "1.6")
      .attr("aria-hidden", "true")
      .children(
        h.path.attr(
          "d",
          item.blocking
            ? "M11 6A5 5 0 1 1 1 6a5 5 0 0 1 10 0M2.5 9.5l7-7"
            : "m1.5 6.5 3 3 6-7"
        )
      ),
    outcome(item)
  );

export interface TerminalOptions<M> {
  readonly h: Html.H<M>;
  readonly action?: View.Input<M>;
  readonly body: View.Input<M>;
  readonly status: View.Input<M>;
  readonly hint?: string;
}

export const terminalFrame = <M>({
  h,
  action,
  body,
  status,
  hint,
}: TerminalOptions<M>) =>
  h.div
    .class(`${shell} text-label leading-[1.65] max-phone:text-note`)
    .children(
      h.div
        .class(`${toolbar} text-note`)
        .children(
          h.div
            .class("flex items-center gap-2.5")
            .children(
              h.svg
                .attr("width", "18")
                .attr("height", "16")
                .attr("viewBox", "0 0 18 16")
                .attr("fill", "none")
                .attr("stroke", "currentColor")
                .attr("aria-hidden", "true")
                .children(
                  h.rect
                    .attr("x", "1")
                    .attr("y", "1")
                    .attr("rx", "2")
                    .attr("width", "16")
                    .attr("height", "14"),
                  h.path.attr("d", "m4 5 3 3-3 3m5 0h4")
                ),
              "~/proofseam"
            ),
          action
        ),
      body,
      h.div
        .class(`${toolbar} text-note`)
        .children(
          status,
          hint === undefined
            ? null
            : h.span.class("max-phone:hidden").children(hint)
        )
    );

export interface TranscriptOptions<M> {
  readonly h: Html.H<M>;
  readonly item: Comparison;
  readonly command: string;
}

export const terminalTranscript = <M>({
  h,
  command,
  item,
}: TranscriptOptions<M>) =>
  h.div
    .class("px-4.5 py-4.5 whitespace-pre-wrap wrap-anywhere max-phone:p-3")
    .children(
      h.p
        .class(transcript.command)
        .children(
          "❯",
          ...Arr.map(Str.split(command, " "), (word) => [
            " ",
            h.span.class("whitespace-nowrap").children(word),
          ])
        ),
      h.p
        .class(item.blocking ? transcript.blocked : transcript.allowed)
        .children(outcome(item)),
      h.p
        .class(transcript.note)
        .children(`rule   ${item.original}  ⟶  ${item.revised}\n${item.detail}`)
    );

const codeLines = <M>(
  h: Html.H<M>,
  text: string,
  other: string,
  wash: string
) => {
  const against = Str.split(other, "\n");
  const lines = Str.split(Str.trimEnd(text), "\n");
  return Arr.map(lines, (line, i) =>
    h.span
      .class(
        line === against[i]
          ? "block px-4.5 max-phone:px-3"
          : `relative block px-4.5 before:absolute before:left-1.5 max-phone:px-3 max-phone:before:left-1 ${wash}`
      )
      .children(i === lines.length - 1 ? line : `${line}\n`)
  );
};

export interface CodeOptions<M> {
  readonly h: Html.H<M>;
  readonly item: Comparison;
  readonly language: string;
}

export const codeFrame = <M>({ h, item, language }: CodeOptions<M>) => {
  const files = [
    [
      "base",
      item.base,
      item.head,
      "bg-original-wash text-original before:content-['−']",
    ],
    [
      "head",
      item.head,
      item.base,
      "bg-revised-wash text-revised before:content-['+']",
    ],
  ] as const;
  const id = `code-${item.id}`;
  return h.div
    .attr("id", id)
    .attr("data-code", "")
    .class(shell)
    .children(
      h.div.class(`${toolbar} text-note`).children(
        h.div
          .attr("data-select", "")
          .attr("role", "group")
          .attr("aria-label", `${item.original} to ${item.revised}`)
          .class("flex gap-5.5")
          .children(
            ...Arr.map(files, ([name]) =>
              h.button
                .attr("type", "button")
                .class(
                  `${fileTab} ${name === "base" ? "before:bg-original" : "before:bg-revised"}`
                )
                .attr("aria-pressed", name === "head" ? "true" : "false")
                .attr("aria-controls", `${id}-${name}`)
                .children(`${name}.lean`)
            )
          ),
        ...copyButton({
          h,
          id: `${id}-copy`,
          idle: "Copy",
          done: "Copied",
          className: `${button} [&>span]:justify-items-end data-copied:text-pass`,
        })
      ),
      h.div.class(stack).children(
        ...Arr.map(files, ([name, text, other, wash]) => {
          const pre = h.pre
            .attr("id", `${id}-${name}`)
            .attr("role", "region")
            .attr("aria-label", `${name}.lean`)
            .attr("tabindex", "0")
            .class(
              `${panel} ${insetRing} overflow-x-auto py-4 text-code leading-[1.9] [&>span]:min-w-fit`
            );
          return (name === "head" ? pre.attr("data-active", "") : pre).children(
            ...codeLines(h, text, other, wash)
          );
        })
      ),
      h.div
        .class(`${toolbar} flex-wrap gap-x-4 gap-y-2 text-note`)
        .children(
          verdictBadge({ h, item }),
          h.span.class(badge).children(language)
        )
    );
};

export interface Edit extends Verdict {
  readonly file: string;
  readonly language: string;
  readonly base: string;
  readonly head: string;
}

export interface DiffOptions<M> {
  readonly h: Html.H<M>;
  readonly item: Edit;
}

export const diffFrame = <M>({ h, item }: DiffOptions<M>) => {
  const before = Str.split(Str.trimEnd(item.base), "\n");
  const after = Str.split(Str.trimEnd(item.head), "\n");
  const row = (mark: string, line: string, className: string) =>
    h.span
      .class(`grid grid-cols-[1.75rem_1fr] px-4.5 max-phone:px-3 ${className}`)
      .children(h.span.children(mark), h.span.children(`${line}\n`));
  return h.div.class(shell).children(
    h.div
      .class(`${toolbar} text-note`)
      .children(item.file, h.span.class(badge).children(item.language)),
    h.pre
      .attr("role", "region")
      .attr("aria-label", `Changes to ${item.file}`)
      .attr("tabindex", "0")
      .class(
        `${insetRing} overflow-x-auto py-4 text-code leading-[1.9] [&>span]:min-w-fit`
      )
      .children(
        ...Arr.flatMap(before, (line, i) =>
          line === after[i]
            ? [row(" ", line, "")]
            : [
                row("−", line, "bg-original-wash text-original"),
                row("+", after[i], "bg-revised-wash text-revised"),
              ]
        )
      ),
    h.div.class(`${toolbar} text-note`).children(verdictBadge({ h, item }))
  );
};

const statement = <M>(
  h: Html.H<M>,
  file: string,
  text: string,
  className: string
) =>
  h.p
    .class(`grid gap-0.75 ${className}`)
    .children(
      h.span.class(`${mono} text-note text-ink-muted`).children(file),
      h.span.class("text-statement tracking-label").children(text)
    );

const seamMark = <M>(h: Html.H<M>, item: Comparison) =>
  h.span
    .class(
      `absolute top-1/2 left-1/2 grid size-13 -translate-1/2 place-items-center rounded-full border border-current bg-surface-sunken ${tone(item)}`
    )
    .attr("aria-hidden", "true")
    .children(
      h.svg
        .attr("width", "28")
        .attr("height", "14")
        .attr("fill", "none")
        .attr("stroke", "currentColor")
        .attr("stroke-width", "1.7")
        .children(h.path.attr("d", "M7 1 1 7l6 6M1 7h26")),
      item.blocking
        ? h.span.class(
            "absolute left-4.5 h-0.5 w-6.5 origin-center -rotate-60 scale-x-0 bg-current transition-compositor duration-state group-data-active/panel:scale-x-100"
          )
        : null
    );

export interface LedgerOptions<M> {
  readonly h: Html.H<M>;
  readonly id: string;
  readonly label: string;
  readonly items: readonly Comparison[];
  readonly selected: number;
}

export const proofLedger = <M>({
  h,
  id,
  label,
  items,
  selected,
}: LedgerOptions<M>) =>
  h.div
    .class("w-full rounded-frame bg-surface-raised p-nest shadow-raised")
    .children(
      h.div.class("rounded-panel bg-surface-sunken p-nest").children(
        h.div
          .class(stack)
          .attr("aria-live", "polite")
          .children(
            ...Arr.map(items, (item, i) => {
              const card = h.div.attr("id", `${id}-${item.id}`).class(panel);
              return (
                i === selected ? card.attr("data-active", "") : card
              ).children(
                h.div
                  .class(
                    "relative grid grid-cols-2 py-9 font-plex before:absolute before:inset-y-0 before:left-1/2 before:w-px before:bg-beam max-phone:py-7"
                  )
                  .children(
                    statement(
                      h,
                      "base.lean",
                      item.original,
                      "pr-12 text-right text-original max-phone:pr-8"
                    ),
                    statement(
                      h,
                      "head.lean",
                      item.revised,
                      "pl-12 text-revised max-phone:pl-8"
                    ),
                    seamMark(h, item)
                  ),
                h.div
                  .class(
                    "flex flex-wrap items-center justify-between gap-x-5 gap-y-2 px-3 pt-3 pb-5 text-ui"
                  )
                  .children(
                    h.p.children(
                      item.blocking
                        ? "The gate blocks this change."
                        : "The gate allows this change.",
                      h.span
                        .class("block pt-1 text-label text-ink-muted")
                        .children(
                          item.blocking
                            ? "Head no longer implies base."
                            : "Head still implies base."
                        )
                    ),
                    verdictBadge({ h, item })
                  )
              );
            })
          ),
        h.p
          .class("px-3 pb-2 text-ui text-ink-muted")
          .attr("aria-hidden", "true")
          .children(label),
        h.div
          .attr("data-select", "")
          .attr("role", "group")
          .attr("aria-label", label)
          .class("grid grid-cols-3 gap-2")
          .children(
            ...Arr.map(items, (item, i) =>
              h.button
                .attr("type", "button")
                .class(choice)
                .attr("aria-pressed", i === selected ? "true" : "false")
                .attr("aria-controls", `${id}-${item.id}`)
                .children(item.revised)
            )
          )
      )
    );
