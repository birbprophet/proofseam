import * as Arr from "effect/Array";
import type { Html } from "effect/ui/html";

import {
  block,
  brandShared,
  COMMAND,
  comparison,
  control,
  section,
  toggle,
} from "./brand-shared.ts";
import { copyButton, siteFooter, siteHeader } from "./chrome.ts";
import {
  codeFrame,
  proofLedger,
  terminalFrame,
  terminalTranscript,
  verdictBadge,
} from "./frames.ts";
import { groups, labels } from "./lab.ts";
import { token } from "./theme.ts";
import {
  button,
  choice,
  copyText,
  disclosure,
  entry,
  mono,
  primary,
  secondary,
  summary,
  swap,
  tab,
} from "./ui.ts";

const { opening } = brandShared;

export const controlsSection = (h: Html.H<never>) =>
  h.section
    .class(
      `${section} has-[#targets:checked]:[&_.hit]:after:outline has-[#targets:checked]:[&_.hit]:after:outline-dashed has-[#targets:checked]:[&_.hit]:after:outline-original`
    )
    .children(
      opening(
        h,
        "Controls hold their place.",
        `Every control answers a touch across at least ${token("spacing-hit")} each way, even when it is drawn smaller. Copying, selecting and focusing never move what sits next to them.`
      ),
      h.div
        .class(`${block} border-t border-line py-4`)
        .children(
          h.label
            .class(`${toggle} flex w-fit min-h-hit items-center gap-3 text-ui`)
            .children(
              h.input
                .attr("id", "targets")
                .class("size-4.5 accent-original outline-none")
                .attr("type", "checkbox"),
              "Outline the touch areas"
            )
        ),
      control(
        h,
        "Button",
        "One primary action to a view",
        h.a
          .class(`${primary} h-12 px-6`)
          .attr("href", "/#check")
          .children("Replay this verdict"),
        h.button
          .attr("type", "button")
          .class(`${secondary} h-10 px-4 text-ui`)
          .children("Download recording"),
        h.button
          .attr("type", "button")
          .class(`${button} text-ui`)
          .children("Clear"),
        h.button
          .attr("type", "button")
          .class(`${secondary} h-10 px-4 text-ui`)
          .attr("disabled", "")
          .children("Unavailable")
      ),
      control(
        h,
        "Copy",
        "The longest label sets the width",
        ...copyButton({
          h,
          id: "copy",
          idle: "Copy command",
          done: "Copied",
          className: `${primary} h-12 px-6 data-copied:bg-pass`,
        }),
        h.code
          .class(`${mono} min-w-0 text-label wrap-anywhere`)
          .children(COMMAND)
      ),
      control(
        h,
        "Tab",
        "Arrow keys move the selection",
        h.div
          .attr("id", "tabs")
          .attr("data-select", "")
          .attr("role", "group")
          .attr("aria-label", "Example")
          .class("flex gap-9 border-b border-line max-phone:gap-4")
          .children(
            ...Arr.map(["Implication", "Bounds", "Progress"], (label, i) =>
              h.button
                .attr("type", "button")
                .class(tab)
                .attr("aria-pressed", i === 0 ? "true" : "false")
                .children(label)
            )
          )
      ),
      control(
        h,
        "Choice",
        "Orange marks the revision in play",
        h.div
          .attr("data-select", "")
          .attr("role", "group")
          .attr("aria-label", "Head statement")
          .class("grid w-full max-w-120 grid-cols-3 gap-2")
          .children(
            ...Arr.map(groups[0], (key, i) =>
              h.button
                .attr("type", "button")
                .class(choice)
                .attr("aria-pressed", i === 1 ? "true" : "false")
                .children(labels[key])
            )
          )
      ),
      control(
        h,
        "Field",
        "The hint keeps its line when it changes",
        h.div
          .class("w-full max-w-120")
          .children(
            h.label
              .class("mb-2 block text-ui")
              .attr("for", "command")
              .children("Replay command"),
            h.input
              .attr("id", "command")
              .class(
                `${entry} peer block w-full rounded-control border border-line-control bg-surface-sunken px-3 font-plex user-invalid:border-revised`
              )
              .attr("type", "text")
              .attr("pattern", "run|json|help")
              .attr("placeholder", "run")
              .attr("autocomplete", "off")
              .attr("autocapitalize", "off")
              .attr("spellcheck", "false")
              .attr("aria-describedby", "command-hint"),
            h.p
              .attr("id", "command-hint")
              .class(
                `${swap} mt-2 text-label text-ink-muted peer-user-invalid:text-revised peer-user-invalid:*:first:invisible peer-user-invalid:*:last:visible`
              )
              .children(
                h.span.children("Type run, json or help."),
                h.span
                  .class("invisible")
                  .children("Unknown command. Type run, json or help.")
              )
          )
      ),
      control(
        h,
        "Badge",
        "Verdicts as the CLI prints them",
        verdictBadge({ h, item: comparison("onlyif") }),
        verdictBadge({ h, item: comparison("base") })
      ),
      control(
        h,
        "Disclosure",
        "Opens below its own line",
        h.details
          .class(`${disclosure} w-full max-w-120`)
          .children(
            h.summary.class(`${summary} text-body`).children("Limits"),
            h.p
              .class(`${copyText} pb-5 text-ui`)
              .children(
                "One kernel replay does not satisfy a policy that asks for several kernels."
              )
          )
      ),
      control(
        h,
        "Dialog",
        "Escape or a click outside closes it",
        h.button
          .attr("type", "button")
          .class(`${secondary} h-12 px-6`)
          .attr("command", "show-modal")
          .attr("commandfor", "copy-dialog")
          .attr("aria-haspopup", "dialog")
          .children("Copy by hand")
      )
    );

export const componentsSection = (h: Html.H<never>) =>
  h.section
    .attr("id", "components")
    .class(section)
    .children(
      opening(
        h,
        "Components keep the verdict beside the evidence.",
        "Each one is built from the controls above and shows a recorded Lean 4.36.0 comparison. Switching a file or a statement changes the content, never the height."
      ),
      control(
        h,
        "Proof ledger",
        "The arrow asks whether head still implies base",
        proofLedger({
          h,
          id: "ledger",
          label: "Head statement",
          items: Arr.map(groups[2], comparison),
          selected: 1,
        })
      ),
      control(
        h,
        "Code frame",
        "Compare the marked line; copy takes the open file",
        ...Arr.map(["onlyif", "limit2"] as const, (key) =>
          codeFrame({
            h,
            item: comparison(key),
            language: "Lean 4",
          })
        )
      ),
      control(
        h,
        "Terminal",
        "A command, its verdict and the reason",
        ...Arr.map(["limit1", "step2"] as const, (key) => {
          const item = comparison(key);
          return terminalFrame({
            h,
            body: terminalTranscript({ h, command: COMMAND, item }),
            status: item.blocking
              ? "Gate blocks the change"
              : "Gate allows the change",
          });
        })
      ),
      control(
        h,
        "Site header",
        "The mark leads home, links stay on one line",
        h.div.class("w-full rounded-panel border border-line").children(
          siteHeader({
            h,
            label: "Header specimen",
            home: "/",
            links: [["/#agent", "Agent prompt"]],
          })
        )
      ),
      control(
        h,
        "Site footer",
        "One list of links for every page",
        h.div.class("w-full rounded-panel border border-line").children(
          siteFooter({
            h,
            label: "Footer specimen",
            back: ["/", "← Interactive demo"],
          })
        )
      )
    );
