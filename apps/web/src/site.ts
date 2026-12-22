import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { Html } from "effect/ui/html";

import { boundaries } from "./boundaries.ts";
import { copyButton, copyDialog, siteFooter, siteHeader } from "./chrome.ts";
import { diffFrame, terminalFrame } from "./frames.ts";
import { REPO_URL } from "./pages.ts";
import {
  button,
  centerX,
  copyText,
  disclosure,
  entry,
  focusRing,
  insetRing,
  heading,
  mono,
  navLink,
  overlay,
  placedLink,
  primary,
  rail,
  summary,
  terminal,
} from "./ui.ts";

const claim =
  "grid grid-cols-[2fr_3fr] gap-x-14 items-start *:min-w-0 max-wide:grid-cols-1 gap-y-7";

const promptButton = <M>(h: Html.H<M>, id: string) =>
  copyButton({
    h,
    id,
    idle: "Copy agent prompt",
    done: "Prompt copied",
    className: `${primary} pointer-events-auto min-w-52.5 h-12.5 gap-3 hover:-translate-y-px active:translate-y-0 data-copied:bg-pass`,
    icon: h.svg
      .class("transition-transform duration-state group-data-copied:scale-108")
      .attr("width", "18")
      .attr("height", "18")
      .attr("fill", "none")
      .attr("stroke", "currentColor")
      .attr("stroke-width", "1.5")
      .attr("aria-hidden", "true")
      .children(
        h.rect
          .attr("x", "6")
          .attr("y", "6")
          .attr("width", "10")
          .attr("height", "10")
          .attr("rx", "1.5"),
        h.path.attr("d", "M12 4V2H2v10h2")
      ),
  });

const Site = Html.component({
  name: "Proofseam",
  model: Schema.Null,
  message: Schema.Never,
}).make({
  init: () => null,
  update: () => null,
  view: (h) =>
    h.div.id("page").children(
      h.header
        .attr("id", "top")
        .class(
          "relative isolate text-center h-hero overflow-hidden bg-lake before:absolute before:inset-0 before:-z-1 before:bg-lake-veil max-phone:h-170"
        )
        .children(
          h.canvas.class(`${overlay} -z-2`).attr("aria-hidden", "true"),
          siteHeader({
            h,
            label: "Primary",
            home: "#top",
            links: [
              ["/docs", "Docs"],
              [REPO_URL, "GitHub ↗"],
            ],
            action: h.button
              .class(`${button} h-9 w-8 grid place-items-center`)
              .attr("id", "pause")
              .attr("aria-label", "Pause motion"),
          }),
          h.div
            .class(
              "absolute top-[16%] left-0 w-full px-gutter pointer-events-none max-phone:top-[13%]"
            )
            .children(
              h.h1
                .class(
                  "text-display font-semibold leading-none tracking-title *:inline-block"
                )
                .children(
                  h.span.children("It still compiles."),
                  " ",
                  h.span.children("It proves less.")
                ),
              h.p
                .class(
                  "mx-auto mt-4.5 w-full max-w-lede text-lead leading-[1.4] text-ink text-balance text-shadow-lake max-phone:mt-3.5 max-phone:max-w-lede-sm"
                )
                .children(
                  "Proofseam catches weakened proofs, spec drift and unsafe boundaries in Lean 4, no_std Rust and Effect TypeScript."
                ),
              h.div
                .class("mt-6 max-phone:mt-5")
                .children(...promptButton(h, "copy-first"))
            ),
          h.div
            .attr("id", "swipe")
            .class(
              "group absolute inset-x-0 top-[48%] bottom-[15%] [--cut:55%] max-phone:top-[51%]"
            )
            .children(
              h.div
                .class(
                  "absolute inset-y-0 left-(--cut) w-px bg-beam pointer-events-none"
                )
                .children(
                  h.span
                    .class(
                      "absolute top-[66%] left-1/2 -translate-1/2 grid place-items-center bg-surface-inverse text-ink-inverse rounded-full size-12 shadow-raised transition-compositor duration-state group-hover:scale-106 group-active:scale-95 group-has-focus-visible:outline-2 group-has-focus-visible:outline-offset-4 group-has-focus-visible:outline-focus group-has-focus-visible:ring-4 group-has-focus-visible:ring-surface max-phone:size-10.5"
                    )
                    .children(
                      h.svg
                        .attr("width", "26")
                        .attr("height", "20")
                        .attr("fill", "none")
                        .attr("stroke", "currentColor")
                        .attr("stroke-width", "1.7")
                        .attr("aria-hidden", "true")
                        .children(
                          h.path.attr("d", "M9 4l-6 6 6 6m8-12 6 6-6 6")
                        )
                    )
                ),
              h.input
                .class(
                  `${focusRing} absolute inset-0 size-full m-0 opacity-0 cursor-ew-resize touch-pan-y appearance-none bg-transparent [&::-webkit-slider-thumb]:appearance-none [&::-webkit-slider-thumb]:w-px [&::-webkit-slider-thumb]:h-11 [&::-moz-range-thumb]:w-px [&::-moz-range-thumb]:h-11 [&::-moz-range-thumb]:border-0`
                )
                .attr("id", "reveal")
                .attr("type", "range")
                .attr("min", "0")
                .attr("max", "100")
                .value("55")
                .attr("aria-label", "Slide between base and head statements")
            ),
          h.div
            .attr("id", "inspection")
            .class(
              `absolute bottom-[15.3%] ${centerX} translate-y-1.5 ${mono} text-note text-ink opacity-0 whitespace-nowrap transition-compositor duration-state bg-surface-scrim py-1.5 px-2.5 rounded-control pointer-events-none [&.seen]:opacity-100 [&.seen]:translate-y-0 max-phone:bottom-[16.8%]`
            )
            .attr("aria-live", "polite"),
          h.div
            .class(
              `flex items-center justify-between absolute bottom-[7%] ${centerX} w-full max-w-rail px-gutter text-left font-plex text-label leading-normal max-phone:bottom-[7.5%]`
            )
            .children(
              h.button
                .class(
                  `${button} grid gap-0.75 text-left min-w-28 [.future_&]:opacity-80 max-phone:min-w-0`
                )
                .attr("id", "base")
                .children(
                  h.small
                    .class("text-ink-muted text-note")
                    .children("base.lean"),
                  h.b
                    .class(
                      "font-plex font-normal text-statement leading-[1.45] tracking-label text-original"
                    )
                    .children("P ↔ Q")
                ),
              h.button
                .class(
                  `${button} grid gap-0.75 text-right min-w-28 [.past_&]:opacity-80 max-phone:min-w-0`
                )
                .attr("id", "head")
                .children(
                  h.small
                    .class("text-ink-muted text-note")
                    .children("head.lean"),
                  h.b
                    .class(
                      "font-plex font-normal text-statement leading-[1.45] tracking-label text-revised"
                    )
                    .attr("id", "after")
                    .children("P → Q")
                )
            ),
          h.a
            .attr("href", "#case")
            .class(
              `${placedLink} text-label text-ink-muted absolute bottom-[8%] ${centerX} whitespace-nowrap max-phone:bottom-[2%] max-phone:text-note`
            )
            .children("Test a statement ↓")
        ),
      h.main
        .attr("id", "case")
        .class(`${rail} px-gutter scroll-mt-2`)
        .children(
          h.div.id("lab-root"),
          h.details
            .attr("id", "lean")
            .class(disclosure)
            .open(true)
            .children(
              h.summary
                .class(`${summary} text-subhead max-phone:text-body`)
                .children("Lean source"),
              h.p
                .class(
                  `${copyText} max-w-measure text-body max-phone:min-h-l45 max-tiny:min-h-l6`
                )
                .children(
                  "In this file, both a b computes a && b, so the two sides always agree. Lean accepts either implication."
                ),
              h.pre
                .attr("id", "code")
                .class(
                  `${terminal} text-code leading-[1.9] p-5 mt-5 mb-6 box-content min-h-source [tab-size:2] *:block *:bg-original-wash *:text-original [&>span+span]:bg-revised-wash [&>span+span]:text-revised max-phone:p-3 max-phone:whitespace-pre max-phone:wrap-normal`
                )
                .children(
                  "def both (a b : Bool) := a && b\n\ntheorem rule (a b : Bool) :\n    both a b = true → (a = true ∧ b = true) := by\n  cases a <;> cases b <;> decide\n"
                )
            )
        ),
      h.section
        .attr("id", "check")
        .class(`${rail} pt-24 px-gutter scroll-mt-2 max-phone:pt-16`)
        .children(
          h.div.class(claim).children(
            h.div.children(
              h.h2
                .class(`${heading} text-heading max-tiny:min-h-heading-two`)
                .attr("id", "decision")
                .children("The gate blocks this change."),
              h.p
                .class(
                  `${copyText} mt-4.5 mb-5 max-w-measure min-h-l3 max-wide:mt-3.75 max-tiny:min-h-l45`
                )
                .attr("id", "reason")
                .children("The revision drops Q → P."),
              h.p
                .class(`${copyText} max-w-measure`)
                .children(
                  "With ",
                  h.code.class("text-label text-ink").children("--gate"),
                  ", a weaker statement exits 2, so CI can stop the merge."
                )
            ),
            h.div.children(
              terminalFrame({
                h,

                action: h.button
                  .class(button)
                  .attr("id", "clear")
                  .children("clear"),
                body: h.div
                  .attr("id", "screen")
                  .class(
                    `${insetRing} h-term overflow-auto [scrollbar-color:var(--color-line-control)_transparent] [scrollbar-width:thin] overscroll-contain py-4.5 px-5.5 wrap-anywhere max-phone:p-3 max-phone:h-term-sm`
                  )
                  .attr("role", "region")
                  .attr("aria-label", "Replay terminal")
                  .attr("tabindex", "0")
                  .children(
                    h.div
                      .attr("id", "history")
                      .class("whitespace-pre-wrap")
                      .attr("role", "log"),
                    h.form
                      .attr("id", "prompt")
                      .class("flex items-center mt-3.5 gap-2.25")
                      .children(
                        h.label
                          .class("text-pass")
                          .attr("for", "line")
                          .children("❯"),
                        h.input
                          .class(`${entry} -my-2.25 flex-1`)
                          .attr("id", "line")
                          .attr("aria-label", "Replay command")
                          .attr("placeholder", "help")
                          .attr("autocomplete", "off")
                          .attr("autocorrect", "off")
                          .attr("autocapitalize", "off")
                          .attr("spellcheck", "false")
                          .attr("maxlength", "220"),
                        h.button
                          .class(`${button} w-7.5 text-body`)
                          .attr("aria-label", "Run command")
                          .children("↵")
                      )
                  ),
                status: h.span
                  .attr("id", "status")
                  .children("Implication · replay"),
                hint: "↑ history   Tab complete",
              }),
              h.div
                .attr("id", "suggest")
                .class(
                  `flex items-center gap-4 flex-wrap text-original ${mono} text-label mt-1.5 mb-3 max-phone:gap-3 max-phone:text-note`
                )
                .children(
                  ...Arr.map(
                    ["run", "cat head.lean", "json", "help"],
                    (label) =>
                      h.button
                        .class(
                          `${button} min-h-10 before:content-['›_'] before:text-ink-muted`
                        )
                        .children(label)
                  )
                ),
              h.p
                .class(`${copyText} text-label`)
                .children("Recorded with Lean 4.36.0 and Proofseam CLI 1.0.4.")
            )
          ),
          h.details
            .class(`${disclosure} mt-5`)
            .children(
              h.summary
                .class(`${summary} text-body max-phone:text-ui`)
                .children("Raw CLI output"),
              h.p
                .class(`${copyText} text-label`)
                .children(
                  "Proofseam CLI 1.0.4. The recording includes both Lean files, the exit code and the original JSON."
                ),
              h.pre
                .class(`${terminal} text-note max-h-65 p-3.75 my-3.5`)
                .attr("id", "raw"),
              h.div
                .class(
                  `flex items-center gap-4 flex-wrap text-original ${mono} text-label`
                )
                .children(
                  h.button
                    .class(`${button} min-h-10`)
                    .attr("id", "download")
                    .children("Download recording")
                )
            )
        ),
      h.canvas
        .class("w-full h-tide block mx-auto mt-12 max-phone:mt-8")
        .attr("id", "river")
        .attr("aria-hidden", "true"),
      h.section
        .attr("id", "boundaries")
        .class(`${rail} pt-16 px-gutter pb-24 max-phone:pt-10 max-phone:pb-16`)
        .children(
          h.h2.class(`${heading} text-title`).children("These compile too."),
          h.p
            .class("mt-4.5 max-w-measure text-lead text-balance text-ink-muted")
            .children(
              "The Rust and TypeScript compilers accept both edits below. Proofseam rejects them."
            ),
          ...Arr.map(boundaries, ({ title, copy, command, item }) =>
            h.article
              .class(`${claim} mt-20 max-phone:mt-14`)
              .children(
                h.div.children(
                  h.h3.class(`${heading} text-heading`).children(title),
                  h.p
                    .class(`${copyText} mt-4.5`)
                    .children(
                      ...Arr.map(Str.split(copy, "`"), (text, i) =>
                        i % 2 === 0
                          ? text
                          : h.code
                              .class("whitespace-nowrap text-label text-ink")
                              .children(text)
                      )
                    ),
                  h.p
                    .class(`${mono} mt-5 text-note leading-[1.6] text-original`)
                    .children(command)
                ),
                diffFrame({ h, item })
              )
          ),
          h.p
            .class(`${copyText} mt-14 max-w-measure text-label max-phone:mt-10`)
            .children(
              "Recorded with Proofseam CLI 1.0.4. Both checks are static: they read source and prove nothing about runtime behavior."
            )
        ),
      h.section
        .attr("id", "agent")
        .class(
          "relative text-center pt-16.5 px-gutter pb-19 isolate overflow-hidden max-phone:pt-5 max-phone:pb-14"
        )
        .children(
          h.canvas
            .class(
              `${overlay} -z-1 [mask-image:linear-gradient(transparent,black_75%)]`
            )
            .attr("id", "echo")
            .attr("aria-hidden", "true"),
          h.h2.class(`${heading} text-title`).children("Check your next diff."),
          h.p
            .class(
              "text-balance mt-4 mx-auto mb-6.5 max-w-[43ch] text-ink-muted"
            )
            .children(
              "Paste the prompt into your coding agent. It asks before it installs anything or edits a file."
            ),
          ...promptButton(h, "copy"),
          h.p
            .class("mt-7 text-ui text-ink-muted")
            .children(
              h.a
                .class(navLink)
                .attr("href", "/docs")
                .children("Read the CLI docs")
            )
        ),
      siteFooter({ h, label: "Site", back: ["#top", "Back to the lake ↑"] }),
      copyDialog({ h, title: "Select and copy the prompt", text: "" })
    ),
});

export const SiteView = { component: Site };
