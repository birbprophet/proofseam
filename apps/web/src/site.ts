import { Schema } from "effect";
import * as Arr from "effect/Array";
import { Html } from "effect/ui/html";

import {
  button,
  centerX,
  copyText,
  disclosure,
  field,
  focusRing,
  heading,
  link,
  mono,
  navLink,
  overlay,
  press,
  rail,
  summary,
  terminal,
  toolbar,
} from "./ui.ts";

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
          h.nav
            .class(
              `${rail} flex items-center justify-between py-6 px-gutter text-15 max-phone:py-3.5`
            )
            .children(
              h.a
                .class(
                  `${field} transition hover:text-white min-h-6 flex items-center gap-2.25 text-23 tracking-brand font-semibold max-phone:text-21 max-phone:gap-1.5 max-tiny:text-19`
                )
                .attr("href", "#top")
                .children(
                  h.svg
                    .class("w-8 max-phone:w-6.5")
                    .attr("viewBox", "0 0 32 30")
                    .attr("fill", "currentColor")
                    .attr("aria-hidden", "true")
                    .children(
                      h.path.attr(
                        "d",
                        "M0 13h5V8h5V3h5v5h-3v5H7v5H0zm32 0h-5V8h-5V3h-5v5h3v5h5v5h7zM6 22h9v4H6zm11 0h9v4h-9z"
                      )
                    ),
                  "Proofseam"
                ),
              h.div
                .class(
                  "flex items-center gap-6.75 max-phone:gap-3 max-phone:text-14 max-tiny:gap-1.5 max-tiny:text-13"
                )
                .children(
                  h.a
                    .class(navLink)
                    .attr("href", "#agent")
                    .children("Agent prompt"),
                  h.button
                    .class(`${button} h-9 w-8 grid place-items-center`)
                    .attr("id", "pause")
                    .attr("aria-label", "Pause motion")
                )
            ),
          h.div
            .class(
              "absolute top-[16%] left-0 w-full px-gutter pointer-events-none max-phone:top-[14%]"
            )
            .children(
              h.h1
                .class(
                  "text-h1 font-semibold leading-none tracking-title text-balance max-phone:text-h1-sm max-phone:max-w-[14ch] max-phone:m-auto"
                )
                .children("What changed in the theorem?"),
              h.p
                .class(
                  "mx-auto mt-4.5 w-full max-w-lede text-lede leading-[1.4] text-mist text-balance text-shadow-lede max-phone:mt-3.5 max-phone:w-[88%] max-phone:max-w-lede-sm max-phone:text-15"
                )
                .children(
                  "Lean accepts both proofs. Proofseam checks whether the revised theorem still implies the original."
                )
            ),
          h.div
            .attr("id", "swipe")
            .class(
              "group absolute inset-x-0 top-[37%] bottom-[15%] [--cut:55%] max-phone:top-[43%]"
            )
            .children(
              h.div
                .class(
                  "absolute inset-y-0 left-(--cut) w-px bg-beam pointer-events-none"
                )
                .children(
                  h.span
                    .class(
                      "absolute top-[66%] left-1/2 -translate-1/2 grid place-items-center bg-pearl text-coal rounded-full size-12 shadow-knob transition duration-210 group-hover:scale-106 group-hover:shadow-knob-lift group-active:scale-95 group-focus-within:outline-3 group-focus-within:outline-offset-5 group-focus-within:outline-beacon max-phone:size-10.5"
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
              `absolute bottom-[15.3%] ${centerX} translate-y-1.5 ${mono} text-13 text-glow opacity-0 whitespace-nowrap transition duration-210 bg-scrim py-1.5 px-2.5 rounded-tag pointer-events-none [&.seen]:opacity-100 [&.seen]:translate-y-0 max-phone:bottom-[16.8%] max-phone:text-12`
            )
            .attr("aria-live", "polite"),
          h.div
            .class(
              `flex items-center justify-between absolute bottom-[7%] ${centerX} w-full max-w-rail px-gutter text-left font-plex text-14 leading-normal max-phone:bottom-[7.5%]`
            )
            .children(
              h.button
                .class(
                  `${button} grid gap-0.75 text-left min-w-28 [.future_&]:opacity-58 max-phone:min-w-0`
                )
                .attr("id", "base")
                .children(
                  h.small
                    .class("text-dim text-13 max-phone:text-12")
                    .children("base.lean"),
                  h.b
                    .class(
                      "font-plex font-normal text-verdict leading-[1.45] tracking-label text-ice max-phone:text-18"
                    )
                    .children("P ↔ Q")
                ),
              h.button
                .class(
                  `${button} grid gap-0.75 text-right min-w-28 [.past_&]:opacity-58 max-phone:min-w-0`
                )
                .attr("id", "head")
                .children(
                  h.small
                    .class("text-dim text-13 max-phone:text-12")
                    .children("head.lean"),
                  h.b
                    .class(
                      "font-plex font-normal text-verdict leading-[1.45] tracking-label text-sun max-phone:text-18"
                    )
                    .attr("id", "after")
                    .children("P → Q")
                )
            ),
          h.a
            .attr("href", "#case")
            .class(
              `${link} text-14 text-dim absolute bottom-[8%] ${centerX} whitespace-nowrap max-phone:bottom-[2%] max-phone:text-13`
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
                .class(`${summary} text-19 max-phone:text-16`)
                .children("Lean source"),
              h.p
                .class(`${copyText} max-w-[65ch] text-16`)
                .children(
                  "The table treats P and Q independently. Here P means ",
                  h.code.children("both a b = true"),
                  " and Q means ",
                  h.code.children("a = true ∧ b = true"),
                  ". The implementation makes them equivalent, so all three statements are provable."
                ),
              h.pre
                .attr("id", "code")
                .class(
                  `${terminal} text-code leading-[1.9] p-5 mt-5 mb-6 [tab-size:2] *:block *:bg-ice-wash *:text-ice [&>span+span]:bg-sun-wash [&>span+span]:text-sun max-phone:p-3 max-phone:text-11 max-phone:whitespace-pre max-phone:wrap-normal`
                )
                .children(
                  "def both (a b : Bool) := a && b\n\ntheorem rule (a b : Bool) :\n    both a b = true → (a = true ∧ b = true) := by\n  cases a <;> cases b <;> decide\n"
                )
            )
        ),
      h.canvas
        .class("w-full h-tide block mx-auto")
        .attr("id", "river")
        .attr("aria-hidden", "true"),
      h.section
        .attr("id", "check")
        .class(`${rail} pt-5 px-gutter pb-7.5 scroll-mt-10 max-wide:pt-2.5`)
        .children(
          h.h2
            .class(`${heading} text-check`)
            .attr("id", "decision")
            .children("The gate blocks this change."),
          h.p
            .class(
              `${copyText} mt-4.5 mb-5 max-w-[60ch] min-h-l3 max-wide:mt-3.75 max-phone:text-16 max-phone:min-h-l45`
            )
            .attr("id", "reason")
            .children("The revision drops Q → P."),
          h.div
            .class(
              "mt-6.5 bg-abyss border border-seam shadow-shell overflow-hidden rounded-lg font-plex text-14 leading-[1.65] max-phone:text-12"
            )
            .children(
              h.div
                .class(`${toolbar} text-13`)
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
                  h.button.class(button).attr("id", "clear").children("clear")
                ),
              h.div
                .attr("id", "screen")
                .class(
                  `${focusRing} h-term overflow-auto [scrollbar-color:var(--color-scroll)_transparent] [scrollbar-width:thin] overscroll-contain py-4.5 px-5.5 wrap-anywhere max-phone:p-3 max-phone:h-term-sm`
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
                        .class("text-mint")
                        .attr("for", "line")
                        .children("❯"),
                      h.input
                        .class(
                          "cursor-pointer touch-manipulation outline-none flex-1 min-w-0 bg-transparent border-0 caret-mint focus:border-b focus:border-glint max-phone:text-16"
                        )
                        .attr("id", "line")
                        .attr("aria-label", "Replay command")
                        .attr("placeholder", "help")
                        .attr("autocomplete", "off")
                        .attr("autocorrect", "off")
                        .attr("autocapitalize", "off")
                        .attr("spellcheck", "false")
                        .attr("maxlength", "220"),
                      h.button
                        .class(`${button} w-7.5 text-18`)
                        .attr("aria-label", "Run command")
                        .children("↵")
                    )
                ),
              h.div
                .class(`${toolbar} text-12`)
                .children(
                  h.span.attr("id", "status").children("Implication · replay"),
                  h.span
                    .class("max-phone:hidden")
                    .children("↑ history   Tab complete")
                )
            ),
          h.div
            .attr("id", "suggest")
            .class(
              `flex items-center gap-4 flex-wrap text-ice ${mono} text-14 mt-1.5 mb-3 max-phone:gap-3 max-phone:text-13`
            )
            .children(
              ...Arr.map(["run", "cat head.lean", "json", "help"], (label) =>
                h.button
                  .class(
                    `${button} min-h-10 before:content-['›_'] before:text-slate`
                  )
                  .children(label)
              )
            ),
          h.p
            .class(`${copyText} text-14`)
            .children(
              "Recorded with Lean 4.36.0. Type ",
              h.code.children("help"),
              " for replay commands."
            ),
          h.details
            .class(`${disclosure} mt-5`)
            .children(
              h.summary
                .class(`${summary} text-16 max-phone:text-15`)
                .children("Raw CLI output"),
              h.p
                .class(`${copyText} text-14`)
                .children(
                  "Proofseam CLI 1.0.0. The recording includes both Lean files, the exit code and the original JSON."
                ),
              h.pre
                .class(`${terminal} max-h-65 p-3.75 my-3.5`)
                .attr("id", "raw"),
              h.div
                .class(
                  `flex items-center gap-4 flex-wrap text-ice ${mono} text-14`
                )
                .children(
                  h.button
                    .class(`${button} min-h-10`)
                    .attr("id", "download")
                    .children("Download recording")
                )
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
          h.h2.class(`${heading} text-h2`).children("Review your Lean diff."),
          h.p
            .class("text-pretty mt-4 mx-auto mb-6.5 max-w-[43ch] text-cloud")
            .children(
              "Ask your agent to run Proofseam and report what changed. Setup requires your approval."
            ),
          h.button
            .attr("id", "copy")
            .class(
              `${press} group inline-flex gap-3 items-center justify-center rounded-control bg-snow text-night min-w-52.5 h-12.5 font-semibold hover:text-navy hover:bg-white hover:shadow-copy hover:-translate-y-px active:translate-y-0 [&.copied]:bg-jade [&.copied]:text-pine [&.copied]:shadow-copied`
            )
            .children(
              h.svg
                .class(
                  "transition-transform duration-210 group-[.copied]:scale-108"
                )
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
              h.span.attr("aria-live", "polite").children("Copy agent prompt")
            )
        ),
      h.footer
        .class(
          `${rail} flex items-center justify-between flex-wrap gap-x-5.5 gap-y-3 py-6 px-gutter text-14 text-fog max-phone:text-13`
        )
        .children(
          h.a
            .class(`${link} inline-flex items-center min-h-6`)
            .attr("href", "#top")
            .children("Back to the lake ↑"),
          h.nav
            .class(
              "flex flex-wrap items-center justify-between gap-x-4.5 gap-y-2.5"
            )
            .attr("aria-label", "Site")
            .children(
              ...Arr.map(
                [
                  ["/docs", "Docs"],
                  ["/about", "About"],
                  ["/pricing", "Pricing"],
                  ["/privacy", "Privacy"],
                  ["/contact", "Contact"],
                  ["/llms.txt", "llms.txt"],
                  ["/openapi.json", "OpenAPI"],
                ] as const,
                ([href, label]) =>
                  h.a
                    .class(`${navLink} inline-flex items-center`)
                    .attr("href", href)
                    .children(label)
              ),
              h.a
                .class(`${navLink} inline-flex items-center`)
                .attr("href", "https://github.com/birbprophet/proofseam")
                .attr("target", "_blank")
                .attr("rel", "noopener")
                .children("GitHub ↗")
            )
        ),
      h.dialog
        .class(
          "w-dialog bg-pool border border-steel rounded-lg p-5 text-white motion-safe:open:animate-surface-in backdrop:bg-veil"
        )
        .children(
          h.form
            .attr("method", "dialog")
            .class("flex items-center justify-between")
            .children(
              h.span.children("Select and copy the prompt"),
              h.button.class(button).children("Close")
            ),
          h.textarea
            .class(
              `${focusRing} block w-full h-57.5 mt-3.75 ${mono} text-14 bg-ink text-white`
            )
            .attr("readonly", "")
        )
    ),
});

export const SiteView = { component: Site };
