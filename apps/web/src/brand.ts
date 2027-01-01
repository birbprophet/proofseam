import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { Html } from "effect/ui/html";

import { componentsSection, controlsSection } from "./brand-controls.ts";
import {
  colorSection,
  motionSection,
  shapeSection,
} from "./brand-foundations.ts";
import {
  block,
  brandShared,
  COMMAND,
  decodeVerdict,
  left,
  meta,
  right,
  section,
  spread,
} from "./brand-shared.ts";
import { copyDialog, siteFooter, siteHeader } from "./chrome.ts";
import { groups, labels } from "./lab.ts";
import records from "./records.json" with { type: "json" };
import { pixels, token } from "./theme.ts";
import { heading, mono, rail } from "./ui.ts";

const { lake, opening } = brandShared;

const VOICE = [
  [
    "The revision drops Q\u00a0→\u00a0P.",
    "Something in your spec may have changed.",
    "which implication was lost",
  ],
  [
    "For natural numbers, y\u00a0<\u00a08 and y\u00a0≤\u00a07 describe exactly the same set.",
    "These bounds look equivalent.",
    "the domain and the word “exactly”",
  ],
  [
    "Kernel replay covers this exact artifact.",
    "Your code is formally verified.",
    "the limit of the evidence",
  ],
] as const;

const SAMPLES = [
  [
    "text-display",
    "text-display font-semibold leading-none tracking-title",
    "What changed?",
  ],
  ["text-title", `${heading} text-title`, "Review your Lean diff."],
  ["text-heading", `${heading} text-heading`, "The gate blocks this change."],
  ["text-statement", "font-plex text-statement tracking-label", "P ↔ Q"],
  ["text-lead", "text-lead", "Lean accepts both proofs."],
  ["text-subhead", "text-subhead tracking-label", "Lean source"],
  ["text-body", "text-body", "The revised bound allows 8."],
  ["text-ui", "text-ui", "Head statement"],
  ["text-label", "text-label", "Recorded with Lean 4.36.0."],
  ["text-note", "font-plex text-note", "SILENT_WEAKENING · exit 2"],
  ["text-code", "font-plex text-code", "theorem rule (a b : Bool) :"],
] as const;

const sizeRange = (name: string) => {
  const values = pixels(name);
  const [min] = values;
  const max = values[values.length - 1];
  return min === max ? `${min}px` : `${min}–${max}px`;
};

const flank = "grid gap-0.75 font-plex";

const Brand = Html.component({
  name: "Brand",
  model: Schema.Null,
  message: Schema.Never,
}).make({
  init: () => null,
  update: () => null,
  view: (h) =>
    h.div.children(
      h.header
        .class(
          "relative isolate h-hero overflow-hidden bg-surface before:absolute before:inset-0 before:-z-1 before:bg-lake-veil max-phone:h-170"
        )
        .children(
          lake(h, "-z-2", "eager"),
          h.div
            .class(
              "absolute top-0 bottom-[12%] left-1/2 w-px bg-beam max-wide:top-[37%]"
            )
            .attr("aria-hidden", "true"),
          siteHeader({
            h,
            label: "Primary",
            home: "/",
            links: [
              ["/docs", "Docs"],
              ["/about", "About"],
            ],
          }),
          h.div
            .class(
              `${spread} absolute top-[13%] left-0 w-full max-wide:px-gutter`
            )
            .children(
              h.h1
                .class(
                  "col-span-full grid grid-cols-subgrid text-display font-semibold leading-none tracking-title whitespace-nowrap"
                )
                .children(
                  h.span
                    .class(
                      "pr-seam text-right text-original max-wide:text-left"
                    )
                    .children("Say exactly"),
                  " ",
                  h.span
                    .class("pl-seam text-revised max-wide:pl-0")
                    .children("what changed.")
                ),
              h.p
                .class(
                  "col-start-2 mt-5 max-w-[34ch] pl-seam text-lead leading-[1.4] text-pretty max-wide:col-start-1 max-wide:max-w-[36ch] max-wide:pl-0"
                )
                .children(
                  "The Proofseam brand system: words, type, color, shape, motion and controls. Every contrast ratio below is computed from the tokens at build time."
                )
            ),
          h.div
            .class(
              `${rail} absolute inset-x-0 bottom-[7%] flex items-end justify-between px-gutter`
            )
            .children(
              h.p
                .class(flank)
                .children(
                  h.span.class(meta).children("base.lean"),
                  h.span
                    .class("text-statement tracking-label text-original")
                    .children("P ↔ Q")
                ),
              h.p
                .class(`${flank} text-right`)
                .children(
                  h.span.class(meta).children("head.lean"),
                  h.span
                    .class("text-statement tracking-label text-revised")
                    .children("P → Q")
                )
            )
        ),
      h.main
        .class(
          "relative isolate pb-28 before:absolute before:inset-y-0 before:left-1/2 before:-z-1 before:w-px before:bg-line max-wide:before:hidden"
        )
        .children(
          h.section
            .class(section)
            .children(
              opening(
                h,
                "Claim what the evidence supports.",
                "Name the guarantee, the domain and the limit. A sentence can weaken the same way a theorem does: it still reads as true, and it promises less."
              ),
              ...Arr.map(VOICE, ([original, revised, lost]) =>
                h.div
                  .class(`${spread} border-t border-line`)
                  .children(
                    h.p
                      .class(
                        `${left} py-8 text-subhead leading-[1.4] text-balance max-wide:pb-5`
                      )
                      .children(
                        h.span
                          .class(`${mono} mb-3 block text-note text-original`)
                          .children("Write"),
                        original
                      ),
                    h.div
                      .class(`${right} py-8 max-wide:pt-0`)
                      .children(
                        h.p
                          .class(
                            "text-subhead leading-[1.4] text-balance text-ink-muted"
                          )
                          .children(
                            h.span
                              .class(
                                `${mono} mb-3 block text-note text-revised`
                              )
                              .children("Weaker"),
                            revised
                          ),
                        h.p
                          .class("mt-3 text-ui")
                          .children(
                            h.span.class("text-revised").children("Drops "),
                            lost + "."
                          )
                      )
                  )
              )
            ),
          h.section.class(section).children(
            opening(
              h,
              "Two typefaces, one scale.",
              "Space Grotesk carries sentences. Plex Mono carries anything Lean or the CLI would print, and every column of numbers."
            ),
            h.div
              .class(block)
              .children(
                ...Arr.map(SAMPLES, ([name, className, sample]) =>
                  h.div
                    .class(
                      "grid grid-cols-[13rem_1fr] items-baseline border-t border-line py-4 max-phone:grid-cols-1 max-phone:gap-1.5"
                    )
                    .children(
                      h.p
                        .class(
                          `${meta} flex justify-between pr-12 max-phone:justify-start max-phone:gap-3`
                        )
                        .children(
                          h.span.children(Str.replace("text-", "")(name)),
                          h.span.children(sizeRange(name))
                        ),
                      h.p.class(className).children(sample)
                    )
                )
              ),
            h.div
              .class(
                `${block} grid grid-cols-[minmax(0,1fr)_auto] items-start gap-x-16 gap-y-14 border-t border-line pt-14 max-wide:grid-cols-1`
              )
              .children(
                h.div
                  .class("max-w-measure")
                  .children(
                    h.p
                      .class("text-pretty")
                      .attr("id", "measure")
                      .children(
                        "Lean checks that a proof matches its statement. It does not check that the statement still says what it said last week. Proofseam compares the two versions and asks whether the revised theorem still implies the original. If it does not, the gate blocks the change and the command exits with code 2."
                      ),
                    h.p
                      .class(
                        `${meta} mt-6 border-x border-line-control py-1 text-center`
                      )
                      .children(`${token("container-measure")} maximum measure`)
                  ),
                h.table
                  .class(
                    `${mono} text-label whitespace-nowrap max-phone:w-full max-phone:text-note`
                  )
                  .children(
                    h.caption
                      .class("pb-3 text-left text-ink-muted")
                      .children("Nine recorded comparisons"),
                    h.thead.children(
                      h.tr
                        .class("text-ink-muted")
                        .children(
                          ...Arr.map(
                            ["Base", "Head", "Verdict", "Exit"],
                            (label) =>
                              h.th
                                .attr("scope", "col")
                                .class(
                                  "py-2 pr-7 text-left font-normal last:pr-0 last:text-right max-phone:pr-3 max-tiny:pr-1"
                                )
                                .children(label)
                          )
                        )
                    ),
                    h.tbody.children(
                      ...Arr.flatMap(groups, (group) =>
                        Arr.map(group, (key) => {
                          const record = records[key];
                          return h.tr
                            .class("border-t border-line")
                            .children(
                              h.td
                                .class(
                                  "py-2 pr-7 text-original max-phone:pr-3 max-tiny:pr-1"
                                )
                                .children(labels[group[0]]),
                              h.td
                                .class(
                                  "py-2 pr-7 text-revised max-phone:pr-3 max-tiny:pr-1"
                                )
                                .children(labels[key]),
                              h.td
                                .class("py-2 pr-7 max-phone:pr-3 max-tiny:pr-1")
                                .children(decodeVerdict(record.stdout).verdict),
                              h.td
                                .class("py-2 text-right")
                                .children(String(record.code))
                            );
                        })
                      )
                    )
                  )
              )
          ),
          colorSection(h),
          shapeSection(h),
          motionSection(h),
          controlsSection(h),
          componentsSection(h)
        ),
      copyDialog({ h, title: "Select and copy the text", text: COMMAND }),
      siteFooter({ h, label: "Footer", back: ["/", "← Interactive demo"] })
    ),
});

export const BrandView = { component: Brand };
