import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { Html } from "effect/ui/html";
import type * as View from "effect/ui/View";

import { copyButton, copyDialog, siteFooter, siteHeader } from "./chrome.ts";
import {
  codeFrame,
  proofLedger,
  terminalFrame,
  terminalTranscript,
  verdictBadge,
  type Comparison,
} from "./frames.ts";
import { groups, labels } from "./lab.ts";
import records from "./records.json" with { type: "json" };
import {
  SURFACES,
  TEXT_ROLES,
  contrast,
  curve,
  pixels,
  ratio,
  token,
} from "./theme.ts";
import {
  button,
  choice,
  copyText,
  disclosure,
  entry,
  focusProxy,
  heading,
  mono,
  primary,
  rail,
  secondary,
  summary,
  swap,
  tab,
} from "./ui.ts";

const decodeVerdict = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      verdict: Schema.String,
      blocking: Schema.Boolean,
      findings: Schema.Array(Schema.Struct({ detail: Schema.String })),
    })
  )
);
const comparison = (key: keyof typeof records): Comparison => {
  const { base, head, stdout, code } = records[key];
  const { verdict, blocking, findings } = decodeVerdict(stdout);
  const group = Arr.filter(groups, (keys) => Arr.contains<string>(key)(keys));
  return {
    id: key,
    original: labels[group[0][0]],
    revised: labels[key],
    base,
    head,
    verdict,
    exit: code,
    blocking,
    detail: findings.length === 0 ? "No findings." : findings[0].detail,
  };
};
const lowest = (min: number) =>
  Arr.reduce(
    Arr.filter(contrast, (pair) => pair.min === min),
    21,
    (least, pair) => Math.min(least, Math.floor(pair.ratio * 100) / 100)
  ).toFixed(2);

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

const SURFACE_CLASS = {
  "surface-sunken": "bg-surface-sunken",
  surface: "bg-surface",
  "surface-raised": "bg-surface-raised",
  "surface-active": "bg-surface-active",
  "surface-scrim": "bg-surface-scrim",
} as const;
const INK_CLASS = {
  ink: "text-ink",
  "ink-muted": "text-ink-muted",
  original: "text-original",
  revised: "text-revised",
  pass: "text-pass",
} as const;

const SUPPORT = [
  ["pass", "bg-pass", "The gate allows the change"],
  ["surface-inverse", "bg-surface-inverse", "The one primary action"],
  ["line-control", "bg-line-control", "Edges you can press"],
  ["line", "bg-line", "Hairlines between rows"],
  ["focus", "bg-focus", "Keyboard focus, over a dark ring"],
  ["selection", "bg-selection", "Selected text"],
] as const;

const [controlRadius] = pixels("radius-control");
const [nest] = pixels("spacing-nest");
const RADII = [
  ["frame", controlRadius + nest * 2, 0, "text-ink"],
  ["panel", controlRadius + nest, nest, "text-ink-muted"],
  ["control", controlRadius, nest * 2, "text-ink"],
] as const;
const center = controlRadius + nest * 2;

const curvePath = (name: string) => {
  const [x1, y1, x2, y2] = Arr.map(curve(name), (value) => value * 100);
  return `M0 100C${x1} ${100 - y1} ${x2} ${100 - y2} 100 0`;
};
const sizeRange = (name: string) => {
  const values = pixels(name);
  const [min] = values;
  const max = values[values.length - 1];
  return min === max ? `${min}px` : `${min}–${max}px`;
};

const spread = "grid grid-cols-2 max-wide:grid-cols-1";
const left = "min-w-0 pr-12 max-wide:pr-0";
const right = "min-w-0 pl-12 max-wide:pl-0";
const block = "relative bg-surface";
const section = `${rail} px-gutter pt-28 max-phone:pt-20`;
const meta = `${mono} text-note text-ink-muted`;
const flank = "grid gap-0.75 font-plex";
const motionRow = `${block} grid grid-cols-[13rem_5rem_1fr] items-center gap-x-12 gap-y-5 border-t border-line py-8 max-wide:grid-cols-[1fr_4rem]`;
const toggle = `group relative block cursor-pointer touch-manipulation rounded-control ${focusProxy}`;
const COMMAND = "proofseam witness base.lean head.lean --gate";
const controlRow = `${block} grid grid-cols-[13rem_1fr] gap-x-12 gap-y-5 border-t border-line py-8 max-wide:grid-cols-1`;
const cluster = "flex min-w-0 flex-wrap items-center gap-x-5 gap-y-4";

const Brand = Html.component({
  name: "Brand",
  model: Schema.Null,
  message: Schema.Never,
}).make({
  init: () => null,
  update: () => null,
  view: (h) => {
    const opening = (title: string, copy: string) =>
      h.div
        .class(`${spread} items-end gap-y-5 pb-14 max-phone:pb-9`)
        .children(
          h.h2.class(`${heading} ${left} text-title`).children(title),
          h.p.class(`${copyText} ${right}`).children(copy)
        );
    const lake = (className: string, priority: "eager" | "lazy") =>
      h.picture.children(
        h.source
          .attr("media", "(max-width: 600px)")
          .attr("srcset", "/lake-narrow.webp"),
        h.img
          .class(
            `absolute inset-0 size-full object-cover [image-rendering:pixelated] ${className}`
          )
          .attr("src", "/lake.webp")
          .attr("width", "875")
          .attr("height", "586")
          .attr("loading", priority)
          .attr("alt", "")
      );
    const motionSpec = (name: string, easing: string, use: string) => [
      h.div.children(
        h.h3.class("text-subhead tracking-label").children(name),
        h.p
          .class(`${meta} mt-2`)
          .children(`${token(`transition-duration-${name}`)} ${easing}`),
        h.p.class(`${copyText} mt-1 text-label`).children(use)
      ),
      h.svg
        .class("w-full overflow-visible fill-none stroke-ink-muted")
        .attr("viewBox", "0 0 100 100")
        .attr("aria-hidden", "true")
        .children(
          h.path
            .class("stroke-line")
            .attr("d", "M0 0V100H100")
            .attr("vector-effect", "non-scaling-stroke"),
          h.path
            .attr("d", curvePath(`ease-${easing}`))
            .attr("stroke-width", "2")
            .attr("vector-effect", "non-scaling-stroke")
        ),
    ];
    const control = (
      name: string,
      use: string,
      ...specimen: View.Input<never>[]
    ) =>
      h.div
        .class(controlRow)
        .children(
          h.div.children(
            h.h3.class("text-subhead tracking-label").children(name),
            h.p.class(`${copyText} mt-1 text-label`).children(use)
          ),
          h.div.class(cluster).children(...specimen)
        );
    return h.div.children(
      h.header
        .class(
          "relative isolate h-hero overflow-hidden bg-surface before:absolute before:inset-0 before:-z-1 before:bg-lake-veil max-phone:h-170"
        )
        .children(
          lake("-z-2", "eager"),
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
          h.section.children(
            h.div
              .class(section)
              .children(
                opening(
                  "Blue is the original. Orange is the revision.",
                  "The two hues mean the same thing in the lake, the diff, the table and the headline. Orange also marks whatever the revision loses."
                )
              ),
            h.div.class(`${block} grid grid-cols-2 text-ink-inverse`).children(
              ...Arr.map(
                [
                  ["original", "bg-original text-right", "Original"],
                  ["revised", "bg-revised", "Revised"],
                ] as const,
                ([name, className, label]) =>
                  h.div
                    .class(
                      `${className} px-12 py-16 max-phone:px-5 max-phone:py-10`
                    )
                    .children(
                      h.p.class(`${heading} text-title`).children(label),
                      h.p
                        .class(`${mono} mt-3 text-label`)
                        .children(
                          `${token(`color-${name}`)} · ${ratio({ fg: "ink-inverse", bg: name })}:1`
                        )
                    )
              )
            ),
            h.div.class(`${rail} ${block} px-gutter pt-16`).children(
              h.table
                .class(
                  `${mono} relative w-full table-fixed bg-surface text-label max-phone:text-note max-tiny:text-code`
                )
                .children(
                  h.caption
                    .class("pb-4 text-left text-ink-muted")
                    .children(
                      "Text roles on every surface. Scrim is measured over pure white."
                    ),
                  h.thead.children(
                    h.tr.children(
                      h.th
                        .class(
                          "w-[18%] text-left font-normal text-ink-muted max-phone:w-[22%]"
                        )
                        .attr("scope", "col")
                        .children("Role"),
                      ...Arr.map(SURFACES, (name) =>
                        h.th
                          .class(
                            "px-4 py-3 text-left font-normal text-ink-muted max-phone:px-1.5 max-tiny:px-0.5"
                          )
                          .attr("scope", "col")
                          .children(
                            name === "surface"
                              ? "page"
                              : Str.replace("surface-", "")(name)
                          )
                      )
                    )
                  ),
                  h.tbody.children(
                    ...Arr.map(TEXT_ROLES, (fg) =>
                      h.tr.children(
                        h.th
                          .attr("scope", "row")
                          .class(`${INK_CLASS[fg]} text-left font-normal`)
                          .children(fg),
                        ...Arr.map(SURFACES, (bg) =>
                          h.td
                            .class(
                              `${bg === "surface-scrim" ? "bg-surface-inverse p-0" : `${SURFACE_CLASS[bg]} px-4 py-4 max-phone:px-1.5 max-tiny:px-0.5`} ${INK_CLASS[fg]}`
                            )
                            .children(
                              bg === "surface-scrim"
                                ? h.span
                                    .class(
                                      `${SURFACE_CLASS[bg]} block px-4 py-4 max-phone:px-1.5 max-tiny:px-0.5`
                                    )
                                    .children(ratio({ fg, bg }))
                                : ratio({ fg, bg })
                            )
                        )
                      )
                    )
                  )
                ),
              h.p
                .class(`${copyText} max-w-measure pt-6 text-ui`)
                .children(
                  `The build checks ${contrast.length} pairs and stops if one falls short. Lowest text ratio: ${lowest(4.5)}:1, against a floor of 4.5. Lowest control ratio: ${lowest(3)}:1, against a floor of 3.`
                ),
              h.dl
                .class(
                  `${block} grid grid-cols-3 gap-x-12 pt-12 max-wide:grid-cols-2 max-phone:grid-cols-1`
                )
                .children(
                  ...Arr.map(SUPPORT, ([name, className, use]) =>
                    h.div
                      .class(
                        "grid grid-cols-[2.5rem_1fr] gap-x-4 border-t border-line py-4"
                      )
                      .children(
                        h.dt
                          .class(
                            `${mono} col-span-2 grid grid-cols-subgrid items-center text-label`
                          )
                          .children(
                            h.span
                              .class(`${className} h-6 rounded-control`)
                              .attr("aria-hidden", "true"),
                            name
                          ),
                        h.dd
                          .class("col-start-2 text-label text-ink-muted")
                          .children(use)
                      )
                  )
                )
            ),
            h.div
              .class(
                "relative isolate mt-20 grid h-110 place-items-center overflow-hidden px-gutter max-phone:mt-14"
              )
              .children(
                lake("-z-1 object-[50%_62%]", "lazy"),
                h.p
                  .class(
                    "max-w-[38ch] rounded-panel bg-surface-scrim px-6 py-5 text-lead leading-[1.4] text-pretty"
                  )
                  .children(
                    `Text near the moon sits on the scrim. Muted ink holds ${ratio({ fg: "ink-muted", bg: "surface-scrim" })}:1 even over pure white, the brightest a pixel can be.`
                  )
              )
          ),
          h.section.class(section).children(
            opening(
              "Nested corners share one center.",
              `Each radius is the one inside it plus the ${nest}px gap between them. Set the control radius and the panel and frame follow.`
            ),
            h.div.class(`${spread} ${block} items-center gap-y-12`).children(
              h.svg
                .class("w-full max-w-120 fill-none stroke-current font-plex")
                .attr("viewBox", "-1 -1 74 50")
                .attr("role", "img")
                .attr(
                  "aria-label",
                  "Frame, panel and control corners drawn from one shared center"
                )
                .children(
                  ...Arr.map(RADII, ([name, radius, inset, className], i) =>
                    h.g.class(className).children(
                      h.path
                        .attr("stroke-width", "0.35")
                        .attr(
                          "d",
                          `M${inset} 48V${center}A${radius} ${radius} 0 0 1 ${center} ${inset}H72`
                        ),
                      h.path
                        .attr("stroke-width", "0.15")
                        .attr("stroke-dasharray", "0.6 0.6")
                        .attr(
                          "d",
                          `M${center} ${center}L${center - radius * Math.cos(((i + 1) * Math.PI) / 8)} ${center - radius * Math.sin(((i + 1) * Math.PI) / 8)}`
                        ),
                      h.svgText
                        .class("fill-current stroke-none")
                        .attr("font-size", "2.6")
                        .attr("letter-spacing", "0")
                        .attr("x", "38")
                        .attr("y", String(inset + 4.6))
                        .children(`${name} ${radius}px`)
                    )
                  ),
                  h.circle
                    .class("fill-ink stroke-none")
                    .attr("cx", String(center))
                    .attr("cy", String(center))
                    .attr("r", "0.6")
                ),
              h.div
                .class(
                  "min-w-0 ml-12 max-wide:ml-0 rounded-frame bg-surface-raised p-nest shadow-raised"
                )
                .attr("data-radius", "frame")
                .children(
                  h.div
                    .class("rounded-panel bg-surface-sunken p-nest")
                    .attr("data-radius", "panel")
                    .children(
                      h.p
                        .class(
                          "px-3 pt-3 pb-10 font-plex text-label leading-[1.65] wrap-anywhere max-phone:text-note"
                        )
                        .children(
                          h.span
                            .class("block")
                            .children(
                              "proofseam witness base.lean head.lean --gate"
                            ),
                          h.span
                            .class("block text-revised")
                            .children("SILENT_WEAKENING · exit 2"),
                          h.span
                            .class("block text-ink-muted")
                            .children("head weaker than base")
                        ),
                      h.a
                        .class(`${primary} h-12 w-full`)
                        .attr("data-radius", "control")
                        .attr("href", "/#check")
                        .children("Replay this verdict")
                    )
                )
            )
          ),
          h.section
            .class(section)
            .children(
              opening(
                "Motion reports a change, then stops.",
                "Only opacity and transforms move, so the compositor does the work. Press a control again mid-flight and it turns around from where it is. With reduced motion set, each change lands on its last frame."
              ),
              h.div
                .class(motionRow)
                .children(
                  ...motionSpec(
                    "press",
                    "settle",
                    "A control answers the finger"
                  ),
                  h.div
                    .class("max-wide:col-span-2")
                    .children(
                      h.button
                        .attr("type", "button")
                        .class(`${secondary} h-12 px-6`)
                        .children("Press and hold")
                    )
                ),
              h.div
                .class(motionRow)
                .children(
                  ...motionSpec(
                    "state",
                    "settle",
                    "A selection takes its mark"
                  ),
                  h.div
                    .class("max-wide:col-span-2")
                    .children(
                      h.label
                        .class(`${toggle} w-fit min-h-hit py-3`)
                        .children(
                          h.input
                            .class("peer sr-only")
                            .attr("type", "checkbox")
                            .attr("checked", ""),
                          "Select this statement",
                          h.span
                            .class(
                              "absolute inset-x-0 bottom-0 h-0.5 origin-center scale-x-35 bg-revised opacity-0 transition-compositor duration-state peer-checked:scale-x-100 peer-checked:opacity-100"
                            )
                            .attr("aria-hidden", "true")
                        )
                    )
                ),
              h.div
                .class(motionRow)
                .children(
                  ...motionSpec(
                    "travel",
                    "travel",
                    "The seam crosses the scene"
                  ),
                  h.div
                    .class("max-wide:col-span-2")
                    .children(
                      h.label
                        .class(`${toggle} h-24 overflow-hidden bg-revised`)
                        .children(
                          h.input
                            .class("peer sr-only")
                            .attr("type", "checkbox")
                            .attr("aria-label", "Move the seam"),
                          h.span
                            .class(
                              "absolute inset-y-0 right-full w-full translate-x-1/5 bg-original transition-compositor duration-travel ease-travel peer-checked:translate-x-4/5"
                            )
                            .attr("aria-hidden", "true")
                            .children(
                              h.span.class(
                                "absolute top-1/2 right-0 size-12 translate-x-1/2 -translate-y-1/2 rounded-full bg-ink-inverse shadow-raised"
                              )
                            )
                        )
                    )
                )
            ),
          h.section
            .class(
              `${section} has-[#targets:checked]:[&_.hit]:after:outline has-[#targets:checked]:[&_.hit]:after:outline-dashed has-[#targets:checked]:[&_.hit]:after:outline-original`
            )
            .children(
              opening(
                "Controls hold their place.",
                `Every control answers a touch across at least ${token("spacing-hit")} each way, even when it is drawn smaller. Copying, selecting and focusing never move what sits next to them.`
              ),
              h.div
                .class(`${block} border-t border-line py-4`)
                .children(
                  h.label
                    .class(
                      `${toggle} flex w-fit min-h-hit items-center gap-3 text-ui`
                    )
                    .children(
                      h.input
                        .attr("id", "targets")
                        .class("size-4.5 accent-original outline-none")
                        .attr("type", "checkbox"),
                      "Outline the touch areas"
                    )
                ),
              control(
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
                "Tab",
                "Arrow keys move the selection",
                h.div
                  .attr("id", "tabs")
                  .attr("data-select", "")
                  .attr("role", "group")
                  .attr("aria-label", "Example")
                  .class("flex gap-9 border-b border-line max-phone:gap-4")
                  .children(
                    ...Arr.map(
                      ["Implication", "Bounds", "Progress"],
                      (label, i) =>
                        h.button
                          .attr("type", "button")
                          .class(tab)
                          .attr("aria-pressed", i === 0 ? "true" : "false")
                          .children(label)
                    )
                  )
              ),
              control(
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
                "Badge",
                "Verdicts as the CLI prints them",
                verdictBadge({ h, item: comparison("onlyif") }),
                verdictBadge({ h, item: comparison("base") })
              ),
              control(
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
            ),
          h.section
            .attr("id", "components")
            .class(section)
            .children(
              opening(
                "Components keep the verdict beside the evidence.",
                "Each one is built from the controls above and shows a recorded Lean 4.36.0 comparison. Switching a file or a statement changes the content, never the height."
              ),
              control(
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
            )
        ),
      copyDialog({ h, title: "Select and copy the text", text: COMMAND }),
      siteFooter({ h, label: "Footer", back: ["/", "← Interactive demo"] })
    );
  },
});

export const BrandView = { component: Brand };
