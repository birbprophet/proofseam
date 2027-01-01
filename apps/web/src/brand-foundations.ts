import * as Arr from "effect/Array";
import * as Str from "effect/String";
import type { Html } from "effect/ui/html";

import {
  block,
  brandShared,
  meta,
  section,
  spread,
  toggle,
} from "./brand-shared.ts";
import {
  SURFACES,
  TEXT_ROLES,
  contrast,
  curve,
  pixels,
  ratio,
  token,
} from "./theme.ts";
import { copyText, heading, mono, primary, rail, secondary } from "./ui.ts";

const { lake, opening } = brandShared;

const lowest = (min: number) =>
  Arr.reduce(
    Arr.filter(contrast, (pair) => pair.min === min),
    21,
    (least, pair) => Math.min(least, Math.floor(pair.ratio * 100) / 100)
  ).toFixed(2);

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

const motionRow = `${block} grid grid-cols-[13rem_5rem_1fr] items-center gap-x-12 gap-y-5 border-t border-line py-8 max-wide:grid-cols-[1fr_4rem]`;

const motionSpec = (
  h: Html.H<never>,
  name: string,
  easing: string,
  use: string
) => [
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

export const colorSection = (h: Html.H<never>) =>
  h.section.children(
    h.div
      .class(section)
      .children(
        opening(
          h,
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
            .class(`${className} px-12 py-16 max-phone:px-5 max-phone:py-10`)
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
        lake(h, "-z-1 object-[50%_62%]", "lazy"),
        h.p
          .class(
            "max-w-[38ch] rounded-panel bg-surface-scrim px-6 py-5 text-lead leading-[1.4] text-pretty"
          )
          .children(
            `Text near the moon sits on the scrim. Muted ink holds ${ratio({ fg: "ink-muted", bg: "surface-scrim" })}:1 even over pure white, the brightest a pixel can be.`
          )
      )
  );

export const shapeSection = (h: Html.H<never>) =>
  h.section.class(section).children(
    opening(
      h,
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
                    .children("proofseam witness base.lean head.lean --gate"),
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
  );

export const motionSection = (h: Html.H<never>) =>
  h.section
    .class(section)
    .children(
      opening(
        h,
        "Motion reports a change, then stops.",
        "Only opacity and transforms move, so the compositor does the work. Press a control again mid-flight and it turns around from where it is. With reduced motion set, each change lands on its last frame."
      ),
      h.div
        .class(motionRow)
        .children(
          ...motionSpec(h, "press", "settle", "A control answers the finger"),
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
          ...motionSpec(h, "state", "settle", "A selection takes its mark"),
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
          ...motionSpec(h, "travel", "travel", "The seam crosses the scene"),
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
    );
