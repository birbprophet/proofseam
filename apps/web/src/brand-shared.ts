import { Schema } from "effect";
import * as Arr from "effect/Array";
import type { Html } from "effect/ui/html";
import type * as View from "effect/ui/View";

import type { Comparison } from "./frames.ts";
import { groups, labels } from "./lab.ts";
import records from "./records.json" with { type: "json" };
import { copyText, focusProxy, heading, mono, rail } from "./ui.ts";

export const decodeVerdict = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      verdict: Schema.String,
      blocking: Schema.Boolean,
      findings: Schema.Array(Schema.Struct({ detail: Schema.String })),
    })
  )
);

export const comparison = (key: keyof typeof records): Comparison => {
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

export const spread = "grid grid-cols-2 max-wide:grid-cols-1";
export const left = "min-w-0 pr-12 max-wide:pr-0";
export const right = "min-w-0 pl-12 max-wide:pl-0";
export const block = "relative bg-surface";
export const section = `${rail} px-gutter pt-28 max-phone:pt-20`;
export const meta = `${mono} text-note text-ink-muted`;
export const toggle = `group relative block cursor-pointer touch-manipulation rounded-control ${focusProxy}`;
export const COMMAND = "proofseam witness base.lean head.lean --gate";

const controlRow = `${block} grid grid-cols-[13rem_1fr] gap-x-12 gap-y-5 border-t border-line py-8 max-wide:grid-cols-1`;
const cluster = "flex min-w-0 flex-wrap items-center gap-x-5 gap-y-4";

const opening = (h: Html.H<never>, title: string, copy: string) =>
  h.div
    .class(`${spread} items-end gap-y-5 pb-14 max-phone:pb-9`)
    .children(
      h.h2.class(`${heading} ${left} text-title`).children(title),
      h.p.class(`${copyText} ${right}`).children(copy)
    );

const lake = (
  h: Html.H<never>,
  className: string,
  priority: "eager" | "lazy"
) =>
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

export const control = (
  h: Html.H<never>,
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

export const brandShared = { lake, opening };
