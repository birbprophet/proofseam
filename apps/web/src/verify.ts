import { existsSync, readFileSync } from "node:fs";

import { Effect } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { HtmlServer } from "effect/ui/html";
import { HtmlLocator, HtmlScene } from "effect/ui/html/testing";

import { BrandView } from "./brand.ts";
import { LabView } from "./lab.ts";
import { SiteView } from "./site.ts";
import { assertContrast } from "./theme.ts";

assertContrast();
for (const sheet of ["site.css", "brand.css"]) {
  const css = readFileSync(new URL(sheet, import.meta.url), "utf8");
  const sources = Array.from(
    Str.matchAll(/@source "([^"]+)"/g)(css),
    ([, source = ""]) => source
  );
  if (!Arr.contains(sources, "./generate.ts"))
    throw new Error(`${sheet} does not scan the page shell`);
  for (const source of sources)
    if (!existsSync(new URL(source, import.meta.url)))
      throw new Error(`${sheet} scans a missing file: ${source}`);
}
const button = (name: string) => HtmlLocator.role("button", { name });
Effect.gen(function* () {
  const scene = yield* HtmlScene.make(LabView.component, {});
  scene
    .click(button("Show a difference"))
    .expect(button("See gate result ↓"))
    .toExist();
  scene
    .click(button("Bounds"))
    .click(button("Test output 8"))
    .expect(button("See gate result ↓"))
    .toExist();
  scene.click(button("y ≤ 7")).expect(button("Try a weaker rule")).toExist();
  scene
    .click(button("Progress"))
    .click(button("Test output 6"))
    .expect(button("See gate result ↓"))
    .toExist();
}).pipe(Effect.scoped, Effect.runSync);

const pages = [
  await Effect.runPromise(HtmlServer.renderToHtml(SiteView.component, {})),
  await Effect.runPromise(HtmlServer.renderToHtml(BrandView.component, {})),
  await Effect.runPromise(HtmlServer.renderToHtml(LabView.component, {})),
];
for (const { html } of pages) {
  const ids = Array.from(Str.matchAll(/\sid="([^"]*)"/g)(html), ([, id]) => id);
  if (new Set(ids).size !== ids.length) throw new Error("Duplicate id");
  for (const [tag, id] of Str.matchAll(
    /<button\s[^>]*aria-controls="([^"]*)"[^>]*>/g
  )(html)) {
    const panel = Arr.filter(
      Array.from(Str.matchAll(/<[a-z]+\s[^>]*>/g)(html), ([found]) => found),
      Str.includes(` id="${id}"`)
    );
    const active = Arr.some(panel, (found) =>
      /\sdata-active[\s=>]/.test(found)
    );
    if (
      panel.length !== 1 ||
      active !== Str.includes('aria-pressed="true"')(tag)
    )
      throw new Error(`Control out of step with its panel: ${tag}`);
  }
  const tags = Array.from(
    Str.matchAll(/<(?:a|button|summary)\s[^>]*>/g)(html),
    ([tag]) => tag
  );
  if (tags.length === 0) throw new Error("Missing controls");
  for (const tag of tags) {
    const [, classes = ""] = /class="([^"]*)"/.exec(tag) ?? [];
    const sized = Arr.some(
      Str.split(classes, " "),
      (name) => name === "hit" || name === "min-h-hit"
    );
    if (!sized && !Str.includes("data-base=")(tag))
      throw new Error(`Control without a full touch area: ${tag}`);
  }
}
