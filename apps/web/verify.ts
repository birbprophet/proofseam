import { Effect } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { HtmlServer } from "effect/ui/html";
import { HtmlLocator, HtmlScene } from "effect/ui/html/testing";

import { BrandView } from "./src/brand.ts";
import { LabView } from "./src/lab.ts";
import { SiteView } from "./src/site.ts";
import { assertContrast } from "./src/theme.ts";

assertContrast();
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
