import { Effect } from "effect";
import { HtmlLocator, HtmlScene } from "effect/ui/html/testing";

import { LabView } from "./src/lab.ts";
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
