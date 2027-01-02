import { exploreOps as eo } from "./explore-helpers.ts";
import { harnessOps as h } from "./helpers.ts";
import type { Scen } from "./judgment.ts";

const { deliver } = h;
export const standardAdversarialScenarios = (
  seamId: string
): ReadonlyArray<Scen> =>
  eo.buildStandardScenarios(
    seamId,
    [
      deliver(10_000, 3, "order", 1),
      deliver(10_999, 3, "order", 1),
      deliver(10_000, 5, "order", 2),
      deliver(10_000, 2, "invoice", 1),
    ],
    [
      deliver(10_000, 5, "order", 1),
      deliver(10_000, 1, "invoice", 1),
      deliver(10_000, 2, "refund", 1),
    ]
  );
