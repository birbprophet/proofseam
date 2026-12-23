import { it } from "@effect/vitest";

import { TIMEOUT, withFixture } from "./olean-harness.ts";
import { replayReuse } from "./olean-reuse-harness.ts";

it.live(
  "refuses unpinned or wrongly pinned prebuilt oleans before any build",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        replayReuse({
          root,
          cache,
          pins: ["none", "spec", "wrongRoot", "wrongSpec"],
        }),
    }),
  TIMEOUT
);
