import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: ["classifies every premise shape directly with the vacuity predicate"],
  suite: () => import("./vacuity-premise.mbt.test.ts"),
});
