import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "refuses a protected name bound inside any interpolation hole",
    "refuses a placeholder in every position where a protected name would be bound",
    "judges a handler inside an interpolation hole exactly like one outside",
    "refuses every other way to swallow an exception and every unreadable source",
    "accepts a delimiter sequence exactly when every delimiter closes its own kind",
    "runs in toolchain guard, passes on this tree, and refuses the driver after weakening any one handler",
    "fails closed on unreadable modules, missing programs, and handlers assembled from parts",
  ],
  suite: () => import("./driver-catch-guard.mbt.test.ts"),
});
