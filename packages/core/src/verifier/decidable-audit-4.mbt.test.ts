import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "refuses a pinned olean whose instance entry was forged, in a module audit and alone",
  ],
  suite: () => import("./decidable-audit.mbt.test.ts"),
});
