import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: ["mints only from its own sandboxed Lean run over live emitters"],
  cases: ["missing"],
  suite: () => import("./anti-theater-mint.mbt.test.ts"),
});
