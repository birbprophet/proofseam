import { splitSuite } from "../split-suite.ts";

await splitSuite({
  tests: ["refuses an emitter with holes among unioned targets"],
  suite: () => import("./assay-emitter-integration-mbt.test.ts"),
});
