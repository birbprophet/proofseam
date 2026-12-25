import { splitSuite } from "../split-suite.ts";

await splitSuite({
  tests: ["refuses a module whose Assay build prints a warning"],
  suite: () => import("./assay-emitter-integration-mbt.test.ts"),
});
