import { splitSuite } from "../split-suite.ts";

await splitSuite({
  tests: [
    "refuses a hole gate over an external import",
    "refuses a hole gate without a sandbox, a target, or a known target",
  ],
  suite: () => import("./assay-emitter-integration-mbt.test.ts"),
});
