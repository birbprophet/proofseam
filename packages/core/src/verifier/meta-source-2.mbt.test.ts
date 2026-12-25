import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: ["counts an axiom that a meta library brings to a witness"],
  suite: () => import("./meta-source.mbt.test.ts"),
});
