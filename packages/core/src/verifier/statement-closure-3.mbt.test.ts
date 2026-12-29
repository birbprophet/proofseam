import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "states every theorem a receipt claims, across rebuilt imports and oleans that load only under their own pin",
  ],
  cases: ["imports"],
  suite: () => import("./statement-closure.mbt.test.ts"),
});
