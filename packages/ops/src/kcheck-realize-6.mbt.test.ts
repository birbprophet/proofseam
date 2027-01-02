import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "tracks Lean scopes through every open and close",
    "keeps shared identifiers inside their own category",
    "reconciles Lean declarations with the contract both ways",
    "refuses every malformed or unresolved LLBC body",
    "binds every LLBC body to one declared source function",
    "rejects every structural escape from the pure module contract",
    "registers shared identifiers only from checked crate positions",
  ],
  suite: () => import("./kcheck-realize.mbt.test.ts"),
});
