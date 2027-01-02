import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "tracks Lean scopes through every open and close",
    "keeps shared identifiers inside their own category",
    "reconciles Lean declarations with the contract both ways",
    "refuses every malformed or unresolved LLBC body",
    "rejects every structural escape from the pure module contract",
  ],
  suite: () => import("./kcheck-realize.mbt.test.ts"),
});
