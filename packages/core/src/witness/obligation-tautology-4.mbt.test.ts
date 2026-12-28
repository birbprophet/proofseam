import { splitSuite } from "../split-suite.fake.ts";
import { controls } from "./obligation-controls.fake.ts";

await splitSuite({
  tests: [
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
    "treats a proven comparison and a plain literal alike under every operator and allocation order",
    "resolves values that double in size at every step within a work limit that grows linearly",
    ...controls[4],
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
