import { splitSuite } from "../split-suite.fake.ts";
import { controls } from "./obligation-controls.fake.ts";

await splitSuite({
  tests: [
    "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "follows JavaScript when an array, a record, or an unknown value has its length assigned",
    ...controls[6],
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
