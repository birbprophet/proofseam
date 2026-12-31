import { splitSuite } from "../split-suite.fake.ts";
import { controls } from "./obligation-controls.fake.ts";

await splitSuite({
  tests: [
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "copies a property that may be absent only where JavaScript always copies it",
    "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
    "never mistakes a property name for the bookkeeping of another property",
    ...controls[7],
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
