import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "copies a property that may be absent only where JavaScript always copies it",
    "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "never mistakes a property name for the bookkeeping of another property",
    "never reads an inherited property as undefined where a branch may leave it unset",
    "runs a getter or setter that any read or write might reach",
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
