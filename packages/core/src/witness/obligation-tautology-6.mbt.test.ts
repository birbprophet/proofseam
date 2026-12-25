import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "claims an assertion over operands of any type only when JavaScript makes it hold for every input",
    "follows JavaScript when an array, a record, or an unknown value has its length assigned",
    "runs a getter or setter that any read or write might reach",
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
