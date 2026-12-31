import { splitSuite } from "../split-suite.fake.ts";
import { controls } from "./obligation-controls.fake.ts";

await splitSuite({
  tests: [
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "copies a property that may be absent only where JavaScript always copies it",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "runs a getter or setter that any read or write might reach",
    ...controls[9],
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
