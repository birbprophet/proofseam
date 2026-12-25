import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "fails closed on unparsable and over-budget obligation files and gates analyze runs",
    "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "follows JavaScript when an array, a record, or an unknown value has its length assigned",
    "keeps an alias claim after an assertion only when running that assertion changes no state",
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
