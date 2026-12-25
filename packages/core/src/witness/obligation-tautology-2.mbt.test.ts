import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "flags every circular and vacuous obligation form at its exact line through random alias depths",
    "accepts falsifiable obligations that share the syntax of a tautology",
    "makes no claim about an object that a container may still reach after losing track of its fields",
    "copies a property that may be absent only where JavaScript always copies it",
    "treats a proven comparison and a plain literal alike under every operator and allocation order",
    "keeps an alias claim after an assertion only when running that assertion changes no state",
    "claims a loose comparison of primitives exactly when the assertion library always accepts it",
    "resolves values that double in size at every step within a work limit that grows linearly",
    "runs a getter or setter that any read or write might reach",
    "claims a Boolean expression only when its truth table is constantly true, and keeps claims through identities",
    "follows JavaScript when an array, a record, or an unknown value has its length assigned",
    "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
  ],
  suite: () => import("./obligation-tautology.mbt.test.ts"),
});
