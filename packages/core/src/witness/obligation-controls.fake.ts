export const controls = {
  3: [
    "never claims an equality that running a random program with a hostile caller falsifies",
    "drops an alias claim that a coercion can change however late the captured object is created",
    "never flags an equality that an independent interpreter can falsify, and always flags its alias chain",
  ],
  4: [
    "claims a straight-line Boolean program over shared operands only when every input makes it true",
    "reaches the same findings at the same cost whether branches share state or copy it",
    "copies the characters of a string source through every setter they reach",
  ],
  5: [
    "keeps an alias claim after an assertion only when running that assertion changes no state",
    "follows JavaScript when an array, a record, or an unknown value has its length assigned",
    "analyzes its own source below 25 million steps and fails closed without a budget",
  ],
  6: [
    "claims an assertion over operands of any type only when JavaScript makes it hold for every input",
    "runs a getter or setter that any read or write might reach",
  ],
  7: [
    "claims a loose comparison of primitives exactly when the assertion library always accepts it",
  ],
  8: [
    "copies a property that may be absent only where JavaScript always copies it",
    "copies fields in the order that JavaScript lists own keys",
  ],
  9: [
    "never mistakes a property name for the bookkeeping of another property",
    "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
    "never reads an inherited property as undefined where a branch may leave it unset",
  ],
} as const;
