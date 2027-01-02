import { partitionControls } from "../../core/src/split-suite.fake.ts";
import { testTupleEnumConstructors } from "./kcheck-realize/adt-constructors.fake.ts";
import {
  testPureModuleContract,
  testToolsStructureExtraction,
} from "./kcheck-realize/boundaries-and-pure.fake.ts";
import {
  testLeanContractReconcile,
  testLeanScopes,
} from "./kcheck-realize/lean-scopes-and-contract.fake.ts";
import {
  testBindBodiesToSources,
  testMalformedBodies,
  testSharedIdCategories,
} from "./kcheck-realize/llbc-bodies-and-categories.fake.ts";
import { testSharedIdPositions } from "./kcheck-realize/rich-crate.fake.ts";

const DELEGATED = [
  "binds every LLBC body to one declared source function",
  "rejects every structural escape from the pure module contract",
  "accepts only exact pure tuple-enum AdtConstructor entries",
] as const;

const it = partitionControls(DELEGATED);

it.effect(
  "verifies only when tools, structure, and extraction all hold",
  testToolsStructureExtraction,
  60_000
);

it.effect(
  "tracks Lean scopes through every open and close",
  testLeanScopes,
  60_000
);

it.effect(
  "keeps shared identifiers inside their own category",
  testSharedIdCategories,
  60_000
);

it.effect(
  "reconciles Lean declarations with the contract both ways",
  testLeanContractReconcile,
  60_000
);

it.effect(
  "refuses every malformed or unresolved LLBC body",
  testMalformedBodies,
  60_000
);

it.effect(
  "binds every LLBC body to one declared source function",
  testBindBodiesToSources,
  60_000
);

it.effect(
  "rejects every structural escape from the pure module contract",
  testPureModuleContract,
  60_000
);

it.effect(
  "registers shared identifiers only from checked crate positions",
  testSharedIdPositions,
  60_000
);

it.effect(
  "accepts only exact pure tuple-enum AdtConstructor entries",
  testTupleEnumConstructors,
  60_000
);
