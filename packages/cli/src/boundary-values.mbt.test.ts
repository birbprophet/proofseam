import { it } from "@effect/vitest";

import {
  runGeneratedBindingsAndScopes,
  runStableLiteralsAndMutables,
} from "./boundary-values/bindings-and-literals.fake.ts";
import {
  runGeneratedOrigins,
  runValueHistories,
} from "./boundary-values/histories-and-origins.fake.ts";

it.live(
  "boundary verdicts follow the origin of a value through generated bindings and scopes",
  () => runGeneratedBindingsAndScopes(0x161_001)
);

it.live(
  "boundary decisions distinguish stable literals from injected and mutable values",
  () => runStableLiteralsAndMutables(0x170_003)
);

it.live("value histories retain facts exactly until a mutation or escape", () =>
  runValueHistories(0x170_005)
);

it.live(
  "generated origins retain ambient findings and check each possible runtime target",
  () => runGeneratedOrigins(0x170_007)
);
