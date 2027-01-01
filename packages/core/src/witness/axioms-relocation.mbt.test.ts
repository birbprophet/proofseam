import { describe, it } from "@effect/vitest";

import { runInternalNameRelocationImmutability } from "./axioms/modes-and-predicates.fake.ts";

describe("Lean witness", () => {
  it.live(
    "normalizes relocated internal private and match names without weakening immutability",
    runInternalNameRelocationImmutability,
    { timeout: 120_000 }
  );
});
