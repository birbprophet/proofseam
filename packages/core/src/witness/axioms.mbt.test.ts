import { describe, it } from "@effect/vitest";

import {
  runListsApprovedDependencies,
  runRejectsInvalidAndUnusedAllowAxioms,
} from "./axioms/allow-axiom-cli.fake.ts";
import {
  runInternalNameRelocationImmutability,
  runModuleDependenciesBothModes,
  runPredicateWeakeningThroughTypes,
  runScopedOutOfScopeAxioms,
} from "./axioms/modes-and-predicates.fake.ts";

describe("Lean witness", () => {
  it.live(
    "matches declaration dependencies and axiom signatures across Lean modules in both modes",
    runModuleDependenciesBothModes,
    { timeout: 120_000 }
  );

  it.live(
    "reports changed out-of-scope axioms on in-scope dependents under spec roots in both modes",
    runScopedOutOfScopeAxioms,
    { timeout: 120_000 }
  );

  it.live(
    "lists each approved dependency in text and JSON for both comparison modes",
    runListsApprovedDependencies,
    { timeout: 120_000 }
  );

  it.live(
    "rejects unused, partial, new, changed and forbidden names while retaining every decision",
    runRejectsInvalidAndUnusedAllowAxioms,
    { timeout: 120_000 }
  );

  it.live(
    "detects predicate weakening referenced through structure fields and inductive constructors",
    runPredicateWeakeningThroughTypes,
    { timeout: 120_000 }
  );

  it.live(
    "normalizes relocated internal private and match names without weakening immutability",
    runInternalNameRelocationImmutability,
    { timeout: 120_000 }
  );
});
