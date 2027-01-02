import { it } from "@effect/vitest";

import { testArithDiffAndParsers } from "./aeneas-strict-contract/arith-diff-cases.fake.ts";
import { testImportsAndLeanDeps } from "./aeneas-strict-contract/imports-and-deps.fake.ts";
import { testLeanRootAuditStrict } from "./aeneas-strict-contract/lean-root-audit-cases.fake.ts";
import { testRoundingTolerance } from "./aeneas-strict-contract/rounding-tolerance.fake.ts";

it.effect(
  "Aeneas submodule imports and pinned verifier leanDeps fail closed on soundness violations",
  testImportsAndLeanDeps
);

it.effect(
  "bounded ±1-unit rounding tolerance validates scalar integer seams and fails closed on drift",
  testRoundingTolerance
);

it.effect(
  "strict lean-root-audit lexical scanner, lake --wfail checks, and #print axioms parser fail closed",
  testLeanRootAuditStrict
);

it.effect(
  "evaluateArithDiff and framed parsers classify overflow, underflow, div-by-zero, and ±1 tolerance deterministically",
  testArithDiffAndParsers
);
