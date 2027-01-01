import { it } from "@effect/vitest";

import {
  runCompanionStagingAndRecheck,
  runMetaRootImports,
  runPlainBesideCompanion,
  runPolicyDigests,
} from "./meta-policy/imports-and-companions.fake.ts";
import {
  runLibraryAxiomRows,
  runMetaDependencyAltered,
  runPlainToMetaGraph,
  runReusedOleansComparison,
} from "./meta-policy/provenance-and-immutability.fake.ts";

it.effect(
  "gives every combination of plain and meta roots its own policy digest and arms the driver only for meta roots",
  runPolicyDigests,
  { timeout: 30_000 }
);

it.effect(
  "lets only modules of a meta root import Lean and unaudited Std modules",
  runMetaRootImports,
  { timeout: 30_000 }
);

it.effect(
  "stages, pins, and rechecks every companion file and refuses any that is missing, linked, or changed",
  runCompanionStagingAndRecheck,
  { timeout: 30_000 }
);

it.effect(
  "refuses a plain module beside any companion file before staging it",
  runPlainBesideCompanion,
  { timeout: 30_000 }
);

it.effect(
  "refuses every import path that leads from a plain root to a meta root or to Lean",
  runPlainToMetaGraph,
  { timeout: 30_000 }
);

it.effect(
  "requires one axiom row per library module and records each meta root in every claim",
  runLibraryAxiomRows,
  { timeout: 30_000 }
);

it.effect(
  "reports every added, changed, renamed, or relabelled meta dependency as an altered dependency",
  runMetaDependencyAltered,
  { timeout: 30_000 }
);

it.effect(
  "compares the reused oleans of a receipt whatever it claims",
  runReusedOleansComparison,
  { timeout: 30_000 }
);
