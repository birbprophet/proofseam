import { it } from "@effect/vitest";

import {
  runAddedTheoremRefusedAxiom,
  runAtMostOneBucketAndAmbiguousInput,
  runCrossModuleRefusedAxiomOrder,
} from "./immutability-report/buckets-and-axioms.fake.ts";
import {
  runChangedTheoremReportedOnce,
  runMergedFindingCauses,
  runModuleFindingsAndInvalidRecords,
} from "./immutability-report/findings-and-upgrades.fake.ts";

it.effect(
  "reports each changed theorem once per violation class and never as preserved",
  runChangedTheoremReportedOnce,
  { timeout: 60_000 }
);

it.effect(
  "keeps every distinct cause in a merged finding and states the precise one",
  runMergedFindingCauses,
  { timeout: 60_000 }
);

it.effect(
  "keeps module findings apart and drops a theorem with an invalid statement record or a refused improvement",
  runModuleFindingsAndInvalidRecords,
  { timeout: 60_000 }
);

it.effect(
  "lists each theorem in at most one bucket and vouches for none whose module input is ambiguous",
  runAtMostOneBucketAndAmbiguousInput,
  { timeout: 60_000 }
);

it.effect(
  "never lists an added theorem that rests on a refused axiom, allowlisted or not",
  runAddedTheoremRefusedAxiom,
  { timeout: 60_000 }
);

it.effect(
  "drops a theorem that rests on an axiom refused in another module, whatever the module order",
  runCrossModuleRefusedAxiomOrder,
  { timeout: 60_000 }
);
