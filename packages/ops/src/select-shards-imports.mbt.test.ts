import * as path from "node:path";

import { it } from "@effect/vitest";

import { testGeneratedImportGraph } from "./select-shards-imports/generated-graph.fake.ts";
import {
  testMixedSpecsAndUndeclared,
  testRepoClosureAndHarnesses,
} from "./select-shards-imports/repo-closure.fake.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");

it.effect(
  "selects a suite for exactly the files its generated import graph reaches",
  testGeneratedImportGraph,
  { timeout: 60_000 }
);

it.effect(
  "closes every repository suite and selects it for undeclared harness edits",
  () => testRepoClosureAndHarnesses(REPO_ROOT),
  { timeout: 60_000 }
);

it.effect(
  "runs every slot for mixed specs and undeclared dependencies",
  () => testMixedSpecsAndUndeclared(REPO_ROOT),
  { timeout: 60_000 }
);
