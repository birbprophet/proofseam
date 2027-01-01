import { it } from "@effect/vitest";

import { TEST_TIMEOUT_MS } from "./select-shards/fixtures.fake.ts";
import {
  testAdaptiveFormalShards,
  testFormalSlotPartitions,
  testShardLaws,
} from "./select-shards/laws-and-partitions.fake.ts";
import {
  testManifestShardPacking,
  testSplitFamilySelection,
} from "./select-shards/packing-and-families.fake.ts";
import { testRoutingAndWorkflow } from "./select-shards/routing-and-workflow.fake.ts";
import {
  testScopingAndFailClosed,
  testSpockTwins,
} from "./select-shards/scoping-ops-and-twins.fake.ts";

it.effect(
  "routes every config, manifest, workflow, glob, Rust, Lean, web, and unsafe path fail-closed",
  testRoutingAndWorkflow,
  TEST_TIMEOUT_MS
);

it.effect(
  "satisfies union, permutation, idempotence, dominance, and output laws",
  testShardLaws,
  TEST_TIMEOUT_MS
);

it.effect(
  "partitions every scoped and full formal slot across contiguous shards",
  testFormalSlotPartitions,
  TEST_TIMEOUT_MS
);

it.effect(
  "partitions adaptive formal shards for every generated full and scoped trigger mix",
  testAdaptiveFormalShards,
  TEST_TIMEOUT_MS
);

it.effect(
  "packs every generated manifest into balanced shards that run each slot once",
  testManifestShardPacking,
  TEST_TIMEOUT_MS
);

it.effect(
  "selects every break of a split family when its original, split, or helper file changes",
  testSplitFamilySelection,
  TEST_TIMEOUT_MS
);

it.effect(
  "scopes specs.json, contract/*, core MBT, and dogfood soundly and fails closed on every unsafe input",
  testScopingAndFailClosed,
  TEST_TIMEOUT_MS
);

it.effect(
  "selects required projects for affected Spock twins across scoped changes",
  testSpockTwins
);
