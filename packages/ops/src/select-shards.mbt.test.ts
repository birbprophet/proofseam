import { it } from "@effect/vitest";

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
  { timeout: 60_000 }
);

it.effect(
  "satisfies union, permutation, idempotence, dominance, and output laws",
  testShardLaws,
  { timeout: 60_000 }
);

it.effect(
  "partitions every scoped and full formal slot across contiguous shards",
  testFormalSlotPartitions,
  { timeout: 60_000 }
);

it.effect(
  "partitions adaptive formal shards for every generated full and scoped trigger mix",
  testAdaptiveFormalShards,
  { timeout: 60_000 }
);

it.effect(
  "packs every generated manifest into balanced shards that run each slot once",
  testManifestShardPacking,
  { timeout: 60_000 }
);

it.effect(
  "selects every break of a split family when its original, split, or helper file changes",
  testSplitFamilySelection,
  { timeout: 60_000 }
);

it.effect(
  "scopes specs.json, contract/*, core MBT, and dogfood soundly and fails closed on every unsafe input",
  testScopingAndFailClosed,
  { timeout: 60_000 }
);

it.effect(
  "selects required projects for affected Spock twins across scoped changes",
  testSpockTwins
);
