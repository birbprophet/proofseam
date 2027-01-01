import { it } from "@effect/vitest";

import { runDerivesRuntimeDependents } from "./select-shards-runtime/derivation.fake.ts";
import { runReferenceModel } from "./select-shards-runtime/reference-model.fake.ts";
import {
  runIncompleteNativeFallbacks,
  runRustModuleDecoySiblings,
  runRustTokenBoundaries,
} from "./select-shards-runtime/rust-and-fallbacks.fake.ts";

it.effect(
  "matches independent reference model over generated suites, runtime inputs, and changes",
  () => runReferenceModel(0x222_0641)
);

it.effect(
  "derives Rust mod/include_str!, Lean imports, manifests, and directory rules from source",
  runDerivesRuntimeDependents
);

it.effect(
  "selects every dependency-only edit across Rust token boundaries",
  runRustTokenBoundaries
);

it.effect(
  "falls back to all shards for incomplete or ambiguous native graphs",
  runIncompleteNativeFallbacks
);

it.effect(
  "follows Rust module directories past decoy siblings at every depth",
  runRustModuleDecoySiblings
);
