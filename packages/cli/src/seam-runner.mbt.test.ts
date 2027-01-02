import { describe, it } from "@effect/vitest";

import { testCacheCorruption } from "./seam-runner/cache-corruption.fake.ts";
import { testInvalidatorsAndFlags } from "./seam-runner/invalidators-and-flags.fake.ts";
import { testParallelAndCli } from "./seam-runner/parallel-cli.fake.ts";
import { testPreconditionsMatrix } from "./seam-runner/preconditions-matrix.fake.ts";

describe("@proofseam/cli incremental parallel seam runner MBT", () => {
  it.live(
    "restores .olean and .wasm artifacts from content-addressed CoW cache and fails closed on every corruption mode",
    testCacheCorruption,
    30_000
  );

  it.live(
    "enforces declarative build-artifact preconditions fail-fast across missing, corrupt, non-executable, symlink, and digest-mismatch matrices",
    testPreconditionsMatrix,
    30_000
  );

  it.live(
    "executes independent seams in parallel with DAG ordering, enforces per-seam and total wall-clock caps, and exposes proofseam seam-run CLI",
    testParallelAndCli,
    30_000
  );

  it.live(
    "hashes global invalidators fail-closed, selects cache.extraInputs with dependents, tracks Lean multi-module imports, and separates flags from argv",
    testInvalidatorsAndFlags,
    30_000
  );
});
