import { it } from "@effect/vitest";

import {
  testKeepsCheckedQueryDriverBytes,
  testLakeResolveDepsHidesSiblings,
  testOmitsDriverCacheSiblings,
  testRemovesScopedQueryCopies,
} from "./witness-staging/cache-churn-and-lake.fake.ts";
import {
  testKeepsVerifiedDriverMounted,
  testLakeIdentityAndFailure,
  testRefusesSwappedBeforeSandbox,
  testSplitsReadableRoot,
} from "./witness-staging/executable-swaps.fake.ts";
import {
  testComparesWitnessWithVerifier,
  testCompilesHashedDriverSource,
  testHidesUnlistableLakeDirs,
  testRefusesGitMetadataAndControlChars,
  testRefusesUnlistableSearchPaths,
} from "./witness-staging/sandbox-visibility-and-driver.fake.ts";

it.live(
  "refuses swapped lean, lake, and driver executables before the sandbox starts",
  testRefusesSwappedBeforeSandbox,
  120_000
);

it.live(
  "keeps the verified driver mounted when the host copy is swapped mid-run",
  testKeepsVerifiedDriverMounted,
  120_000
);

it.live(
  "propagates a lake identity refusal, tolerates a lake failure, and refuses staged commands",
  testLakeIdentityAndFailure,
  60_000
);

it.live(
  "splits only the readable root that holds the executable on every host",
  testSplitsReadableRoot,
  60_000
);

it.live(
  "omits driver cache siblings from Linux bwrap mounts under concurrent build churn",
  testOmitsDriverCacheSiblings,
  60_000
);

it.live(
  "runs the verified driver through lake resolveDeps without exposing driver cache siblings",
  testLakeResolveDepsHidesSiblings,
  60_000
);

it.live(
  "compares witness environment, process and workspace visibility with verifier staging",
  testComparesWitnessWithVerifier,
  60000
);

it.live(
  "keeps checked query driver bytes through Lake startup",
  testKeepsCheckedQueryDriverBytes,
  60000
);

it.live(
  "hides unlistable Lake directories and reports missing required inputs",
  testHidesUnlistableLakeDirs,
  60000
);

it.live(
  "removes scoped query copies after success or partial writes and preserves existing files",
  testRemovesScopedQueryCopies
);

it.live(
  "refuses unlistable module search paths and parents while hiding unrelated directories",
  testRefusesUnlistableSearchPaths,
  60_000
);

it.live(
  "refuses unsupported Git metadata entries and control characters in sandbox environment",
  testRefusesGitMetadataAndControlChars,
  60_000
);

it.live(
  "compiles the hashed driver source from a private staging copy",
  testCompilesHashedDriverSource,
  60_000
);
