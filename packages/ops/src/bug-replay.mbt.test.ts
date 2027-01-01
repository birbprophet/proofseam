import { it } from "@effect/vitest";

import {
  testCancellationOrder,
  testInterruptionBeforeStop,
  testNamedStagesAndExitOne,
} from "./bug-replay/cancellation-and-checks.fake.ts";
import {
  testCommittedManifest,
  testComparisonMembership,
  testProjectionDrift,
} from "./bug-replay/committed-corpus.fake.ts";
import { testEquivalenceReview } from "./bug-replay/equivalence-review.fake.ts";
import {
  testHoldoutOverlap,
  testHoldoutPin,
} from "./bug-replay/holdout-pin-and-overlap.fake.ts";
import {
  testHoldoutRedaction,
  testProcessLifecycles,
} from "./bug-replay/holdout-redaction-and-lifecycle.fake.ts";
import { testHoldoutRefusals } from "./bug-replay/holdout-refusals.fake.ts";
import { testReplayIsolationAndLadder } from "./bug-replay/replay-cli.fake.ts";
import {
  testCliHelpAndUsage,
  testManifestTampering,
  testParseBugReplayArgs,
  testSchemaAndSplits,
} from "./bug-replay/schema-and-args.fake.ts";
import { TIMEOUT } from "./bug-replay/support.fake.ts";

it.effect(
  "schema exports round-trip and assignEvalSplits enforces exact deterministic 80/20 partitions",
  testSchemaAndSplits,
  TIMEOUT
);

it.effect(
  "parseBugReplayManifest fails closed on tampering, split skew, legacy split, survived soundness fixtures, and bad paths",
  testManifestTampering,
  TIMEOUT
);

it.effect(
  "CLI help and usage errors list every command and flag on the expected stream",
  testCliHelpAndUsage,
  TIMEOUT
);

it.effect(
  "parseBugReplayArgs validates all subcommands and fails closed on invalid or legacy flags",
  testParseBugReplayArgs,
  TIMEOUT
);

it.effect(
  "committed bug-replay.manifest.json enforces 80/20 dev/eval split, ladder coverage, PR #590 provenance, and 25/25 exact repo matches",
  testCommittedManifest,
  TIMEOUT
);

it.effect(
  "runBugReplay and runBugReplayCli isolate mutations, enforce exact restoration, and account kills by ladder",
  testReplayIsolationAndLadder,
  TIMEOUT
);

it.effect(
  "private holdout hook verifies and replays temp manifests with and without SHA-256 pin and refuses bad digests",
  testHoldoutPin,
  TIMEOUT
);

it.effect(
  "private holdout hook fails closed when an entry ID or mutation overlaps the public corpus",
  testHoldoutOverlap,
  TIMEOUT
);

it.effect(
  "private holdout hook fails closed on inside-repo paths, symlinks, bad files, duplicate or unknown keys, and empty manifests",
  testHoldoutRefusals,
  TIMEOUT
);

it.effect(
  "private holdout hook redacts all entry details from output, errors, and receipts unless --holdout-details is set and restores files byte for byte",
  testHoldoutRedaction,
  TIMEOUT
);

it.live(
  "requires baseline success and matching stage and oracle across process lifecycles",
  testProcessLifecycles,
  TIMEOUT
);

it.effect(
  "check cancellation stops the process group across every registration order",
  testCancellationOrder
);

it.effect(
  "comparison checks projected and completed membership independently of totals",
  testComparisonMembership
);

it.effect(
  "direct and exported checks require named stages and exit one with exact evidence",
  testNamedStagesAndExitOne
);

it.effect(
  "runner stops a child when interruption precedes stop registration",
  testInterruptionBeforeStop
);

it.effect(
  "comparison rejects projection drift before invoking the baseline",
  testProjectionDrift
);

it.effect(
  "equivalent edits require reviewed evidence and exact membership before baseline",
  testEquivalenceReview,
  TIMEOUT
);
