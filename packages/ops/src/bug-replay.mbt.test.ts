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

it.effect(
  "schema exports round-trip and assignEvalSplits enforces exact deterministic 80/20 partitions",
  testSchemaAndSplits,
  { timeout: 60_000 }
);

it.effect(
  "parseBugReplayManifest fails closed on tampering, split skew, legacy split, survived soundness fixtures, and bad paths",
  testManifestTampering,
  { timeout: 60_000 }
);

it.effect(
  "CLI help and usage errors list every command and flag on the expected stream",
  testCliHelpAndUsage,
  { timeout: 60_000 }
);

it.effect(
  "parseBugReplayArgs validates all subcommands and fails closed on invalid or legacy flags",
  testParseBugReplayArgs,
  { timeout: 60_000 }
);

it.effect(
  "committed bug-replay.manifest.json enforces 80/20 dev/eval split, ladder coverage, PR #590 provenance, and 25/25 exact repo matches",
  testCommittedManifest,
  { timeout: 60_000 }
);

it.effect(
  "runBugReplay and runBugReplayCli isolate mutations, enforce exact restoration, and account kills by ladder",
  testReplayIsolationAndLadder,
  { timeout: 60_000 }
);

it.effect(
  "private holdout hook verifies and replays temp manifests with and without SHA-256 pin and refuses bad digests",
  testHoldoutPin,
  { timeout: 60_000 }
);

it.effect(
  "private holdout hook fails closed when an entry ID or mutation overlaps the public corpus",
  testHoldoutOverlap,
  { timeout: 60_000 }
);

it.effect(
  "private holdout hook fails closed on inside-repo paths, symlinks, bad files, duplicate or unknown keys, and empty manifests",
  testHoldoutRefusals,
  { timeout: 60_000 }
);

it.effect(
  "private holdout hook redacts all entry details from output, errors, and receipts unless --holdout-details is set and restores files byte for byte",
  testHoldoutRedaction,
  { timeout: 60_000 }
);

it.live(
  "requires baseline success and matching stage and oracle across process lifecycles",
  testProcessLifecycles,
  { timeout: 60_000 }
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
  { timeout: 60_000 }
);
