import { it } from "@effect/vitest";

import {
  runBaseLockRefusesWidenedPins,
  runInvariantStandsInForCondition,
  runLockedSourceMustExistOnDisk,
  runPinsSortedUniqueAndSelectStep,
} from "./workflow-pins/invariants-and-diffs.fake.ts";
import {
  runConditionsAndContinueOnError,
  runPinnedLockRefusesChanges,
  runUnpinnedLockFloor,
} from "./workflow-pins/lock-and-conditions.fake.ts";

it.effect(
  "an unpinned lock refuses skipped, ignored, neutralized, and untriggered gates",
  runUnpinnedLockFloor,
  { timeout: 30_000 }
);

it.effect(
  "a pinned lock refuses every change to triggers, jobs, steps, and local actions",
  () => runPinnedLockRefusesChanges(0x256_0002),
  { timeout: 30_000 }
);

it.effect(
  "conditions and continue-on-error pass only when the lock spells them out",
  runConditionsAndContinueOnError,
  { timeout: 30_000 }
);

it.effect(
  "an invariant stands in for a condition pin only on its own job or step, and never for a dead one",
  runInvariantStandsInForCondition,
  { timeout: 30_000 }
);

it.effect(
  "a base lock refuses dropped, changed, or widened pins, and first pins that admit what it refused",
  runBaseLockRefusesWidenedPins,
  { timeout: 30_000 }
);

it.effect(
  "pins are sorted, unique, and select a step",
  runPinsSortedUniqueAndSelectStep,
  { timeout: 30_000 }
);

it.effect(
  "a locked or observed source file must be among the files found on disk",
  () => runLockedSourceMustExistOnDisk(0x256_0003),
  { timeout: 30_000 }
);
