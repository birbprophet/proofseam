import { it } from "@effect/vitest";

import {
  runApprovalReplay,
  runSpockExpectations,
  runTrajectoryReplay,
} from "./protocols/approval-and-trajectory.fake.ts";
import { runCrashRecoveryReplay } from "./protocols/crash-recovery.fake.ts";

it.effect(
  "replays approval across Git bases and disk changes",
  runApprovalReplay,
  { timeout: 20_000 }
);

it.effect(
  "replays narrowing and sealing against trajectory",
  runTrajectoryReplay
);

it.effect(
  "replays crash recovery and rejects incomplete witnesses",
  runCrashRecoveryReplay
);

it.effect(
  "checks explicit Spock expectations across inheritance",
  runSpockExpectations
);
