import { it } from "@effect/vitest";

import { runDeclaredChecksIsolation } from "./check-declared-checks/isolation-cases.fake.ts";
import {
  runAuditTimeoutPropagation,
  runCheckEndToEnd,
  runRealizeAcceptsDeclaredChecks,
  runRefusesHardLinkedStaleReceipts,
  runRefusesStaleReceipts,
  runRejectsFlagLikeTraceArgs,
} from "./check-declared-checks/lifecycle-cases.fake.ts";

it.live(
  "realize accepts proofseam.json declaring gates, contractLocks, and traceChecks",
  runRealizeAcceptsDeclaredChecks,
  { timeout: 60_000 }
);

it.live(
  "check executes gates, contractLocks, and traceChecks end-to-end and omits checks when absent",
  runCheckEndToEnd,
  { timeout: 60_000 }
);

it.live(
  "check isolates failing declared checks and fails closed on missing inputs, symlinks, and refusals",
  runDeclaredChecksIsolation,
  { timeout: 60_000 }
);

it.live(
  "check propagates --audit-timeout-ms to traceChecks and reports timeout without skipping other checks",
  runAuditTimeoutPropagation,
  { timeout: 60_000 }
);

it.live(
  "check rejects flag-like trace check args and empty receipts at config load",
  runRejectsFlagLikeTraceArgs,
  { timeout: 60_000 }
);

it.live(
  "check refuses stale receipts when producer trace-diff fails while running unrelated checks",
  runRefusesStaleReceipts,
  { timeout: 60_000 }
);

it.live(
  "check refuses hard-linked stale receipt aliases when producer trace-diff fails",
  runRefusesHardLinkedStaleReceipts,
  { timeout: 60_000 }
);
