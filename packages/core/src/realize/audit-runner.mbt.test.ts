import { it } from "@effect/vitest";

import {
  testIsolatedControlRetry,
  testIsolatedControlsBatch,
  testProgressWatchdog,
  testTimeoutParsing,
} from "./audit-runner/controls-and-timeouts.fake.ts";
import {
  testBuildDiagnosticEnvelope,
  testExtractFailingTests,
  testTruncateDiagnosticTail,
} from "./audit-runner/diagnostics-and-parsers.fake.ts";
import {
  testProcAndTraceCommandLive,
  testWatchdogBlockingDeadline,
  testWatchdogNanosecondBoundary,
} from "./audit-runner/proc-and-watchdog-live.fake.ts";
import { testAuditTraceSeamCoverageIsolated } from "./audit-runner/trace-seam-coverage.fake.ts";

it.effect(
  "runIsolatedControl retries at most once on timeout only and fails closed",
  testIsolatedControlRetry
);

it.effect(
  "progress watchdog distinguishes stalled timeout from active progress and enforces hard ceiling",
  testProgressWatchdog
);

it.effect(
  "parseAuditTimeoutMs, validateAuditTimeoutMs, and extractUniqueAuditTimeoutFlag fail closed",
  testTimeoutParsing
);

it.effect(
  "truncateDiagnosticTail preserves error tail, UTF-8 boundaries, and exact byte counts",
  testTruncateDiagnosticTail
);

it.effect(
  "extractFailingTests parses Vitest, Jest, Cargo, Lean, TAP, and generic errors deterministically",
  testExtractFailingTests
);

it.effect(
  "runIsolatedControls isolates failures with zero cascade skips and order-invariant verdict digests",
  testIsolatedControlsBatch
);

it.live(
  "runProcSafe and runTraceCommand enforce watchdog teardown, tail-preserving errors, and trace-audit isolation",
  testProcAndTraceCommandLive,
  30_000
);

it.effect(
  "auditTraceSeamCoverageIsolated validates all receipts independently and isolates seam errors without dropping tampered undeclared seams",
  testAuditTraceSeamCoverageIsolated
);

it.effect(
  "buildDiagnosticEnvelope enforces strict total UTF-8 byte budget across all stream and budget combinations",
  testBuildDiagnosticEnvelope
);

it.live(
  "watchdog rechecks monotonic deadline after synchronous blocking work",
  testWatchdogBlockingDeadline
);

it.live(
  "watchdog completion enforces exact nanosecond >= boundary and runTraceCommand preserves partial output under either watchdog",
  testWatchdogNanosecondBoundary,
  30_000
);
