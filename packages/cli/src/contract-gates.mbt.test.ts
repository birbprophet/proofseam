import { it } from "@effect/vitest";

import { testContractLockGate } from "./contract-gates/contract-lock-gate.fake.ts";
import { testImmutabilityGate } from "./contract-gates/immutability-gate.fake.ts";
import { testStatefulDriftGate } from "./contract-gates/stateful-drift-gate.fake.ts";
import { testZ3RunnerRecovery } from "./contract-gates/z3-runner-recovery.fake.ts";

it.effect(
  "CLI gate immutability and verifyAgainstBaseReceipt enforce fail-closed exit codes 0 and 2",
  testImmutabilityGate,
  30_000
);

it.effect(
  "CLI gate contract-lock enforces workflow confinement, manifest monotonicity, and exit codes 0 and 2",
  testContractLockGate,
  30_000
);

it.effect(
  "CLI gate stateful-drift reuses one Z3 module across repeated and concurrent in-process calls",
  testStatefulDriftGate,
  60_000
);

it.effect(
  "makeZ3Runner fails closed on WASM faults, cleanup errors, timeouts, and interrupts with clean recovery",
  testZ3RunnerRecovery,
  60_000
);
