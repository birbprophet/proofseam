import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export type AuditInput = C.RealEntrypointAuditInput;
type Seam = C.SeamEntrypointContract;
export type Inv = C.ProductionEntrypointRecord;
type Trace = C.SeamExecutionTrace;
type Target = C.EntrypointTargetKind;
type Code = C.RealEntrypointViolationCode;

export interface AuditScenario {
  readonly name: string;
  readonly mutate: (input: AuditInput) => AuditInput;
  readonly expectedCodes: ReadonlyArray<Code>;
}

export const TARGETS: ReadonlyArray<Target> = ["rust", "wasm", "ffi", "ts"];

export const codesOf = (v: C.RealEntrypointAuditVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

export const evaluateBoth = (
  input: AuditInput
): C.RealEntrypointAuditVerdict => {
  const verdict = C.evaluateRealEntrypointAudit(input);
  const raw = S.encodeSync(S.fromJsonString(C.RealEntrypointAuditInput))(input);
  assert.deepStrictEqual(C.evaluateRealEntrypointAuditJson(raw), verdict);
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.RealEntrypointAuditVerdict)(verdict))
  );
  return verdict;
};

const artifactFor = (target: Target, idx: number) => {
  if (target === "rust")
    return {
      modulePath: `rust/kcheck_${idx}/src/lib.rs`,
      artifactPath: `rust/target/release/libkcheck_${idx}.rlib`,
      symbol: `check_stream_${idx}`,
      callee: `kcheck_${idx}::check_stream_${idx}`,
    };
  if (target === "wasm")
    return {
      modulePath: `crates/engine_${idx}/src/wasm.rs`,
      artifactPath: `pkg/engine_${idx}_bg.wasm`,
      symbol: `wasm_eval_${idx}`,
      callee: `engine_${idx}.wasm_eval_${idx}`,
    };
  if (target === "ffi")
    return {
      modulePath: `crates/native_${idx}/src/ffi.rs`,
      artifactPath: `target/release/libnative_${idx}.so`,
      symbol: `ffi_verify_${idx}`,
      callee: `ffi_verify_${idx}`,
    };
  return {
    modulePath: `packages/core/src/contract/gate_${idx}.ts`,
    artifactPath: `packages/core/dist/contract/gate_${idx}.mjs`,
    symbol: `evaluateGate${idx}`,
    callee: `gate_${idx}#evaluateGate${idx}`,
  };
};

export const genCleanInput = (t: Tape): AuditInput => {
  const base = t.int(1, 50) * 10;
  const seams: Array<Seam> = [];
  const inventory: Array<Inv> = [];
  const traces: Array<Trace> = [];
  for (let i = 0; i < TARGETS.length; i += 1) {
    const target = Arr.getUnsafe(TARGETS, i);
    const id = base + i;
    const spec = artifactFor(target, id);
    const digest = C.sha256Digest(`${target}:${spec.artifactPath}:${id}`);
    const seam = `seam-${target}-${id}`;
    const minVectors = t.int(1, 5);
    const executedVectors = minVectors + t.int(0, 20);
    seams.push({
      seam,
      target,
      symbol: spec.symbol,
      modulePath: spec.modulePath,
      artifactPath: spec.artifactPath,
      expectedArtifactDigest: digest,
      minVectors,
    });
    inventory.push({
      target,
      symbol: spec.symbol,
      modulePath: spec.modulePath,
      artifactPath: spec.artifactPath,
      artifactDigest: digest,
      resolvedOriginPath: spec.modulePath,
      resolvedOriginSymbol: spec.symbol,
      exportChain: [spec.symbol],
      implementationMarker: "compiled-production",
      isTestOnly: false,
    });
    traces.push({
      seam,
      target,
      symbol: spec.symbol,
      artifactPath: spec.artifactPath,
      artifactDigest: digest,
      actualCallee: spec.callee,
      actualModulePath: spec.modulePath,
      calleeChain: [spec.callee],
      executedVectors,
      status: "executed",
    });
  }
  return {
    schemaVersion: C.REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
    seams,
    inventory,
    traces,
  };
};

const updateTrace0 = (
  input: AuditInput,
  fn: (t: Trace) => Trace
): AuditInput => ({
  ...input,
  traces: Arr.map(input.traces, (tr, i) => (i === 0 ? fn(tr) : tr)),
});

const updateInv0 = (input: AuditInput, fn: (r: Inv) => Inv): AuditInput => ({
  ...input,
  inventory: Arr.map(input.inventory, (r, i) => (i === 0 ? fn(r) : r)),
});

const updateSeam0 = (input: AuditInput, fn: (s: Seam) => Seam): AuditInput => ({
  ...input,
  seams: Arr.map(input.seams, (s, i) => (i === 0 ? fn(s) : s)),
});

export const realEntrypointAuditOps = {
  updateTrace0,
  updateInv0,
  updateSeam0,
};
