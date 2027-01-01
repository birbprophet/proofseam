import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";

import { checkTapeRuns } from "../tape-replay.fake.ts";
import { FAULTS, MALFORMED_JSON } from "./abi-schema-digest/faults.fake.ts";
import {
  codesOf,
  evaluateChecked,
  genValidInput,
  type Input,
} from "./abi-schema-digest/fixtures.fake.ts";

describe("Cross-Language ABI & Config-Schema Digest Seam MBT", () => {
  it.effect(
    "accepts parity-aligned heterogeneous targets with permutation-invariant digests",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_1001,
          runs: 40,
          gen: genValidInput,
          prop: (input) =>
            Effect.sync(() => {
              const base = evaluateChecked(input);
              assert.isTrue(base.accepted, JSON.stringify(base.findings));
              assert.strictEqual(
                base.checkedTargets.length,
                input.requiredTargets.length
              );
              const reversed: Input = {
                ...input,
                requiredTargets: [...input.requiredTargets].reverse(),
                certifiedArtifacts: [...input.certifiedArtifacts].reverse(),
                targets: Arr.map([...input.targets].reverse(), (tm) => ({
                  ...tm,
                  structs: [...tm.structs].reverse(),
                  errorCodes: [...tm.errorCodes].reverse(),
                  domainTags: [...tm.domainTags].reverse(),
                  configBounds: [...tm.configBounds].reverse(),
                })),
                canonical: {
                  structs: [...input.canonical.structs].reverse(),
                  errorCodes: [...input.canonical.errorCodes].reverse(),
                  domainTags: [...input.canonical.domainTags].reverse(),
                  configBounds: [...input.canonical.configBounds].reverse(),
                },
              };
              const perm = evaluateChecked(reversed);
              assert.deepStrictEqual(perm, base);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "fails closed with exact witnesses across every ABI, error, domain-tag, config-bound, and artifact fault",
    () =>
      checkTapeRuns({
        seed: 0x0286_1002,
        runs: FAULTS.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          fault: Arr.getUnsafe(FAULTS, run % FAULTS.length),
        }),
        prop: ({ input, fault }) =>
          Effect.sync(() => {
            const v = evaluateChecked(fault.mutate(input));
            assert.isFalse(
              v.accepted,
              `fault ${fault.name} was unexpectedly accepted`
            );
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...fault.expectedCodes], Order.String),
              `fault ${fault.name}: ${JSON.stringify(v.findings)}`
            );
            for (const f of v.findings) {
              assert.isAbove(f.target.length, 0);
              assert.isAbove(f.artifact.length, 0);
              assert.isAbove(f.field.length, 0);
              assert.isAbove(f.message.length, 0);
            }
          }),
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "produces deterministic verdictDigest for rejected inputs under target permutation",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_1003,
          runs: 25,
          gen: (t) => ({
            input: genValidInput(t),
            fault: Arr.getUnsafe(FAULTS, t.int(0, FAULTS.length - 1)),
          }),
          prop: ({ input, fault }) =>
            Effect.sync(() => {
              const mutated = fault.mutate(input);
              const v1 = evaluateChecked(mutated);
              const v2 = evaluateChecked({
                ...mutated,
                requiredTargets: [...mutated.requiredTargets].reverse(),
                certifiedArtifacts: [...mutated.certifiedArtifacts].reverse(),
                targets: [...mutated.targets].reverse(),
              });
              assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
              assert.deepStrictEqual(v1.findings, v2.findings);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "refuses malformed, duplicate-key, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0286_1004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const raw = JSON.stringify(input);
            const v = C.evaluateAbiSchemaDigestJson(corrupt(raw));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    { timeout: 30_000 }
  );
});
