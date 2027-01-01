import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type { MintedAntiTheaterReceipt } from "@proofseam/core/verifier/anti-theater-mint";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  attributeMint,
  bindMint,
  MINT_BINDINGS,
  type MintAttribution,
} from "../../cli/src/mint-binding.ts";

const fixture = (pick: number, salt: number) => {
  const binding = MINT_BINDINGS[pick % MINT_BINDINGS.length];
  assert.isDefined(binding);
  const specHash = C.sha256Digest(`spec-${String(salt)}`);
  const artifactDigest = C.sha256Digest(`artifact-${String(salt)}`);
  const { artifactPath, ...named } = binding;
  const policy = C.makeVerificationPolicy({
    maxTcbLoc: 2200,
    leanDeps: [],
    sandboxMode: "strict",
    allowAxioms: [],
    vacuityMode: "refute-vacuous",
  });
  assert.match(
    artifactPath,
    /(?:\/(?:lean-ts-conformance|conformance)|\.(?:jsonl|ndjson))$/u
  );
  const minted: MintedAntiTheaterReceipt = {
    schemaVersion: "anti-theater-mint/1",
    ...named,
    specHash,
    policyDigest: policy.policyDigest,
    nodes: ["a", "b", "c", "d"],
    assay: {
      moduleName: binding.moduleName,
      specHash,
      reports: [
        {
          target: binding.target,
          verdict: "sound",
          total: 3,
          killed: 3,
          holes: 0,
          untested: 0,
          equivalent: 0,
          timedOut: 0,
          stillborn: 0,
          holeMessages: [],
          warnings: [],
        },
      ],
      emission: {
        entry: binding.entry,
        seed: binding.seed,
        artifactDigest,
        outputDigest: artifactDigest,
      },
    },
    receipt: {
      premise: [0],
      witness: 0,
      kind: "universal",
      surface: {
        productionEntries: [0],
        calls: [[0, 1]],
        verifiedFunction: 1,
        verifiedOutputField: 2,
        flows: [[2, 3]],
        liveSinks: [3],
      },
      ratio: { mutantsKilled: 3, mutantsTotal: 3, minPct: 100 },
      observed: "proven",
      claimed: "proven",
      ledger: { entries: [], differentialWitnesses: [], humanSignOffs: [] },
      source: "kernel",
      replayDigest: specHash,
      baseHash: specHash,
      headHash: specHash,
    },
    seal: `hmac-sha256:${Str.repeat(64)("a")}`,
  };
  const kernel: C.VerificationReceipt = {
    moduleName: binding.moduleName,
    specHash,
    backend: "lean4",
    toolchain: "lean",
    tcbLoc: 1,
    deBruijnBudgetLoc: 2200,
    theoremCount: 1,
    claims: [{ name: "t", status: "proven", evidence: "kernel" }],
    policy,
  };
  const input: MintAttribution = { binding, artifactDigest, kernel: [kernel] };
  return { input, minted, kernel };
};

it.effect(
  "attributes a mint only to its binding, kernel receipt, and committed artifact",
  () =>
    Effect.gen(function* () {
      assert.isAbove(MINT_BINDINGS.length, 1);
      assert.strictEqual(
        new Set(Arr.map(MINT_BINDINGS, (b) => b.target)).size,
        MINT_BINDINGS.length
      );
      const verdict = yield* checkTape({
        seed: 0x185b_0005,
        runs: 60,
        gen: (t) => ({ pick: t.int(0, 9), salt: t.int(0, 0xffff) }),
        prop: ({ pick, salt }) =>
          Effect.sync(() => {
            const { input, minted, kernel } = fixture(pick, salt);
            const drift = C.sha256Digest(`drift-${String(salt)}`);
            const reason = (
              i: Partial<MintAttribution>,
              m: Partial<MintedAntiTheaterReceipt> = {}
            ) => {
              const r = bindMint({
                ...input,
                ...i,
                minted: { ...minted, ...m },
              });
              return Result.isFailure(r) ? r.failure : "ok";
            };
            assert.strictEqual(reason({}), "ok");
            for (const patch of [
              { moduleName: "other" },
              { target: "other" },
              { theorem: "other" },
              { entry: "other" },
              { seed: minted.seed + 1 },
            ])
              assert.match(reason({}, patch), /does not match its binding/u);
            for (const receipts of [
              [],
              [kernel, kernel],
              [{ ...kernel, moduleName: "other" }],
            ])
              assert.match(
                reason({ kernel: receipts }),
                /expected 1 kernel receipt/u
              );
            assert.match(
              reason({ kernel: [{ ...kernel, specHash: drift }] }),
              /spec hash differs/u
            );
            assert.match(
              reason({}, { policyDigest: drift }),
              /policy differs/u
            );
            assert.match(
              reason({ artifactDigest: drift }),
              /committed artifact/u
            );
            for (const forged of [minted, undefined, { ...minted, extra: 1 }])
              assert.isTrue(
                Result.isFailure(attributeMint({ ...input, minted: forged }))
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
