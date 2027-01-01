import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  BAD_PATHS,
  FULL_CONFIG,
  GOOD_PATHS,
  INVALID_RAWS,
  PATH_TARGETS,
  proofseamConfigOps,
  VALID_TOLS,
} from "./proofseam-config-declared/fixtures.fake.ts";

const { configForPathTarget } = proofseamConfigOps;

it.effect(
  "decodes ProofseamConfig gates, contractLocks, and traceChecks strictly and fail-closed",
  () =>
    Effect.gen(function* () {
      assert.isTrue(Result.isSuccess(C.decodeProofseamConfig('{"version":1}')));
      assert.isTrue(
        Result.isSuccess(C.decodeProofseamConfig(JSON.stringify(FULL_CONFIG)))
      );

      const pathVerdict = yield* exhaustive({
        axes: {
          target: PATH_TARGETS,
          candidate: [...BAD_PATHS, ...GOOD_PATHS],
        },
        prop: ({ target, candidate }) =>
          Effect.sync(() => {
            const good = Arr.contains(GOOD_PATHS, candidate);
            const res = C.decodeProofseamConfig(
              JSON.stringify(configForPathTarget(target, candidate))
            );
            assert.strictEqual(
              Result.isSuccess(res),
              good,
              `${target}:${JSON.stringify(candidate)}`
            );
          }),
      });
      assert.strictEqual(
        pathVerdict._tag,
        "Passed",
        JSON.stringify(pathVerdict)
      );

      for (const [label, raw] of INVALID_RAWS) {
        const res = C.decodeProofseamConfig(raw);
        assert.isTrue(Result.isFailure(res), `${label}: ${raw}`);
      }

      const strictOpts = { onExcessProperty: "error" } as const;
      assert.isTrue(
        Result.isFailure(
          S.decodeResult(C.TraceDiffCheckConfig)(
            {
              seam: "s",
              refTrace: "r.jsonl",
              portTrace: "p.jsonl",
              outReceipt: "o.json",
              outVector: "o.json",
            },
            strictOpts
          )
        ),
        "TraceDiffCheckConfig must reject outReceipt === outVector"
      );
      const decodeObj = S.decodeUnknownResult(C.ProofseamConfig);
      const ftCtor: Record<string, string> = {};
      Object.defineProperty(ftCtor, "constructor", {
        value: "exact",
        enumerable: true,
        configurable: true,
        writable: true,
      });
      assert.isTrue(
        Result.isFailure(
          decodeObj(
            {
              version: 1,
              traceChecks: {
                diffs: [
                  {
                    seam: "pool",
                    refTrace: "r.jsonl",
                    portTrace: "p.jsonl",
                    fieldTolerance: ftCtor,
                  },
                ],
              },
            },
            strictOpts
          )
        ),
        "fieldTolerance constructor key must fail"
      );

      const gatesWithSymbol: Array<object> = [
        { kind: "boundary", input: "a.json" },
      ];
      Object.defineProperty(gatesWithSymbol, Symbol("extra"), {
        value: 1,
        enumerable: true,
        configurable: true,
      });
      assert.isTrue(
        Result.isFailure(
          decodeObj({ version: 1, gates: gatesWithSymbol }, strictOpts)
        ),
        "gates array with own symbol property must fail"
      );

      const gatesWithLoop: Array<object> & { loop?: object } = [
        { kind: "boundary", input: "a.json" },
      ];
      gatesWithLoop.loop = gatesWithLoop;
      assert.isTrue(
        Result.isFailure(
          decodeObj({ version: 1, gates: gatesWithLoop }, strictOpts)
        ),
        "gates array with circular extra property must fail without throwing"
      );

      let gatesGetterInvoked = false;
      const objWithGatesGetter = { version: 1 };
      Object.defineProperty(objWithGatesGetter, "gates", {
        get() {
          gatesGetterInvoked = true;
          return gatesWithLoop;
        },
        enumerable: true,
        configurable: true,
      });
      const gatesGetterRes = decodeObj(objWithGatesGetter, strictOpts);
      assert.isTrue(
        Result.isFailure(gatesGetterRes),
        "gates accessor property must fail closed"
      );
      if (Result.isFailure(gatesGetterRes))
        assert.include(
          String(gatesGetterRes.failure),
          "unsupported accessor property"
        );
      assert.isFalse(
        gatesGetterInvoked,
        "gates getter must not be invoked by ProofseamConfig decoding"
      );

      let fieldToleranceGetterInvoked = false;
      const diffWithFieldToleranceGetter = {
        seam: "pool",
        refTrace: "r.jsonl",
        portTrace: "p.jsonl",
      };
      Object.defineProperty(diffWithFieldToleranceGetter, "fieldTolerance", {
        get() {
          fieldToleranceGetterInvoked = true;
          return ftCtor;
        },
        enumerable: true,
        configurable: true,
      });
      const fieldToleranceGetterRes = decodeObj(
        {
          version: 1,
          traceChecks: { diffs: [diffWithFieldToleranceGetter] },
        },
        strictOpts
      );
      assert.isTrue(
        Result.isFailure(fieldToleranceGetterRes),
        "fieldTolerance accessor property must fail closed"
      );
      if (Result.isFailure(fieldToleranceGetterRes))
        assert.include(
          String(fieldToleranceGetterRes.failure),
          "unsupported accessor property"
        );
      assert.isFalse(
        fieldToleranceGetterInvoked,
        "fieldTolerance getter must not be invoked by ProofseamConfig decoding"
      );

      const gatesWithProtoKey: Array<object> = [
        { kind: "boundary", input: "a.json" },
      ];
      Object.defineProperty(gatesWithProtoKey, "prototype", {
        value: {},
        enumerable: true,
        configurable: true,
      });
      assert.isTrue(
        Result.isFailure(
          decodeObj({ version: 1, gates: gatesWithProtoKey }, strictOpts)
        ),
        "gates array with own prototype key must fail"
      );

      const objCycle = { version: 1 };
      Object.defineProperty(objCycle, "self", {
        value: objCycle,
        enumerable: true,
        configurable: true,
      });
      assert.isTrue(
        Result.isFailure(decodeObj(objCycle, strictOpts)),
        "cyclic object must fail without throwing"
      );

      type Nested = { readonly leaf: number } | { readonly child: Nested };
      let deep: Nested = { leaf: 1 };
      for (let i = 0; i < 70; i += 1) deep = { child: deep };
      assert.isTrue(
        Result.isFailure(decodeObj({ version: 1, extra: deep }, strictOpts)),
        "excessive nesting depth must fail without throwing"
      );

      const tolVerdict = yield* checkTape({
        seed: 0x347_0001,
        runs: 30,
        gen: (t) => ({
          tol: t.pick(VALID_TOLS) ?? "exact",
          float32: t.int(0, 1) === 1,
        }),
        prop: ({ tol, float32 }) =>
          Effect.sync(() => {
            const res = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                traceChecks: {
                  diffs: [
                    {
                      seam: "s",
                      refTrace: "r.jsonl",
                      portTrace: "p.jsonl",
                      tolerance: tol,
                      float32,
                    },
                  ],
                },
              })
            );
            const expected = !float32 || Str.startsWith("ulp:")(tol);
            assert.strictEqual(
              Result.isSuccess(res),
              expected,
              `${tol}/${String(float32)}`
            );
          }),
      });
      assert.strictEqual(tolVerdict._tag, "Passed", JSON.stringify(tolVerdict));
    }),
  { timeout: 60_000 }
);
