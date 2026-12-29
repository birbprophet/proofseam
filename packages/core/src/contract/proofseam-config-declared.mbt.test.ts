import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const TIMEOUT = 60_000;

const BAD_PATHS = [
  "",
  ".",
  "./a.json",
  "../a.json",
  "a/../b.json",
  "/abs/a.json",
  "C:/abs/a.json",
  "a\\b.json",
  "a//b.json",
  "a/b/",
  "a\u0000b.json",
  "a\nb.json",
  "a\u001fb.json",
  "a\u007fb.json",
  "-flag.json",
] as const;

const GOOD_PATHS = [
  "a.json",
  ".proofseam/boundary.json",
  ".github/contract-lock.json",
  "formal/trace-seams.json",
] as const;

it.effect(
  "decodes ProofseamConfig gates, contractLocks, and traceChecks strictly and fail-closed",
  () =>
    Effect.gen(function* () {
      assert.isTrue(Result.isSuccess(C.decodeProofseamConfig('{"version":1}')));
      const fullConfig = {
        version: 1,
        mode: "gate",
        gates: [
          { kind: "boundary", input: ".proofseam/boundary.json" },
          {
            kind: "seam-manifest",
            manifest: ".proofseam/seams.json",
            baseManifest: ".proofseam/base-seams.json",
          },
        ],
        contractLocks: [
          {
            manifest: ".github/contract-lock.json",
            baseManifest: ".proofseam/base-lock.json",
            observed: ".proofseam/observed.json",
          },
        ],
        traceChecks: {
          diffs: [
            {
              seam: "pool",
              refTrace: "traces/ref.jsonl",
              portTrace: "traces/port.jsonl",
              refEntry: "src/pool.ts",
              portEntry: "src/app.ts",
              tolerance: "ulp:2:f64",
              fieldTolerance: { "state.n": "exact" },
              minTicks: 1,
              maxTicks: 10,
              seed: 42,
              timeoutMs: 5000,
              auditTimeoutMs: 5000,
              requireStateRevisit: false,
              outReceipt: ".proofseam/pool.json",
              outVector: ".proofseam/pool-vec.json",
            },
          ],
          audits: [
            {
              manifest: "formal/trace-seams.json",
              receipts: [".proofseam/pool.json"],
              auditTimeoutMs: 5000,
            },
          ],
        },
      };
      assert.isTrue(
        Result.isSuccess(C.decodeProofseamConfig(JSON.stringify(fullConfig)))
      );

      const pathVerdict = yield* exhaustive({
        axes: {
          target: [
            "boundary.input",
            "seam.manifest",
            "seam.baseManifest",
            "lock.manifest",
            "lock.baseManifest",
            "lock.observed",
            "diff.refTrace",
            "diff.portTrace",
            "diff.refEntry",
            "diff.portEntry",
            "diff.negativeControlTrace",
            "diff.negativeControlEntry",
            "diff.outReceipt",
            "diff.outVector",
            "audit.manifest",
            "audit.receipt",
          ] as const,
          candidate: [...BAD_PATHS, ...GOOD_PATHS],
        },
        prop: ({ target, candidate }) =>
          Effect.sync(() => {
            const good = Arr.contains(GOOD_PATHS, candidate);
            const configFor = () => {
              switch (target) {
                case "boundary.input":
                  return {
                    version: 1,
                    gates: [{ kind: "boundary", input: candidate }],
                  };
                case "seam.manifest":
                  return {
                    version: 1,
                    gates: [{ kind: "seam-manifest", manifest: candidate }],
                  };
                case "seam.baseManifest":
                  return {
                    version: 1,
                    gates: [
                      {
                        kind: "seam-manifest",
                        manifest: "s.json",
                        baseManifest: candidate,
                      },
                    ],
                  };
                case "lock.manifest":
                  return {
                    version: 1,
                    contractLocks: [{ manifest: candidate }],
                  };
                case "lock.baseManifest":
                  return {
                    version: 1,
                    contractLocks: [
                      { manifest: "l.json", baseManifest: candidate },
                    ],
                  };
                case "lock.observed":
                  return {
                    version: 1,
                    contractLocks: [
                      { manifest: "l.json", observed: candidate },
                    ],
                  };
                case "diff.refTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: candidate,
                          portTrace: "p.jsonl",
                        },
                      ],
                    },
                  };
                case "diff.portTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: candidate,
                        },
                      ],
                    },
                  };
                case "diff.refEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          refEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.portEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          portEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.negativeControlTrace":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          negativeControlTrace: candidate,
                        },
                      ],
                    },
                  };
                case "diff.negativeControlEntry":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          negativeControlCmd: "node neg.js",
                          negativeControlEntry: candidate,
                        },
                      ],
                    },
                  };
                case "diff.outReceipt":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          outReceipt: candidate,
                        },
                      ],
                    },
                  };
                case "diff.outVector":
                  return {
                    version: 1,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "s",
                          refTrace: "r.jsonl",
                          portTrace: "p.jsonl",
                          outVector: candidate,
                        },
                      ],
                    },
                  };
                case "audit.manifest":
                  return {
                    version: 1,
                    traceChecks: { audits: [{ manifest: candidate }] },
                  };
                case "audit.receipt":
                  return {
                    version: 1,
                    traceChecks: {
                      audits: [{ manifest: "m.json", receipts: [candidate] }],
                    },
                  };
              }
            };
            const res = C.decodeProofseamConfig(JSON.stringify(configFor()));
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

      const invalidRaws: ReadonlyArray<readonly [string, string]> = [
        ["empty-gates", '{"version":1,"gates":[]}'],
        ["empty-locks", '{"version":1,"contractLocks":[]}'],
        ["empty-trace", '{"version":1,"traceChecks":{}}'],
        ["empty-diffs", '{"version":1,"traceChecks":{"diffs":[]}}'],
        ["empty-audits", '{"version":1,"traceChecks":{"audits":[]}}'],
        [
          "dup-boundary",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json"},{"kind":"boundary","input":"a.json"}]}',
        ],
        [
          "dup-seam",
          '{"version":1,"gates":[{"kind":"seam-manifest","manifest":"s.json"},{"kind":"seam-manifest","manifest":"s.json"}]}',
        ],
        [
          "dup-lock",
          '{"version":1,"contractLocks":[{"manifest":"l.json"},{"manifest":"l.json"}]}',
        ],
        [
          "dup-diff",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"x","refTrace":"r.jsonl","portTrace":"p.jsonl"},{"seam":"x","refTrace":"r2.jsonl","portTrace":"p2.jsonl"}]}}',
        ],
        [
          "dup-audit",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json"},{"manifest":"m.json"}]}}',
        ],
        [
          "dup-receipt",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","receipts":["r.json","r.json"]}]}}',
        ],
        [
          "excess-gate",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json","extra":true}]}',
        ],
        [
          "excess-lock",
          '{"version":1,"contractLocks":[{"manifest":"l.json","extra":1}]}',
        ],
        [
          "excess-trace",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json"}],"extra":1}}',
        ],
        [
          "excess-diff",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","extra":1}]}}',
        ],
        [
          "excess-audit",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","extra":1}]}}',
        ],
        ["proto-top", '{"version":1,"__proto__":{"polluted":true}}'],
        [
          "proto-nested",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json","__proto__":{"a":1}}]}',
        ],
        [
          "ctor-nested",
          '{"version":1,"contractLocks":[{"manifest":"l.json","constructor":{}}]}',
        ],
        [
          "prototype-nested",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","prototype":{}}]}}',
        ],
        [
          "diff-missing-ref",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","portTrace":"p.jsonl"}]}}',
        ],
        [
          "diff-both-ref",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","refCmd":"cmd","portTrace":"p.jsonl"}]}}',
        ],
        [
          "diff-both-port",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","portCmd":"cmd"}]}}',
        ],
        [
          "diff-both-neg",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","negativeControlTrace":"n.jsonl","negativeControlCmd":"cmd"}]}}',
        ],
        [
          "diff-neg-entry-alone",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","negativeControlEntry":"e.ts"}]}}',
        ],
        [
          "diff-float32-exact",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","float32":true,"tolerance":"exact"}]}}',
        ],
        [
          "diff-bad-tol",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","tolerance":"ulp:01"}]}}',
        ],
        [
          "diff-bad-tol-abs",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","tolerance":"abs:-1"}]}}',
        ],
        [
          "diff-empty-ftol",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","fieldTolerance":{}}]}}',
        ],
        [
          "diff-bad-ftol-key",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","fieldTolerance":{"a,b":"exact"}}]}}',
        ],
        [
          "diff-min-gt-max",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","minTicks":5,"maxTicks":2}]}}',
        ],
        [
          "diff-same-out",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","outReceipt":"o.json","outVector":"o.json"}]}}',
        ],
        [
          "diff-timeout-zero",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","auditTimeoutMs":0}]}}',
        ],
        [
          "diff-timeout-big",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refTrace":"r.jsonl","portTrace":"p.jsonl","auditTimeoutMs":3600001}]}}',
        ],
        [
          "audit-timeout-zero",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","auditTimeoutMs":0}]}}',
        ],
        [
          "diff-blank-cmd",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"s","refCmd":"   ","portTrace":"p.jsonl"}]}}',
        ],
        [
          "dup-json-key",
          '{"version":1,"gates":[{"kind":"boundary","input":"a.json"}],"gates":[{"kind":"boundary","input":"b.json"}]}',
        ],
        [
          "diff-flag-seam",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"--help","refTrace":"r.jsonl","portTrace":"p.jsonl"}]}}',
        ],
        [
          "audit-flag-receipt",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","receipts":["--help"]}]}}',
        ],
        [
          "audit-empty-receipts",
          '{"version":1,"traceChecks":{"audits":[{"manifest":"m.json","receipts":[]}]}}',
        ],
        [
          "diff-dup-out-receipt",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"a","refTrace":"r.jsonl","portTrace":"p.jsonl","outReceipt":"result.json"},{"seam":"b","refTrace":"r2.jsonl","portTrace":"p2.jsonl","outReceipt":"result.json"}]}}',
        ],
        [
          "diff-dup-out-vector",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"a","refTrace":"r.jsonl","portTrace":"p.jsonl","outVector":"vec.json"},{"seam":"b","refTrace":"r2.jsonl","portTrace":"p2.jsonl","outVector":"vec.json"}]}}',
        ],
        [
          "diff-cross-out-receipt-vector",
          '{"version":1,"traceChecks":{"diffs":[{"seam":"a","refTrace":"r.jsonl","portTrace":"p.jsonl","outReceipt":"shared.json"},{"seam":"b","refTrace":"r2.jsonl","portTrace":"p2.jsonl","outVector":"shared.json"}]}}',
        ],
      ];
      for (const [label, raw] of invalidRaws) {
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

      const validTols = [
        "exact",
        "abs:0.01",
        "abs:1e-6",
        "ulp:0",
        "ulp:4",
        "ulp:2:f32",
        "ulp:3:f64",
      ] as const;
      const tolVerdict = yield* checkTape({
        seed: 0x347_0001,
        runs: 30,
        gen: (t) => ({
          tol: t.pick(validTols) ?? "exact",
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
  TIMEOUT
);
