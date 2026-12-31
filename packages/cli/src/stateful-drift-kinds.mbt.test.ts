import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { runCli } from "./index.ts";
import { statefulDrift } from "./stateful-drift.ts";

const CASES = [
  "keyedPass",
  "keyedSiblingBleed",
  "keyedAmbiguousTarget",
  "keyedMissingMap",
  "keyedValidNegCtrl",
  "keyedVacuousNegCtrl",
  "latchedPass",
  "latchedPassWithReset",
  "latchedDrift",
  "latchedUnlatchWithoutReset",
  "latchedValidNegCtrl",
  "latchedVacuousNegCtrl",
] as const;

type CaseKind = (typeof CASES)[number];

const buildInput = (kind: CaseKind, id: number): S.Json => {
  const seamId = `seam-${kind}-${String(id)}`;
  switch (kind) {
    case "keyedPass":
      return {
        kind: "keyed-isolation",
        seamId,
        keyMapPath: "balls",
        initialState: { balls: { a: { x: id }, b: { x: 100 } } },
        steps: [
          {
            targetKey: "a",
            event: { op: "move", dx: 1 },
            state: { balls: { a: { x: id + 1 }, b: { x: 100 } } },
          },
        ],
      };
    case "keyedSiblingBleed":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: { x: id }, b: { x: 100 } },
        steps: [
          {
            targetKey: "a",
            event: { op: "move" },
            state: { a: { x: id + 1 }, b: { x: 101 } },
          },
        ],
      };
    case "keyedAmbiguousTarget":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: { x: id }, b: { x: 100 } },
        steps: [
          {
            targetKey: "a",
            event: { targetKey: "b" },
            state: { a: { x: id + 1 }, b: { x: 100 } },
          },
        ],
      };
    case "keyedMissingMap":
      return {
        kind: "keyed-isolation",
        seamId,
        keyMapPath: "balls",
        initialState: { balls: { a: 1, b: 2 } },
        steps: [{ targetKey: "a", event: {}, state: {} }],
      };
    case "keyedValidNegCtrl":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: id, b: 50 },
        steps: [{ targetKey: "a", event: "step", state: { a: id + 1, b: 50 } }],
        negativeControl: {
          step: { targetKey: "a", event: "bleed", state: { a: id + 2, b: 51 } },
        },
      };
    case "keyedVacuousNegCtrl":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: id, b: 50 },
        steps: [{ targetKey: "a", event: "step", state: { a: id + 1, b: 50 } }],
        negativeControl: {
          step: { targetKey: "a", event: "safe", state: { a: id + 2, b: 50 } },
        },
      };
    case "latchedPass":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: false, finishTick: null, sub: 0 },
        steps: [
          {
            event: "cross",
            state: { finished: true, finishTick: id, sub: 1 },
          },
          {
            event: "substep",
            state: { finished: true, finishTick: id, sub: 2 },
          },
        ],
      };
    case "latchedPassWithReset":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "paths", paths: ["rank", "finishTick"] },
        resetEvent: { op: "field", path: "type", value: "reset" },
        initialState: { finished: false, finishTick: null, rank: null },
        steps: [
          {
            event: { type: "cross" },
            state: { finished: true, finishTick: id, rank: 1 },
          },
          {
            event: { type: "substep" },
            state: { finished: true, finishTick: id, rank: 1 },
          },
          {
            event: { type: "reset" },
            state: { finished: false, finishTick: null, rank: null },
          },
          {
            event: { type: "cross" },
            state: { finished: true, finishTick: id + 5, rank: 2 },
          },
        ],
      };
    case "latchedDrift":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: false, finishTick: null },
        steps: [
          { event: "cross", state: { finished: true, finishTick: id } },
          { event: "substep", state: { finished: true, finishTick: id + 1 } },
        ],
      };
    case "latchedUnlatchWithoutReset":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        resetEvent: { op: "eq", value: "explicit-reset" },
        initialState: { finished: true, finishTick: id },
        steps: [
          { event: "other", state: { finished: false, finishTick: null } },
        ],
      };
    case "latchedValidNegCtrl":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: true, finishTick: id },
        steps: [{ event: "sub", state: { finished: true, finishTick: id } }],
        negativeControl: {
          step: {
            event: "overwrite",
            state: { finished: true, finishTick: id + 1 },
          },
        },
      };
    case "latchedVacuousNegCtrl":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: true, finishTick: id },
        steps: [{ event: "sub", state: { finished: true, finishTick: id } }],
        negativeControl: {
          step: { event: "noop", state: { finished: true, finishTick: id } },
        },
      };
  }
};

const expected = (
  kind: CaseKind
): {
  readonly exitCode: number;
  readonly verdict: C.GateVerdict["verdict"];
} => {
  switch (kind) {
    case "keyedPass":
    case "keyedValidNegCtrl":
    case "latchedPass":
    case "latchedPassWithReset":
    case "latchedValidNegCtrl":
      return { exitCode: 0, verdict: "PASS_SEALED" };
    case "keyedVacuousNegCtrl":
    case "latchedVacuousNegCtrl":
      return { exitCode: 2, verdict: "VACUOUS_CHECK" };
    case "keyedSiblingBleed":
    case "keyedAmbiguousTarget":
    case "keyedMissingMap":
    case "latchedDrift":
    case "latchedUnlatchWithoutReset":
      return { exitCode: 2, verdict: "IMPL_VIOLATION" };
  }
};

it.live(
  "CLI gate stateful-drift evaluates keyed-isolation and latched-property with negative controls, strict JSON, and known-violations",
  () =>
    Effect.gen(function* () {
      const seen = new Set<CaseKind>();
      const dir = fs.mkdtempSync(
        path.join(fs.realpathSync(os.tmpdir()), "ps-drift-kinds-")
      );
      try {
        const writeRaw = (name: string, body: string) => {
          const full = path.join(dir, name);
          fs.writeFileSync(full, body, "utf8");
          return full;
        };
        const verdict = yield* checkTape({
          seed: 0x563_2001,
          runs: 36,
          gen: (t) => ({
            kind: t.pick(CASES) ?? "keyedPass",
            id: t.int(1, 25),
          }),
          prop: ({ kind, id }) =>
            Effect.gen(function* () {
              seen.add(kind);
              const file = writeRaw(
                `${kind}-${String(id)}.json`,
                C.canonicalJson(buildInput(kind, id))
              );
              const res = yield* runCli([
                "gate",
                "stateful-drift",
                file,
                "--json",
              ]).pipe(Effect.provide(NodeServices.layer));
              const exp = expected(kind);
              assert.strictEqual(res.exitCode, exp.exitCode, kind);
              assert.isTrue(S.is(C.GateVerdict)(res.gate?.verdict), kind);
              if (S.is(C.GateVerdict)(res.gate?.verdict)) {
                assert.strictEqual(res.gate.verdict.verdict, exp.verdict, kind);
                if (res.gate.verdict.verdict === "PASS_SEALED") {
                  assert.strictEqual(res.gate.verdict.rung, "Differential");
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...CASES]);

        const dupFile = writeRaw(
          "dup.json",
          '{"kind":"keyed-isolation","kind":"keyed-isolation","seamId":"s","initialState":{"a":1},"steps":[{"targetKey":"a","event":{},"state":{"a":2}}]}'
        );
        const dupRes = yield* runCli([
          "gate",
          "stateful-drift",
          dupFile,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(dupRes.exitCode, 1);
        assert.strictEqual(dupRes.gate?.error?.code, "schema");

        const protoFile = writeRaw(
          "proto.json",
          '{"__proto__":{"polluted":true},"kind":"keyed-isolation","seamId":"s","initialState":{"a":1,"b":2},"steps":[{"targetKey":"a","event":{},"state":{"a":2,"b":2}}]}'
        );
        const protoRes = yield* runCli([
          "gate",
          "stateful-drift",
          protoFile,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(protoRes.exitCode, 1);
        assert.isTrue(S.is(C.GateVerdict)(protoRes.gate?.verdict));
        if (
          S.is(C.GateVerdict)(protoRes.gate?.verdict) &&
          protoRes.gate.verdict.verdict === "INFRA_ERROR"
        ) {
          assert.include(
            protoRes.gate.verdict.reason,
            "prototype-polluting key in input"
          );
        } else {
          assert.fail("expected INFRA_ERROR for proto-polluted input");
        }

        const protoNegFile = writeRaw(
          "proto-neg.json",
          '{"kind":"keyed-isolation","seamId":"s","initialState":{"a":1,"b":2},"steps":[{"targetKey":"a","event":{},"state":{"a":2,"b":2}}],"negativeControl":{"__proto__":{"bad":1},"step":{"targetKey":"a","event":{},"state":{"a":2,"b":3}}}}'
        );
        const protoNegRes = yield* runCli([
          "gate",
          "stateful-drift",
          protoNegFile,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(protoNegRes.exitCode, 1);
        assert.isTrue(S.is(C.GateVerdict)(protoNegRes.gate?.verdict));
        if (
          S.is(C.GateVerdict)(protoNegRes.gate?.verdict) &&
          protoNegRes.gate.verdict.verdict === "INFRA_ERROR"
        ) {
          assert.include(
            protoNegRes.gate.verdict.reason,
            "prototype-polluting key in negativeControl"
          );
        } else {
          assert.fail(
            "expected INFRA_ERROR for proto-polluted negativeControl"
          );
        }

        const p1 = writeRaw(
          "latch-order-1.json",
          C.canonicalJson(buildInput("latchedPassWithReset", 7))
        );
        const p2 = writeRaw(
          "latch-order-2.json",
          C.canonicalJson({
            kind: "latched-property",
            seamId: "seam-latchedPassWithReset-7",
            predicate: { op: "eq", path: "finished", value: true },
            projection: { kind: "paths", paths: ["finishTick", "rank"] },
            resetEvent: { op: "field", path: "type", value: "reset" },
            initialState: { finished: false, finishTick: null, rank: null },
            steps: [
              {
                event: { type: "cross" },
                state: { finished: true, finishTick: 7, rank: 1 },
              },
              {
                event: { type: "substep" },
                state: { finished: true, finishTick: 7, rank: 1 },
              },
              {
                event: { type: "reset" },
                state: { finished: false, finishTick: null, rank: null },
              },
              {
                event: { type: "cross" },
                state: { finished: true, finishTick: 12, rank: 2 },
              },
            ],
          })
        );
        const [r1, r2] = yield* Effect.all(
          [
            runCli(["gate", "stateful-drift", p1, "--json"]),
            runCli(["gate", "stateful-drift", p2, "--json"]),
          ],
          { concurrency: 1 }
        ).pipe(Effect.provide(NodeServices.layer));
        assert.isTrue(S.is(C.GateVerdict)(r1.gate?.verdict));
        assert.isTrue(S.is(C.GateVerdict)(r2.gate?.verdict));
        if (
          S.is(C.GateVerdict)(r1.gate?.verdict) &&
          S.is(C.GateVerdict)(r2.gate?.verdict) &&
          r1.gate.verdict.verdict === "PASS_SEALED" &&
          r2.gate.verdict.verdict === "PASS_SEALED"
        ) {
          assert.strictEqual(
            r1.gate.verdict.baseSolidSpecHash,
            r2.gate.verdict.baseSolidSpecHash
          );
        }

        const violFile = writeRaw(
          "kv-viol.json",
          C.canonicalJson(buildInput("keyedSiblingBleed", 9))
        );
        const violRes = yield* runCli([
          "gate",
          "stateful-drift",
          violFile,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(violRes.exitCode, 2);
        assert.isTrue(S.is(C.GateVerdict)(violRes.gate?.verdict));
        if (
          S.is(C.GateVerdict)(violRes.gate?.verdict) &&
          violRes.gate.verdict.verdict === "IMPL_VIOLATION"
        ) {
          const kvFile = writeRaw(
            "known.json",
            JSON.stringify({
              entries: [
                {
                  seamId: "seam-keyedSiblingBleed-9",
                  owner: "clonkers",
                  reason: "tracked sibling bleed",
                  witnessHash:
                    violRes.gate.verdict.counterexample.witnessDigest,
                },
              ],
            })
          );
          const pinned = yield* runCli([
            "gate",
            "stateful-drift",
            violFile,
            "--known-violations",
            kvFile,
            "--json",
          ]).pipe(Effect.provide(NodeServices.layer));
          assert.strictEqual(pinned.exitCode, 0);
          assert.isTrue(pinned.gate?.ok);
        }

        const vacuousLatchFile = writeRaw(
          "vacuous-latch.json",
          JSON.stringify({
            kind: "latched-property",
            seamId: "vac-latch",
            predicate: { op: "eq", path: "done", value: true },
            projection: { kind: "path", path: "v" },
            initialState: { done: false, v: 0 },
            steps: [{ event: "end", state: { done: true, v: 1 } }],
          })
        );
        const vacuousLatchRes = yield* runCli([
          "gate",
          "stateful-drift",
          vacuousLatchFile,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(vacuousLatchRes.exitCode, 2);
        assert.isTrue(S.is(C.GateVerdict)(vacuousLatchRes.gate?.verdict));
        if (S.is(C.GateVerdict)(vacuousLatchRes.gate?.verdict)) {
          assert.strictEqual(
            vacuousLatchRes.gate.verdict.verdict,
            "VACUOUS_CHECK"
          );
        }

        const badNegControls: ReadonlyArray<{
          readonly name: string;
          readonly raw: string;
        }> = [
          {
            name: "keyed-unknown-target",
            raw: JSON.stringify({
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1, b: 2 },
              steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
              negativeControl: {
                step: { targetKey: "c", event: {}, state: { a: 2, b: 2 } },
              },
            }),
          },
          {
            name: "keyed-single-key",
            raw: JSON.stringify({
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1, b: 2 },
              steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
              negativeControl: {
                initialState: { a: 1 },
                steps: [{ targetKey: "a", event: {}, state: { a: 2 } }],
              },
            }),
          },
          {
            name: "keyed-ctor-target",
            raw: JSON.stringify({
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1, b: 2 },
              steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
              negativeControl: {
                step: {
                  targetKey: "constructor",
                  event: {},
                  state: { a: 2, b: 2 },
                },
              },
            }),
          },
          {
            name: "keyed-nested-proto",
            raw: '{"kind":"keyed-isolation","seamId":"s","initialState":{"a":1,"b":2},"steps":[{"targetKey":"a","event":{},"state":{"a":2,"b":2}}],"negativeControl":{"step":{"targetKey":"a","event":{},"state":{"a":2,"b":2,"__proto__":{"bad":1}}}}}',
          },
          {
            name: "latched-missing-proj",
            raw: JSON.stringify({
              kind: "latched-property",
              seamId: "s",
              predicate: { op: "eq", path: "done", value: true },
              projection: { kind: "path", path: "tick" },
              initialState: { done: true, tick: 1 },
              steps: [{ event: "sub", state: { done: true, tick: 1 } }],
              negativeControl: {
                step: { event: "drop", state: { done: true } },
              },
            }),
          },
          {
            name: "latched-vacuous-ctrl",
            raw: JSON.stringify({
              kind: "latched-property",
              seamId: "s",
              predicate: { op: "eq", path: "done", value: true },
              projection: { kind: "path", path: "tick" },
              initialState: { done: true, tick: 1 },
              steps: [{ event: "sub", state: { done: true, tick: 1 } }],
              negativeControl: {
                initialState: { done: false, tick: 0 },
                steps: [{ event: "end", state: { done: true, tick: 1 } }],
              },
            }),
          },
          {
            name: "latched-nested-proto",
            raw: '{"kind":"latched-property","seamId":"s","predicate":{"op":"eq","path":"done","value":true},"projection":{"kind":"path","path":"tick"},"initialState":{"done":true,"tick":1},"steps":[{"event":"sub","state":{"done":true,"tick":1}}],"negativeControl":{"step":{"event":"bad","state":{"done":true,"tick":1,"constructor":{"x":1}}}}}',
          },
          {
            name: "keyed-malformed-suffix",
            raw: JSON.stringify({
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1, b: 2 },
              steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 2 } }],
              negativeControl: {
                steps: [
                  { event: 0, targetKey: "a", state: { a: 2, b: 3 } },
                  { event: 1, state: { a: 2, b: 3 } },
                ],
              },
            }),
          },
          {
            name: "latched-malformed-suffix",
            raw: JSON.stringify({
              kind: "latched-property",
              seamId: "s",
              predicate: { op: "eq", path: "done", value: true },
              projection: { kind: "path", path: "tick" },
              initialState: { done: true, tick: 1 },
              steps: [{ event: "sub", state: { done: true, tick: 1 } }],
              negativeControl: {
                steps: [
                  { event: "drift", state: { done: true, tick: 2 } },
                  { event: "corrupt", state: null },
                ],
              },
            }),
          },
          {
            name: "latched-missing-proj-suffix",
            raw: JSON.stringify({
              kind: "latched-property",
              seamId: "s",
              predicate: { op: "eq", path: "done", value: true },
              projection: { kind: "path", path: "tick" },
              initialState: { done: true, tick: 1 },
              steps: [{ event: "sub", state: { done: true, tick: 1 } }],
              negativeControl: {
                steps: [
                  { event: "drift", state: { done: true, tick: 2 } },
                  { event: "drop", state: { done: true } },
                ],
              },
            }),
          },
          {
            name: "keyed-null-init",
            raw: JSON.stringify({
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1, b: 2 },
              steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 2 } }],
              negativeControl: {
                initialState: null,
                steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 3 } }],
              },
            }),
          },
          {
            name: "latched-null-init",
            raw: JSON.stringify({
              kind: "latched-property",
              seamId: "s",
              predicate: { op: "eq", path: "done", value: true },
              projection: { kind: "path", path: "tick" },
              initialState: { done: true, tick: 1 },
              steps: [{ event: "sub", state: { done: true, tick: 1 } }],
              negativeControl: {
                initialState: null,
                steps: [{ event: "drift", state: { done: true, tick: 2 } }],
              },
            }),
          },
        ];
        for (const item of badNegControls) {
          const f = writeRaw(`bad-neg-${item.name}.json`, item.raw);
          const r = yield* runCli(["gate", "stateful-drift", f, "--json"]).pipe(
            Effect.provide(NodeServices.layer)
          );
          assert.strictEqual(r.exitCode, 1, item.name);
          assert.isTrue(S.is(C.GateVerdict)(r.gate?.verdict), item.name);
          if (S.is(C.GateVerdict)(r.gate?.verdict)) {
            assert.strictEqual(
              r.gate.verdict.verdict,
              "INFRA_ERROR",
              item.name
            );
          }
        }

        const negZeroVerdict = yield* statefulDrift({
          kind: "latched-property",
          seamId: "signed-zero-digest",
          predicate: { op: "eq", path: "v", value: -0 },
          projection: { kind: "path", path: "tag" },
          initialState: { v: -0, tag: 1 },
          steps: [{ event: "sub", state: { v: -0, tag: 1 } }],
        }).pipe(Effect.provide(NodeServices.layer));
        const posZeroVerdict = yield* statefulDrift({
          kind: "latched-property",
          seamId: "signed-zero-digest",
          predicate: { op: "eq", path: "v", value: 0 },
          projection: { kind: "path", path: "tag" },
          initialState: { v: 0, tag: 1 },
          steps: [{ event: "sub", state: { v: 0, tag: 1 } }],
        }).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(negZeroVerdict.verdict, "PASS_SEALED");
        assert.strictEqual(posZeroVerdict.verdict, "PASS_SEALED");
        if (
          negZeroVerdict.verdict === "PASS_SEALED" &&
          posZeroVerdict.verdict === "PASS_SEALED"
        ) {
          assert.notStrictEqual(
            negZeroVerdict.baseSolidSpecHash,
            posZeroVerdict.baseSolidSpecHash
          );
          assert.notStrictEqual(
            negZeroVerdict.headSolidSpecHash,
            posZeroVerdict.headSolidSpecHash
          );
          assert.notStrictEqual(
            negZeroVerdict.manifestDigest,
            posZeroVerdict.manifestDigest
          );
          assert.notStrictEqual(
            negZeroVerdict.verdictDigest,
            posZeroVerdict.verdictDigest
          );
        }
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }),
  60_000
);
