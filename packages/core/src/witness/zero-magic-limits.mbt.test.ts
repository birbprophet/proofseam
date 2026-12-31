import { assert, beforeAll, describe, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  assertValidVerdict,
  checkImport,
  RS_FILE,
} from "./zero-magic-harness.fake.ts";

const TIMEOUT = 60_000;
const lines = (count: number, line: (k: string) => string) =>
  Arr.join(
    Arr.makeBy(count, (k) => line(String(k))),
    "\n"
  );

const runGate = (source: string): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy: { mathPaths: ["programs/**/math/*.rs"] },
    files: [{ path: RS_FILE, source }],
  });

describe("@proofseam/core Zero-Magic-Constant limits MBT", () => {
  beforeAll(async () => {
    await W.prepareRustAnalyzer();
  });

  it.effect(
    "imports without WASM and keeps TypeScript available",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            first: ["rs", "ts"] as const,
            second: ["rs", "ts"] as const,
          },
          prop: ({ first, second }) => checkImport([first, second]),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "reports every name once the resolver has spent its work for the file",
    () =>
      Effect.gen(function* () {
        const perFile = yield* exhaustive({
          axes: {
            globs: [1, 1_000, 50_000] as const,
            names: [1, 300] as const,
          },
          prop: ({ globs, names }) =>
            Effect.sync(() => {
              const uses = lines(globs, (k) => `use crate::m${k}::*;`);
              const reads = lines(
                names,
                (k) => `fn g${k}(a: u64) -> u64 { a * FEE${k} }`
              );
              const res = runGate(`${uses}\n${reads}\n`);
              assertValidVerdict(res);
              assert.strictEqual(
                Arr.filter(res.violations, (v) =>
                  Str.startsWith("FEE")(v.expression ?? "")
                ).length,
                names
              );
            }),
        });
        assert.strictEqual(perFile._tag, "Passed", perFile._tag);
      }),
    TIMEOUT
  );
});
