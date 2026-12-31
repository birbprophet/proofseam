import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";

import { referenceDigest } from "./receipt-reference.fake.ts";

const TIMEOUT = 30_000;
const NAMES = ["A", "B", "bad;name", ""] as const;

it.effect(
  "accepts only sorted, well-named meta roots and binds each one into the receipt digest",
  () =>
    Effect.gen(function* () {
      const digests = new Set<string>();
      let sound = 0;
      const verdict = yield* exhaustive({
        axes: {
          modules: [0, 1, 2] as const,
          first: [undefined, ...NAMES] as const,
          second: [undefined, ...NAMES] as const,
          seed: ["x", "y"] as const,
        },
        prop: ({ modules, first, second, seed }) =>
          Effect.sync(() => {
            const names = Arr.flatMap([first, second], (n) =>
              n === undefined ? [] : [n]
            );
            const reusedOleans = {
              modules,
              sha256: C.sha256Digest("all"),
              metaRoots: Arr.map(names, (root) => ({
                root,
                sha256: C.sha256Digest(seed),
              })),
            };
            const receipt: C.VerificationReceipt = {
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              backend: "lean4",
              toolchain: "tc",
              tcbLoc: 1,
              deBruijnBudgetLoc: 2_200,
              theoremCount: 0,
              claims: [],
              reusedOleans,
            };
            const label = JSON.stringify({ modules, names, seed });
            const valid =
              modules > 0 &&
              Arr.every(names, (n) => n === "A" || n === "B") &&
              (names.length < 2 || (first === "A" && second === "B"));
            assert.strictEqual(
              Schema.is(C.VerificationReceipt)(receipt),
              valid,
              label
            );
            if (valid) {
              sound += 1;
              const digest = C.receiptDigest(receipt);
              assert.strictEqual(digest, referenceDigest(receipt), label);
              digests.add(`${digest} ${C.reusedOleansEvidence(reusedOleans)}`);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(sound, 24);
      assert.strictEqual(digests.size, 14);
    }),
  TIMEOUT
);
