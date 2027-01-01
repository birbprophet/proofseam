import { assert, it } from "@effect/vitest";
import { tokenizeRustSource } from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  PRECISION_CLEAN_CASES,
  PRECISION_FLAGGED_CASES,
} from "./precision-fixtures.fake.ts";
import { kindsOf, TIMEOUT } from "./shared.fake.ts";

it.effect(
  "isolates lexical scopes, handles raw identifiers, checks sort ordering, and closes R1 precision gaps",
  () =>
    Effect.gen(function* () {
      const fnHash =
        "fn f() {\n  use std::collections::HashMap as M;\n  let _ = M::<u8, u8>::new();\n}\n";
      const fnBTree =
        "fn g() {\n  use std::collections::BTreeMap as M;\n  let _ = M::<u8, u8>::new();\n}\n";
      const aliasOrderVerdict = yield* exhaustive({
        axes: {
          order: [
            { name: "f-then-g", source: `${fnHash}${fnBTree}`, line: 3 },
            { name: "g-then-f", source: `${fnBTree}${fnHash}`, line: 7 },
          ] as const,
        },
        prop: ({ order }) =>
          Effect.sync(() => {
            const hits = kindsOf(order.source);
            assert.deepStrictEqual(
              hits,
              [
                [
                  order.line,
                  "hashmap-nondeterminism",
                  "PROOFSEAM_NONDETERMINISM",
                ],
              ],
              order.name
            );
          }),
      });
      assert.strictEqual(
        aliasOrderVerdict._tag,
        "Passed",
        JSON.stringify(aliasOrderVerdict)
      );

      const flagVerdict = yield* exhaustive({
        axes: { item: PRECISION_FLAGGED_CASES },
        prop: ({ item }) =>
          Effect.sync(() => {
            const hits = kindsOf(item.source);
            assert.isTrue(
              Arr.some(
                hits,
                ([ln, kind, code]) =>
                  ln === item.line && kind === item.kind && code === item.code
              ),
              `${item.name}: ${JSON.stringify(hits)}`
            );
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanVerdict = yield* exhaustive({
        axes: { item: PRECISION_CLEAN_CASES },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );

      const lex = tokenizeRustSource("let r#use = use;");
      assert.isTrue(lex.closed);
      assert.strictEqual(lex.tokens[1]?.text, "use");
      assert.strictEqual(lex.tokens[1]?.isRaw, true);
      assert.strictEqual(lex.tokens[3]?.text, "use");
      assert.strictEqual(lex.tokens[3]?.isRaw, undefined);
    }),
  TIMEOUT
);
