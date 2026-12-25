import { assert, it } from "@effect/vitest";
import {
  classifyRustProfile,
  prepareRustSyntax,
  stripRustCfgTestItems,
  validateCrateRustSource,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { HEADER } from "./crate-fixture.fake.ts";

await Effect.runPromise(prepareRustSyntax());

const CONTEXTS = [
  "(@, 1u32)",
  "x & @",
  "f(@, @, @)",
  "[@; 2]",
  "@ == @",
  "{ let s = S { a: @ }; s }",
  "match @ { _ => 1u32 }",
  "|x: u32| @",
] as const;
const BORROWS = [
  { text: "&raw", verdict: "clean" },
  { text: "& raw", verdict: "clean" },
  { text: "&/* gap */raw", verdict: "clean" },
  { text: "&raw.0", verdict: "clean" },
  { text: "&raw[0]", verdict: "clean" },
  { text: "&raw()", verdict: "clean" },
  { text: "&&raw", verdict: "clean" },
  { text: "&r#raw", verdict: "clean" },
  { text: "&mut raw", verdict: "clean" },
  { text: "&raw const y", verdict: "pointer" },
  { text: "&raw mut y", verdict: "pointer" },
  { text: "&&raw const y", verdict: "pointer" },
  { text: "& raw\n mut y", verdict: "pointer" },
  { text: "&raw /* gap */ const y", verdict: "pointer" },
  { text: "&raw y", verdict: "malformed" },
  { text: "&raw const", verdict: "malformed" },
  { text: "&raw mut", verdict: "malformed" },
  { text: "&raw )", verdict: "malformed" },
  { text: "&raw 1u32", verdict: "malformed" },
] as const;
const TAILS = ["", " let k = (&raw, 1u32);"] as const;

it.effect(
  "separates a borrow of an identifier named raw from raw pointers and malformed Rust",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { context: CONTEXTS, borrow: BORROWS, tail: TAILS },
        prop: ({ context, borrow, tail }) =>
          Effect.sync(() => {
            const expr = Str.replaceAll("@", borrow.text)(context);
            const test = `#[cfg(test)]\nmod tests { fn t() { let u = ${expr}; } }\n`;
            const src = `${HEADER}pub fn g(raw: u32) { let r = ${expr};${tail} }\n${test}`;
            const constructs = Arr.dedupe(
              Arr.map(classifyRustProfile(src, "lib.rs"), (d) => d.construct)
            );
            const lexical = {
              macro: `${HEADER}pub fn g(raw: u32) { m!(${borrow.text}); }\n`,
              text: `${HEADER}pub fn g() { let r = "${borrow.text}"; }\n/* ${borrow.text} */\n`,
              test: `${HEADER}pub fn g() {}\n${test}`,
            };
            const verdictOf = (source: string, excludeCfgTest: boolean) =>
              validateCrateRustSource({
                src: source,
                isCrateRoot: true,
                allowedExternCrates: [],
                excludeCfgTest,
              });
            const pointer = borrow.verdict === "pointer";
            const refusal = pointer ? "Forbidden Rust" : undefined;
            assert.isUndefined(verdictOf(lexical.text, false), lexical.text);
            if (borrow.verdict !== "malformed") {
              assert.strictEqual(
                verdictOf(lexical.macro, false),
                refusal,
                lexical.macro
              );
              assert.strictEqual(verdictOf(lexical.test, false), refusal);
              assert.isUndefined(verdictOf(lexical.test, true), lexical.test);
            }
            const rejected = validateCrateRustSource({
              src,
              isCrateRoot: true,
              allowedExternCrates: [],
              excludeCfgTest: true,
            });
            const stripped = stripRustCfgTestItems(src);
            if (borrow.verdict === "malformed") {
              assert.include(constructs, "syntax error", src);
              assert.isDefined(rejected, src);
              assert.isUndefined(stripped, src);
              return;
            }
            assert.deepStrictEqual(
              constructs,
              pointer ? ["raw pointer"] : [],
              src
            );
            assert.strictEqual(rejected, refusal, src);
            assert.strictEqual(
              stripped,
              Str.replace(
                test,
                Str.replaceAll(/[^\n]/gu, " ")(Str.slice(0, -1)(test)) + "\n"
              )(src),
              src
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);
