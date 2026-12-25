import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  inspectRustCrateScope,
  prepareRustSyntax,
  validateCrateRustSource,
  validateRustCrateScope,
  validateRustSource,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

await Effect.runPromise(prepareRustSyntax());

const VALID_BODY = "pub fn add(a: u32, b: u32) -> u32 { a + b }\n";

const PLACEMENT_CASES = [
  {
    name: "root-header",
    code: `#![no_std]\n#![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: true,
    validateSourceOk: true,
  },
  {
    name: "root-reversed",
    code: `#![forbid(unsafe_code)]\n#![no_std]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: true,
    validateSourceOk: true,
  },
  {
    name: "root-with-doc",
    code: `//! crate doc\n#![no_std]\n#![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: true,
    validateSourceOk: false,
  },
  {
    name: "root-with-whitespace",
    code: `#![ no_std ]\n#![ forbid ( unsafe_code ) ]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: true,
    validateSourceOk: true,
  },
  {
    name: "outer-attr",
    code: `#[no_std]\n#[forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "macro-rules",
    code: "macro_rules! m { () => { #![no_std] #![forbid(unsafe_code)] }; }\n",
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "function-body",
    code: "pub fn f() { #![no_std] #![forbid(unsafe_code)] }\n",
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "mod-body",
    code: "mod inner { #![no_std] #![forbid(unsafe_code)] }\n",
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "string-literal",
    code: 'pub const S: &str = "#![no_std]\\n#![forbid(unsafe_code)]";\n',
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "raw-string-literal",
    code: 'pub const S: &str = r#"#![no_std]\\n#![forbid(unsafe_code)]"#;\n',
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "line-comment",
    code: `// #![no_std]\n// #![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "block-comment",
    code: `/* #![no_std] #![forbid(unsafe_code)] */\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "after-item",
    code: `${VALID_BODY}#![no_std]\n#![forbid(unsafe_code)]\n`,
    parseOk: false,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
  {
    name: "syntax-error",
    code: "#![no_std]\n#![forbid(unsafe_code)]\npub fn broken( {\n",
    parseOk: false,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
    validateSourceOk: false,
  },
] as const;

const ATTR_MUTATIONS = [
  {
    name: "no_std-with-parens",
    code: `#![no_std()]\n#![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: true,
  },
  {
    name: "no_std-with-value",
    code: `#![no_std = "1"]\n#![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: true,
  },
  {
    name: "forbid-extra-lint",
    code: `#![no_std]\n#![forbid(unsafe_code, dead_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: false,
  },
  {
    name: "forbid-trailing-comma",
    code: `#![no_std]\n#![forbid(unsafe_code,)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: false,
  },
  {
    name: "forbid-raw-ident",
    code: `#![no_std]\n#![forbid(r#unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: false,
  },
  {
    name: "forbid-with-value",
    code: `#![no_std]\n#![forbid = "unsafe_code"]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: true,
    hasForbidUnsafeCode: false,
  },
  {
    name: "forbid-only-main",
    code: "#![forbid(unsafe_code)]\nfn main() {}\n",
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: true,
  },
  {
    name: "other-bare-attr",
    code: `#![doc]\n#![forbid(unsafe_code)]\n${VALID_BODY}`,
    parseOk: true,
    hasNoStd: false,
    hasForbidUnsafeCode: true,
  },
  {
    name: "non-ascii",
    code: `#![no_std]\n#![forbid(unsafe_code)]\npub const S: &str = "\u00e9";\n`,
    parseOk: false,
    hasNoStd: false,
    hasForbidUnsafeCode: false,
  },
] as const;

it.effect(
  "enforces AST crate-root inner attributes across every placement and decoy",
  () =>
    Effect.gen(function* () {
      const placementVerdict = yield* exhaustive({
        axes: {
          c: PLACEMENT_CASES,
          mode: ["lib", "main"] as const,
        },
        prop: ({ c, mode }) =>
          Effect.sync(() => {
            const scope = inspectRustCrateScope(c.code);
            assert.strictEqual(scope.parseOk, c.parseOk, `${c.name} parseOk`);
            assert.strictEqual(
              scope.hasNoStd,
              c.hasNoStd,
              `${c.name} hasNoStd`
            );
            assert.strictEqual(
              scope.hasForbidUnsafeCode,
              c.hasForbidUnsafeCode,
              `${c.name} hasForbidUnsafeCode`
            );
            const requireNoStd = mode === "lib";
            const scopeErr = validateRustCrateScope({
              code: c.code,
              requireNoStd,
              requireForbidUnsafeCode: true,
            });
            assert.strictEqual(
              scopeErr === undefined,
              c.parseOk &&
                (!requireNoStd || c.hasNoStd) &&
                c.hasForbidUnsafeCode,
              `${c.name} ${mode} validateRustCrateScope`
            );
            if (mode === "lib") {
              assert.strictEqual(
                validateRustSource(c.code) === undefined,
                c.validateSourceOk,
                `${c.name} validateRustSource`
              );
              assert.strictEqual(
                validateCrateRustSource({
                  src: c.code,
                  isCrateRoot: true,
                  allowedExternCrates: [],
                }) === undefined,
                c.parseOk && c.hasNoStd && c.hasForbidUnsafeCode,
                `${c.name} validateCrateRustSource`
              );
            }
          }),
      });
      assert.strictEqual(
        placementVerdict._tag,
        "Passed",
        JSON.stringify(placementVerdict)
      );

      const mutationVerdict = yield* exhaustive({
        axes: {
          c: ATTR_MUTATIONS,
          mode: ["lib", "main"] as const,
        },
        prop: ({ c, mode }) =>
          Effect.sync(() => {
            const scope = inspectRustCrateScope(c.code);
            assert.strictEqual(scope.parseOk, c.parseOk, `${c.name} parseOk`);
            assert.strictEqual(
              scope.hasNoStd,
              c.hasNoStd,
              `${c.name} hasNoStd`
            );
            assert.strictEqual(
              scope.hasForbidUnsafeCode,
              c.hasForbidUnsafeCode,
              `${c.name} hasForbidUnsafeCode`
            );
            const requireNoStd = mode === "lib";
            assert.strictEqual(
              validateRustCrateScope({
                code: c.code,
                requireNoStd,
                requireForbidUnsafeCode: true,
              }) === undefined,
              c.parseOk &&
                (!requireNoStd || c.hasNoStd) &&
                c.hasForbidUnsafeCode,
              `${c.name} ${mode}`
            );
          }),
      });
      assert.strictEqual(
        mutationVerdict._tag,
        "Passed",
        JSON.stringify(mutationVerdict)
      );
    })
);

it.effect(
  "preserves crate-scope soundness under randomized leading trivia and decoy prefixes",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const trivia = ["", "\n", "  \n", "//! doc\n", "/*! block */\n"] as const;
      const decoys = [
        "pub fn decoy() { #![no_std] #![forbid(unsafe_code)] }\n",
        "macro_rules! decoy { () => { #![no_std] #![forbid(unsafe_code)] }; }\n",
        'pub const DECOY: &str = "#![no_std] #![forbid(unsafe_code)]";\n',
        "// #![no_std] #![forbid(unsafe_code)]\n",
      ] as const;
      const verdict = yield* checkTape({
        seed: 0xca7e_5c09,
        runs: 48,
        gen: (t) => ({
          lead: Arr.join(
            Arr.makeBy(t.int(0, 3), () => t.pick(trivia) ?? ""),
            ""
          ),
          includeNoStd: t.int(0, 1) === 1,
          includeForbid: t.int(0, 1) === 1,
          reverse: t.int(0, 1) === 1,
          decoyFirst: t.int(0, 1) === 1,
          decoy: t.pick(decoys) ?? decoys[0],
        }),
        prop: (s) =>
          Effect.sync(() => {
            const attrs = [
              ...(s.includeNoStd ? ["#![no_std]\n"] : []),
              ...(s.includeForbid ? ["#![forbid(unsafe_code)]\n"] : []),
            ];
            const ordered = s.reverse ? Arr.reverse(attrs) : attrs;
            const head = Arr.join(ordered, "");
            const code = s.decoyFirst
              ? `${s.lead}${s.decoy}${head}${VALID_BODY}`
              : `${s.lead}${head}${s.decoy}${VALID_BODY}`;
            const commentDecoy = Str.startsWith("//")(s.decoy);
            const expectedOk =
              !s.decoyFirst || commentDecoy || attrs.length === 0;
            const expectNoStd =
              expectedOk && s.includeNoStd && (!s.decoyFirst || commentDecoy);
            const expectForbid =
              expectedOk && s.includeForbid && (!s.decoyFirst || commentDecoy);
            const scope = inspectRustCrateScope(code);
            seen.add(
              `${String(scope.parseOk)}:${String(scope.hasNoStd)}:${String(scope.hasForbidUnsafeCode)}`
            );
            assert.strictEqual(scope.parseOk, expectedOk, code);
            assert.strictEqual(scope.hasNoStd, expectNoStd, code);
            assert.strictEqual(scope.hasForbidUnsafeCode, expectForbid, code);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.size, 5);
    })
);
