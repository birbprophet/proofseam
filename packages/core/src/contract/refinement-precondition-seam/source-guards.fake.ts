import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import {
  GUARDS_SOURCE,
  makeValidInput,
  SETTLE_DISCHARGES,
  SETTLE_TRANSITION,
  VALID_SOURCES,
} from "./fixtures.fake.ts";

export const registerSourceGuardTests = (): void => {
  it.effect(
    "verifies declared source paths and guard symbols outside comments, strings, and unicode escapes",
    () =>
      Effect.gen(function* () {
        const base = makeValidInput();
        assert.deepStrictEqual(C.refinementPreconditionSourcePaths(base), [
          "programs/vault/src/batch.rs",
          "programs/vault/src/guards.rs",
          "programs/vault/src/settle.rs",
          "programs/vault/src/withdraw.rs",
        ]);
        const d1 = C.computeRefinementPreconditionSourcesDigest(VALID_SOURCES);
        const d2 = C.computeRefinementPreconditionSourcesDigest(
          Arr.reverse(VALID_SOURCES)
        );
        assert.strictEqual(d1, d2);

        const surrogateDigest = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "guard\ud800" },
        ]);
        const replacementDigest = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "guard\ufffd" },
        ]);
        assert.notStrictEqual(surrogateDigest, replacementDigest);

        const emojiSurrogateA = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "😀\ud800" },
        ]);
        const emojiSurrogateB = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "😀\ud801" },
        ]);
        assert.notStrictEqual(emojiSurrogateA, emojiSurrogateB);

        const surrogatePairVerdict = yield* exhaustive({
          axes: {
            prefix: ["😀", "😀😀", "a😀b"] as const,
            left: ["\ud800", "\ud801", "\udfff"] as const,
            right: ["\ud800", "\ud801", "\udfff"] as const,
          },
          prop: ({ prefix, left, right }) =>
            Effect.sync(() => {
              const dl = C.computeRefinementPreconditionSourcesDigest([
                { path: "a.ts", content: `${prefix}${left}` },
              ]);
              const dr = C.computeRefinementPreconditionSourcesDigest([
                { path: "a.ts", content: `${prefix}${right}` },
              ]);
              if (left === right) assert.strictEqual(dl, dr);
              else assert.notStrictEqual(dl, dr);
            }),
        });
        assert.strictEqual(
          surrogatePairVerdict._tag,
          "Passed",
          JSON.stringify(surrogatePairVerdict)
        );

        const tsBase: C.RefinementPreconditionInput = {
          schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
          seamId: "ts-source-seam",
          transitions: [SETTLE_TRANSITION],
          entrypoints: [
            {
              entrypoint: "src/settle.ts#handleSettle",
              transition: "settle",
              target: "ts",
              sourcePath: "src/settle.ts",
              symbol: "handleSettle",
              discharges: SETTLE_DISCHARGES,
            },
          ],
        };

        const replaceGuards = (
          content: string | null
        ): ReadonlyArray<C.RefinementPreconditionSource> =>
          Arr.map(VALID_SOURCES, (s) =>
            s.path === "programs/vault/src/guards.rs" ? { ...s, content } : s
          );

        const cases = {
          valid: [base, VALID_SOURCES, []],
          missingEntrypointSource: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? { ...s, content: null }
                : s
            ),
            ["unresolved-source"],
          ],
          missingDischargeSource: [
            base,
            replaceGuards(null),
            ["unresolved-source"],
          ],
          entrypointSymbolMissing: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? {
                    ...s,
                    content:
                      "pub fn other() { require_authority_signer(); assert_settlement_epoch(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          entrypointSymbolSubstringOnly: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? {
                    ...s,
                    content:
                      "pub fn handle_settle_v2() { require_authority_signer(); assert_settlement_epoch(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardMissingOwnSource: [
            base,
            replaceGuards("pub fn other_guard() {}\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardLineCommentOnly: [
            base,
            replaceGuards("// assert_canonical_vault_pda\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardBlockCommentOnly: [
            base,
            replaceGuards("/* assert_canonical_vault_pda */\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardNestedBlockCommentOnly: [
            base,
            replaceGuards(
              "/* outer /* nested */ assert_canonical_vault_pda */\n"
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardStringLiteralOnly: [
            base,
            replaceGuards(
              'const LABEL: &str = "assert_canonical_vault_pda";\n'
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardRawStringLiteralOnly: [
            base,
            replaceGuards(
              'const LABEL: &str = r#"assert_canonical_vault_pda"#;\n'
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardUnicodeSuffix: [
            base,
            replaceGuards("pub fn assert_canonical_vault_pdaλ() {}\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardUnicodePrefix: [
            base,
            replaceGuards("pub fn λassert_canonical_vault_pda() {}\n"),
            ["unwired-guard-symbol"],
          ],
          tsSingleQuotedStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = 'require_authority_signer'; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsTemplateLiteralTextOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = `require_authority_signer`; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsTemplateExpressionAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = `${require_authority_signer()}`; assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsEscapedIdentifierSuffix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { require_authority_signer\\u0061(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u0061require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsBracedEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u{61}require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsLongZeroPaddedBracedEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u{000000000000000000000000000000000000000061}require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexLiteralGuardOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const re = /require_authority_signer/; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexQuoteBeforeStringGuard: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /"/; const s = "require_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexQuoteBeforeCommentGuard: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /"/; // " require_authority_signer\n assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexCharClassSlashAndQuote: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /[/"]/; const s = "require_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexCharClassFollowedByGuardAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const re = /[a-z/]/g; require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsDivisionAfterValuePreservesGuardAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const x = a / b; const y = (a + b) / require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsDivisionBeforeLineCommentGuardRejected: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const x = a / b; // require_authority_signer\n assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsDoubleQuotedEscapedCrlfStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const s = "a\\\r\nrequire_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsSingleQuotedEscapedCrlfStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const s = 'a\\\r\nrequire_authority_signer'; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          unpairedUtf16SurrogateSource: [
            base,
            replaceGuards("pub fn assert_canonical_vault_pda() {}\ud800"),
            ["invalid-input"],
          ],
          dischargeGuardMissingInheritedSource: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/withdraw.rs"
                ? {
                    ...s,
                    content:
                      "pub fn handle_withdraw() { load_bound_vault_state(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          entrypointSymbolWithoutSourcePath: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 2
                  ? ep
                  : {
                      entrypoint: ep.entrypoint,
                      transition: ep.transition,
                      target: ep.target,
                      symbol: ep.symbol,
                      discharges: Arr.map(ep.discharges, (d) => ({
                        obligationId: d.obligationId,
                        kind: d.kind,
                        status: d.status,
                        unconditional: d.unconditional,
                        checkedAtEntrypoint: d.checkedAtEntrypoint,
                        dischargedChecks: d.dischargedChecks,
                        ...(d.verifiedAccounts === undefined
                          ? {}
                          : { verifiedAccounts: d.verifiedAccounts }),
                      })),
                    }
              ),
            },
            VALID_SOURCES,
            ["unresolved-source"],
          ],
          guardSymbolWithoutAnySourcePath: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 2
                  ? ep
                  : {
                      entrypoint: ep.entrypoint,
                      transition: ep.transition,
                      target: ep.target,
                      discharges: ep.discharges,
                    }
              ),
            },
            VALID_SOURCES,
            ["unresolved-source"],
          ],
          duplicateSourcePaths: [
            base,
            [...VALID_SOURCES, GUARDS_SOURCE],
            ["invalid-input"],
          ],
          invalidInputWithSources: [
            { ...base, schemaVersion: "wrong" },
            VALID_SOURCES,
            ["invalid-input"],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              unknown,
              ReadonlyArray<C.RefinementPreconditionSource>,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const names = [
          "valid",
          "missingEntrypointSource",
          "missingDischargeSource",
          "entrypointSymbolMissing",
          "entrypointSymbolSubstringOnly",
          "dischargeGuardMissingOwnSource",
          "dischargeGuardLineCommentOnly",
          "dischargeGuardBlockCommentOnly",
          "dischargeGuardNestedBlockCommentOnly",
          "dischargeGuardStringLiteralOnly",
          "dischargeGuardRawStringLiteralOnly",
          "dischargeGuardUnicodeSuffix",
          "dischargeGuardUnicodePrefix",
          "tsSingleQuotedStringOnly",
          "tsTemplateLiteralTextOnly",
          "tsTemplateExpressionAccepted",
          "tsEscapedIdentifierSuffix",
          "tsEscapedIdentifierPrefix",
          "tsBracedEscapedIdentifierPrefix",
          "tsLongZeroPaddedBracedEscapedIdentifierPrefix",
          "tsRegexLiteralGuardOnly",
          "tsRegexQuoteBeforeStringGuard",
          "tsRegexQuoteBeforeCommentGuard",
          "tsRegexCharClassSlashAndQuote",
          "tsRegexCharClassFollowedByGuardAccepted",
          "tsDivisionAfterValuePreservesGuardAccepted",
          "tsDivisionBeforeLineCommentGuardRejected",
          "tsDoubleQuotedEscapedCrlfStringOnly",
          "tsSingleQuotedEscapedCrlfStringOnly",
          "unpairedUtf16SurrogateSource",
          "dischargeGuardMissingInheritedSource",
          "entrypointSymbolWithoutSourcePath",
          "guardSymbolWithoutAnySourcePath",
          "duplicateSourcePaths",
          "invalidInputWithSources",
        ] as const satisfies ReadonlyArray<keyof typeof cases>;

        const verdict = yield* exhaustive({
          axes: { name: names },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [input, sources, expectedCodes] = cases[name];
              const judged = C.evaluateRefinementPreconditionSeamWithSources({
                input,
                sources,
              });
              assert.isTrue(
                S.is(C.RefinementPreconditionVerdict)(judged),
                name
              );
              assert.strictEqual(
                judged.accepted,
                expectedCodes.length === 0,
                name
              );
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...expectedCodes],
                name
              );
              if (expectedCodes[0] === "invalid-input") {
                assert.isNull(judged.sourcesDigest, name);
              } else {
                assert.strictEqual(
                  judged.sourcesDigest,
                  C.computeRefinementPreconditionSourcesDigest(sources),
                  name
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
