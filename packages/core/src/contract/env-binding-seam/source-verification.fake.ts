import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  baseValidInput,
  baseValidSources,
  envBindingOps,
} from "./fixtures.fake.ts";
import {
  buildSourceFaultSources,
  SOURCE_FAULTS,
} from "./source-fault-cases.fake.ts";

const { hasCode } = envBindingOps;

export const registerSourceVerification = (): void => {
  it.effect(
    "verifies source files, active guard symbols, and shell unset directives fail-closed",
    () =>
      Effect.gen(function* () {
        const paths = C.envBindingSourcePaths(baseValidInput());
        assert.deepStrictEqual(paths, [
          "alchemy.run.ts",
          "policy/secrets.ts",
          "scripts/deploy-strict.sh",
          "scripts/deploy.sh",
          "src/worker.ts",
        ]);
        const verdict = yield* exhaustive({
          axes: { fault: SOURCE_FAULTS },
          prop: ({ fault }) =>
            Effect.sync(() => {
              const input = baseValidInput();
              const sources = buildSourceFaultSources(fault);
              const res = C.evaluateEnvBindingSeamWithSources({
                input,
                sources,
              });
              assert.isNotNull(res.sourcesDigest, fault);
              if (
                fault === "valid" ||
                fault === "shellUnsetFuncFlag" ||
                fault === "shellUnsetFuncAfterDoubleDashDynamic" ||
                fault === "shellExecArgvNamedC" ||
                fault === "shellExecArgvCompactC" ||
                fault === "shellExecClearEnvWithEnvResupply" ||
                fault === "shellCommentedUnset" ||
                fault === "shellEchoUnset" ||
                fault === "shellPrintfUnset" ||
                fault === "shellEnvIgnoreFullResupply" ||
                fault === "shellEnvIgnoreQuotedFullResupply" ||
                fault === "shellEnvIgnoreSingleQuotedResupply"
              ) {
                assert.isTrue(
                  res.accepted,
                  `${fault}: ${JSON.stringify(res.violations)}`
                );
                return;
              }
              assert.isFalse(res.accepted, fault);
              if (
                fault === "shellUnset" ||
                fault === "shellUnsetFlag" ||
                fault === "shellUnsetMixedFlags" ||
                fault === "shellUnsetDynamicBeforeDash" ||
                fault === "shellUnsetDoubleDash" ||
                fault === "shellUnsetQuoted" ||
                fault === "shellUnsetSingleQuoted" ||
                fault === "shellUnsetContinuation" ||
                fault === "shellUnsetSplitWord" ||
                fault === "shellUnsetDynamic" ||
                fault === "shellUnsetAfterPrefix" ||
                fault === "shellUnsetAfterSep" ||
                fault === "shellUnsetAfterIf" ||
                fault === "shellUnsetAfterThen" ||
                fault === "shellUnsetAfterElif" ||
                fault === "shellUnsetAfterElse" ||
                fault === "shellUnsetAfterWhile" ||
                fault === "shellUnsetAfterDo" ||
                fault === "shellUnsetAfterUntil" ||
                fault === "shellUnsetAfterBang" ||
                fault === "shellUnsetAfterTime" ||
                fault === "shellUnsetAfterTimeFlag" ||
                fault === "shellUnsetAfterThenPrefix" ||
                fault === "shellExecClearEnv" ||
                fault === "shellExecClearEnvBundled" ||
                fault === "shellExecClearEnvWithArg" ||
                fault === "shellExecClearEnvArgvFlag" ||
                fault === "shellExecClearEnvWithEnvPartial" ||
                fault === "shellEnvUnset" ||
                fault === "shellEnvUnsetEquals" ||
                fault === "shellEnvUnsetLong" ||
                fault === "shellEnvUnsetCompact" ||
                fault === "shellEnvUnsetDynamic" ||
                fault === "shellEnvIgnore" ||
                fault === "shellEnvIgnoreLong" ||
                fault === "shellEnvIgnoreDash" ||
                fault === "shellEnvIgnorePartialResupply" ||
                fault === "shellEnvIgnoreQuotedPartialResupply" ||
                fault === "shellEnvSplitString" ||
                fault === "shellEvalUnset" ||
                fault === "shellCmdSubstUnset"
              ) {
                assert.isTrue(hasCode(res, "wrapper-silent-strip"), fault);
                if (
                  fault === "shellEnvIgnorePartialResupply" ||
                  fault === "shellEnvIgnoreQuotedPartialResupply" ||
                  fault === "shellExecClearEnvWithEnvPartial"
                ) {
                  const stripped = Arr.map(
                    Arr.filter(
                      res.violations,
                      (v) => v.code === "wrapper-silent-strip"
                    ),
                    (v) => v.binding
                  );
                  assert.notInclude(stripped, "API_ORIGIN");
                  assert.include(stripped, "ENABLE_HEDGING");
                  assert.include(stripped, "SIGNING_KEY");
                  assert.include(stripped, "SHADOW_SECRET");
                }
                if (
                  fault === "shellExecClearEnv" ||
                  fault === "shellExecClearEnvBundled" ||
                  fault === "shellExecClearEnvWithArg" ||
                  fault === "shellExecClearEnvArgvFlag"
                ) {
                  const stripped = Arr.map(
                    Arr.filter(
                      res.violations,
                      (v) => v.code === "wrapper-silent-strip"
                    ),
                    (v) => v.binding
                  );
                  assert.include(stripped, "API_ORIGIN");
                  assert.include(stripped, "ENABLE_HEDGING");
                  assert.include(stripped, "SIGNING_KEY");
                  assert.include(stripped, "SHADOW_SECRET");
                }
              } else if (
                fault === "missingSource" ||
                fault === "conflictingSource" ||
                fault === "oversizedSource" ||
                fault === "malformedUtf16Source" ||
                fault === "nulSource" ||
                fault === "missingWrapperSource"
              ) {
                assert.isTrue(hasCode(res, "unresolved-source"), fault);
              } else {
                assert.isTrue(hasCode(res, "unwired-symbol"), fault);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(
          C.computeEnvBindingSourcesDigest(baseValidSources()),
          C.computeEnvBindingSourcesDigest([...baseValidSources()].reverse())
        );
      })
  );
};
