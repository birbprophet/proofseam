import { assert, describe, it } from "@effect/vitest";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import * as W from "./zero-magic-constant.ts";
import {
  registerAdversarialRustTests,
} from "./zero-magic-constant/adversarial-rust.fake.ts";
import {
  registerAdversarialTsTests,
} from "./zero-magic-constant/adversarial-ts.fake.ts";
import {
  registerContractAndIdentityTests,
} from "./zero-magic-constant/contract-and-identities.fake.ts";
import {
  registerFailClosedAndBindingTests,
} from "./zero-magic-constant/fail-closed-and-bindings.fake.ts";
import {
  registerFuzzAndBudgetTests,
} from "./zero-magic-constant/fuzz-and-budgets.fake.ts";
import {
  registerGlobWorkAndPolicyTests,
} from "./zero-magic-constant/glob-work-and-policy.fake.ts";
import {
  registerLazyAstParityTests,
} from "./zero-magic-constant/lazy-ast-parity.fake.ts";
import {
  registerLexicalScopeTests,
} from "./zero-magic-constant/lexical-scopes.fake.ts";
import {
  registerLoaderAndRustScopeTests,
} from "./zero-magic-constant/loader-and-rust-scopes.fake.ts";
import {
  registerLoaderAndHopTests,
} from "./zero-magic-constant/loaders-and-hops.fake.ts";
import {
  registerProvenanceTests,
} from "./zero-magic-constant/provenance.fake.ts";
import {
  registerRustImportTests,
} from "./zero-magic-constant/rust-imports.fake.ts";
import {
  codesOf,
  runGate,
  TIMEOUT,
} from "./zero-magic-constant/shared.fake.ts";
import { assertValidVerdict, RS_FILE } from "./zero-magic-harness.fake.ts";

describe("@proofseam/core Zero-Magic-Constant Rust analyzer lifecycle MBT", () => {
  it.effect(
    "refuses Rust while unavailable and recovers on demand",
    () =>
      Effect.gen(function* () {
        const clean = {
          path: RS_FILE,
          source: "pub fn f(x: u64) -> u64 { x }",
        };
        const refusal = () => {
          const verdict = runGate([clean]);
          assertValidVerdict(verdict);
          return codesOf(verdict);
        };
        assert.deepStrictEqual(refusal(), ["analyzer-unavailable"]);
        const verdict = yield* exhaustive({
          axes: { failure: ["reject", "throw"] as const },
          prop: ({ failure }) =>
            Effect.gen(function* () {
              const status = yield* Effect.promise(() =>
                W.prepareRustAnalyzer(() => {
                  if (failure === "throw") throw new Error("asset missing");
                  return Promise.reject(new Error("asset missing"));
                })
              );
              assert.deepStrictEqual(status, {
                ready: false,
                message: "asset missing",
              });
              assert.deepStrictEqual(refusal(), ["analyzer-unavailable"]);
              assert.include(
                runGate([clean]).violations[0]?.message ?? "",
                "asset missing"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const ready = yield* Effect.promise(() => W.prepareRustAnalyzer());
        assert.deepStrictEqual(ready, { ready: true });
        assert.deepStrictEqual(refusal(), []);
      }),
    TIMEOUT
  );
});


describe("@proofseam/core Zero-Magic-Constant Formula Gate MBT", () => {
  registerContractAndIdentityTests();
  registerAdversarialTsTests();
  registerAdversarialRustTests();
  registerFailClosedAndBindingTests();
  registerProvenanceTests();
  registerRustImportTests();
  registerLoaderAndHopTests();
  registerLexicalScopeTests();
  registerLoaderAndRustScopeTests();
  registerGlobWorkAndPolicyTests();
  registerFuzzAndBudgetTests();
  registerLazyAstParityTests();
});
