import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { runCrateRustRealization } from "@proofseam/core/realize";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { tinyRequest, tinyWorkspace } from "./tiny-crate.fake.ts";

const REQUIRED = (process.env["PROOFSEAM_AENEAS_CACHE"] ?? "") !== "";
if (!REQUIRED)
  process.env["PROOFSEAM_AENEAS_CACHE"] = join(
    import.meta.dirname,
    "absent-aeneas-cache"
  );

const PICK = { caseId: "pick", args: ["1", "4294967295"] };
const RIGHT = [{ ...PICK, expected: "4294967295" }];
const WRONG = [{ ...PICK, expected: "1" }];

const CASES = {
  kernel: { vectors: RIGHT, vectorPolicy: "kernel" },
  kernelWrong: { vectors: WRONG, vectorPolicy: "kernel" },
  nativeWrong: { vectors: WRONG, vectorPolicy: "required" },
  wrongPin: { vectors: RIGHT, vectorPolicy: "required" },
  none: { vectors: [], vectorPolicy: "none" },
  empty: { vectors: [], vectorPolicy: undefined },
} as const;
type Case = keyof typeof CASES;

const STAGE: Readonly<Record<Case, string>> = {
  kernel: "Verified",
  kernelWrong: "vectors",
  nativeWrong: "vectors",
  wrongPin: "toolchain",
  none: "Verified",
  empty: "validate",
};

it.effect(
  "realize verify runs or kernel-checks vectors and refuses wrong values, wrong pins, and empty lists",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* tinyWorkspace;
        const verdict = yield* exhaustive({
          axes: {
            name: [
              "kernel",
              "kernelWrong",
              "nativeWrong",
              "wrongPin",
              "none",
              "empty",
            ] satisfies ReadonlyArray<Case>,
          },
          prop: ({ name }) =>
            Effect.gen(function* () {
              const outcome = yield* runCrateRustRealization({
                workspaceRoot,
                request: tinyRequest(CASES[name]),
                config: {
                  expectedToolchainPins:
                    name === "wrongPin"
                      ? { charonCommit: Str.repeat(40)("0") }
                      : undefined,
                },
              });
              const label = JSON.stringify(outcome);
              const got =
                outcome._tag === "Verified" ? "Verified" : outcome.stage;
              assert.strictEqual(
                got,
                REQUIRED || name === "empty" ? STAGE[name] : "toolchain",
                label
              );
              if (outcome._tag === "Verified") {
                assert.strictEqual(
                  outcome.vectorPolicy,
                  CASES[name].vectorPolicy
                );
                assert.strictEqual(
                  outcome.vectorsDigest === undefined,
                  name === "none"
                );
                assert.strictEqual(
                  outcome.toolchainProvenance.charonCommit.length,
                  40
                );
              } else if (REQUIRED && name !== "empty") {
                assert.isTrue(
                  Str.includes(
                    {
                      kernel: "",
                      none: "",
                      kernelWrong: "Kernel vector check failed",
                      nativeWrong: "Concrete vector disagreement",
                      wrongPin: "Charon commit drift",
                    }[name]
                  )(outcome.reason),
                  label
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  420_000
);
