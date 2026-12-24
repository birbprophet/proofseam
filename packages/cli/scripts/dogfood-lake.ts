import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { VerifyImmutabilityRefusal, VerifyRefusal } from "../src/cli-shared.ts";
import { attributeReceipt } from "./dogfood-receipt.ts";

export const LAKE_FIXTURE = "packages/cli/fixtures/lake";
export const UPSTREAM_LIB = "upstream/.lake/build/lib/lean";
export const UPSTREAM_PIN =
  "sha256:9492c14046d2849ea52527a1ec3f2370c687d7242a808ebb87367791c420f37f";
const FIXTURE_THEOREMS = [
  "Fixture.scale_exact",
  "Fixture.scale_mono",
  "Fixture.scale_twice",
  "Fixture.twice_bound",
  "Upstream.twice_eq",
  "Upstream.twice_mono",
];

export interface LakeEdit {
  readonly file: string;
  readonly find: string;
  readonly replace: string;
}
export const LAKE_VARIANTS = {
  exact: [],
  swapped: [
    { file: "upstream/upstream/base.lean", find: "n + n", replace: "2 * n" },
  ],
  drifted: [
    {
      file: "app/fixture/model.lean",
      find: "Fixture.scale n = 4 * n := rfl",
      replace: "n ≤ Fixture.scale n := by\n  unfold Fixture.scale\n  omega",
    },
    {
      file: "app/fixture/model.lean",
      find: "Fixture.scale_mono",
      replace: "Fixture.scale_monotone",
    },
  ],
  extended: [
    {
      file: "app/fixture/model.lean",
      find: "theorem Fixture.scale_exact",
      replace:
        "theorem Fixture.scale_zero : Fixture.scale 0 = 0 := rfl\n\ntheorem Fixture.scale_exact",
    },
  ],
} as const satisfies Record<string, ReadonlyArray<LakeEdit>>;
export const LAKE_VARIANT_NAMES = [
  "exact",
  "swapped",
  "drifted",
  "extended",
] as const satisfies ReadonlyArray<keyof typeof LAKE_VARIANTS>;

export const applyLakeEdit = ({
  source,
  file,
  find,
  replace,
}: LakeEdit & { readonly source: string }): Result.Result<string, string> => {
  const parts = Str.split(find)(source);
  return parts.length === 2
    ? Result.succeed(Arr.join(parts, replace))
    : Result.fail(`${file}: fixture anchor drifted: ${find}`);
};

export const LAKE_CASES = [
  "pinned",
  "unpinned",
  "swapped",
  "drifted",
  "extended",
] as const;
export type LakeCase = (typeof LAKE_CASES)[number];
export interface LakeOutcome {
  readonly exitCode: number;
  readonly output: string;
}

const Receipts = Schema.fromJsonString(Schema.Array(C.VerificationReceipt));
const Refusal = Schema.fromJsonString(VerifyRefusal);
const Drift = Schema.fromJsonString(VerifyImmutabilityRefusal);
const Verdict = Schema.fromJsonString(V.StatementImmutabilityVerdict);

const judgePinned = (output: string): Result.Result<void, string> => {
  const receipts = Schema.decodeResult(Receipts)(output);
  if (Result.isFailure(receipts)) return Result.fail(receipts.failure.message);
  return Result.flatMap(
    attributeReceipt({ moduleName: "fixture", receipts: receipts.success }),
    (receipt) => {
      const names = Arr.sort(
        Arr.map(receipt.claims, (c) => c.name),
        Order.String
      );
      return Arr.join(names, " ") === Arr.join(FIXTURE_THEOREMS, " ")
        ? Result.void
        : Result.fail(`unexpected theorems ${Arr.join(names, ", ")}`);
    }
  );
};

const judgeVerdict = (
  output: string,
  expected: {
    readonly violations: ReadonlyArray<string>;
    readonly added: ReadonlyArray<string>;
  }
): Result.Result<void, string> => {
  const verdict = Schema.decodeResult(Verdict)(output);
  if (Result.isFailure(verdict)) return Result.fail(verdict.failure.message);
  const violations = Arr.dedupe(
    Arr.map(
      verdict.success.violations,
      (v) => `${v.code} ${v.theoremName ?? ""}`
    )
  );
  const got = { violations, added: verdict.success.addedTheorems };
  const matches =
    Arr.every(expected.violations, (v) => Arr.contains(violations, v)) &&
    (expected.violations.length > 0 || violations.length === 0) &&
    Arr.join(got.added, " ") === Arr.join(expected.added, " ");
  return matches
    ? Result.void
    : Result.fail(`unexpected verdict ${JSON.stringify(got)}`);
};

const judgeDrift = (output: string): Result.Result<void, string> => {
  const drift = Schema.decodeResult(Drift)(output);
  if (Result.isFailure(drift)) return Result.fail(drift.failure.message);
  const { message } = drift.success.error;
  if (
    !Arr.every(["[statement-altered]", "[theorem-deleted]"], (code) =>
      Str.includes(code)(message)
    )
  )
    return Result.fail(`unexpected refusal message: ${message}`);
  return judgeVerdict(output, {
    violations: [
      "statement-altered Fixture.scale_exact",
      "theorem-deleted Fixture.scale_mono",
    ],
    added: ["fixture.model::Fixture.scale_monotone"],
  });
};

const EXPECTED_EXIT: Readonly<Record<LakeCase, number>> = {
  pinned: 0,
  unpinned: 2,
  swapped: 2,
  drifted: 2,
  extended: 0,
};

const judgeOutput = (
  name: LakeCase,
  output: string
): Result.Result<void, string> => {
  if (name === "pinned") return judgePinned(output);
  if (name === "drifted") return judgeDrift(output);
  if (name === "extended")
    return judgeVerdict(output, {
      violations: [],
      added: ["fixture.model::Fixture.scale_zero"],
    });
  const reason =
    name === "unpinned"
      ? /^Unpinned external root upstream: loaded (sha256:[0-9a-f]{64})$/u
      : /^External root upstream digest (sha256:[0-9a-f]{64}) != pinned (sha256:[0-9a-f]{64})$/u;
  const refusal = Schema.decodeResult(Refusal)(output);
  if (Result.isFailure(refusal)) return Result.fail(refusal.failure.message);
  const [, loaded, pin] = reason.exec(refusal.success.error.message) ?? [];
  const expected =
    name === "unpinned"
      ? loaded === UPSTREAM_PIN
      : loaded !== undefined && loaded !== UPSTREAM_PIN && pin === UPSTREAM_PIN;
  return expected ? Result.void : Result.fail(output);
};

export const judgeLakeCase = ({
  name,
  exitCode,
  output,
}: LakeOutcome & { readonly name: LakeCase }): Result.Result<void, string> => {
  const label = `Lake fixture ${name}`;
  return exitCode === EXPECTED_EXIT[name]
    ? Result.mapError(judgeOutput(name, output), (e) => `${label}: ${e}`)
    : Result.fail(`${label}: exit ${String(exitCode)}: ${output}`);
};
