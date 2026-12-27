import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  VerifyImmutabilityRefusal,
  VerifyRefusal,
} from "../../cli/src/cli-shared.ts";
import { attributeReceipt } from "./dogfood-receipt.ts";

export const LAKE_FIXTURE = "packages/ops/src/fixtures/lake";
export const UPSTREAM_LIB = "upstream/.lake/build/lib/lean";
export const UPSTREAM_PIN =
  "sha256:9492c14046d2849ea52527a1ec3f2370c687d7242a808ebb87367791c420f37f";
const FIXTURE_THEOREMS = [
  "Fixture.chosen_le",
  "Fixture.idle_ready",
  "Fixture.phases_differ",
  "Fixture.rank_idle",
  "Fixture.rank_queued",
  "Fixture.rank_queued_pos",
  "Fixture.rank_twice",
  "Fixture.ready_bound",
  "Fixture.scale_exact",
  "Fixture.scale_mono",
  "Fixture.scale_twice",
  "Fixture.twice_bound",
  "Upstream.twice_eq",
  "Upstream.twice_mono",
];

export const PATTERNS_FILE = "app/fixture/patterns.lean";
const WIDE_CONSTRUCTORS = 10;
export const PATTERNS = {
  options: /^set_option autoImplicit false$/mu,
  heartbeats: /^set_option maxHeartbeats [1-9]\d* in$/mu,
  recursion: /^set_option maxRecDepth [1-9]\d* in$/mu,
  simp: /^@\[simp\] theorem /mu,
  simpUse: /^ {2}simp$/mu,
  equality: /^deriving DecidableEq$/mu,
  constructors: new RegExp(
    `^inductive .* where\\n(?: {2}\\| .*\\n){${String(WIDE_CONSTRUCTORS)},}deriving DecidableEq$`,
    "mu"
  ),
  decidable: /^instance .* : Decidable \(.*\) := by$/mu,
  choice: /^noncomputable def .* :=\n {2}Classical\.choice /mu,
  hygiene: /^ {2}intro\n {2}rename_i \w+$/mu,
} as const satisfies Record<string, RegExp>;

export const requirePatterns = (
  source: string
): Result.Result<void, string> => {
  const missing = Arr.filter(
    Rec.toEntries(PATTERNS),
    ([, pattern]) => !pattern.test(source)
  );
  return missing.length === 0
    ? Result.void
    : Result.fail(
        `${PATTERNS_FILE}: missing ${Arr.join(
          Arr.map(missing, ([name]) => name),
          ", "
        )}`
      );
};

export const mintThenLake = <A, E, R, E2, R2>({
  mint,
  lake,
}: {
  readonly mint: Effect.Effect<A, E, R>;
  readonly lake: Effect.Effect<void, E2, R2>;
}) => Effect.tap(mint, () => lake);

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
  weakened: [
    {
      file: PATTERNS_FILE,
      find: "(chosen limit).val ≤ limit :=\n  (chosen limit).property",
      replace:
        "(chosen limit).val ≤ limit + 1 :=\n  Nat.le_succ_of_le (chosen limit).property",
    },
  ],
  dropped: [
    {
      file: PATTERNS_FILE,
      find: "theorem idle_ready : Ready .idle := by decide\n\n",
      replace: "",
    },
  ],
  unbounded: [
    {
      file: PATTERNS_FILE,
      find: "maxHeartbeats 400000",
      replace: "maxHeartbeats 0",
    },
  ],
} as const satisfies Record<string, ReadonlyArray<LakeEdit>>;
export const LAKE_VARIANT_NAMES = [
  "exact",
  "swapped",
  "drifted",
  "extended",
  "weakened",
  "dropped",
  "unbounded",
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
  "weakened",
  "dropped",
  "unbounded",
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
const encodeJson = Schema.encodeSync(Schema.fromJsonString(Schema.Unknown));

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
      (v) => `${v.moduleName} ${v.code} ${v.theoremName ?? ""}`
    )
  );
  const got = { violations, added: verdict.success.addedTheorems };
  const matches =
    Arr.every(expected.violations, (v) => Arr.contains(violations, v)) &&
    (expected.violations.length > 0 || violations.length === 0) &&
    (expected.violations.length === 0 ||
      violations.length === expected.violations.length) &&
    Arr.join(got.added, " ") === Arr.join(expected.added, " ");
  return matches
    ? Result.void
    : Result.fail(`unexpected verdict ${encodeJson(got)}`);
};

const DRIFTS = {
  drifted: {
    codes: ["[statement-altered]", "[theorem-deleted]"],
    violations: [
      "fixture.model statement-altered Fixture.scale_exact",
      "fixture.model theorem-deleted Fixture.scale_mono",
    ],
    added: ["fixture.model::Fixture.scale_monotone"],
  },
  weakened: {
    codes: ["[statement-altered]"],
    violations: ["fixture.patterns statement-altered Fixture.chosen_le"],
    added: [],
  },
  dropped: {
    codes: ["[theorem-deleted]"],
    violations: ["fixture.patterns theorem-deleted Fixture.idle_ready"],
    added: [],
  },
} as const;

const judgeDrift = (
  output: string,
  expected: (typeof DRIFTS)[keyof typeof DRIFTS]
): Result.Result<void, string> => {
  const drift = Schema.decodeResult(Drift)(output);
  if (Result.isFailure(drift)) return Result.fail(drift.failure.message);
  const { message } = drift.success.error;
  if (!Arr.every(expected.codes, (code) => Str.includes(code)(message)))
    return Result.fail(`unexpected refusal message: ${message}`);
  return judgeVerdict(output, expected);
};

const EXPECTED_EXIT: Readonly<Record<LakeCase, number>> = {
  pinned: 0,
  unpinned: 2,
  swapped: 2,
  drifted: 2,
  extended: 0,
  weakened: 2,
  dropped: 2,
  unbounded: 2,
};

const UNBOUNDED_REFUSAL =
  "lean build failed in fixture.patterns: forbidden option maxHeartbeats 0";

const judgeUnbounded = (output: string): Result.Result<void, string> => {
  const unbounded = Schema.decodeResult(Refusal)(output);
  if (Result.isFailure(unbounded))
    return Result.fail(unbounded.failure.message);
  return unbounded.success.error.message === UNBOUNDED_REFUSAL
    ? Result.void
    : Result.fail(output);
};

const judgeOutput = (
  name: LakeCase,
  output: string
): Result.Result<void, string> => {
  if (name === "pinned") return judgePinned(output);
  if (name === "drifted" || name === "weakened" || name === "dropped")
    return judgeDrift(output, DRIFTS[name]);
  if (name === "extended")
    return judgeVerdict(output, {
      violations: [],
      added: ["fixture.model::Fixture.scale_zero"],
    });
  if (name === "unbounded") return judgeUnbounded(output);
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
