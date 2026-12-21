import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Match from "effect/Match";
import * as S from "effect/Schema";

import { WellFormedString as NE, Pos } from "./text.ts";

export const UndecidedReason = S.Literals([
  "timeout",
  "resource-limit",
  "solver-unknown",
  "incomplete",
  "missing-evidence",
]);
export type UndecidedReason = typeof UndecidedReason.Type;

export const OutsideProfileDiagnostic = S.Struct({
  file: NE,
  line: Pos,
  column: Pos,
  construct: NE,
  profileRow: NE,
});
export type OutsideProfileDiagnostic = typeof OutsideProfileDiagnostic.Type;

export const ProfileSpec = S.Struct({
  language: S.Literals(["lean4", "rust", "typescript"]),
  rows: S.NonEmptyArray(S.Struct({ profileRow: NE, modeledFragment: NE })),
});
export type ProfileSpec = typeof ProfileSpec.Type;

export const SolverProvenance = S.Literals([
  "kernel-certified",
  "z3-only",
  "mbt-only",
]);
export type SolverProvenance = typeof SolverProvenance.Type;

export const ObligationVerdict = S.Union([
  S.Struct({ kind: S.Literal("proven-certified") }),
  S.Struct({
    kind: S.Literal("proven-modulo"),
    assumptions: S.NonEmptyArray(NE),
  }),
  S.Struct({ kind: S.Literal("refuted") }),
  S.Struct({ kind: S.Literal("undecided"), reason: UndecidedReason }),
  S.Struct({
    kind: S.Literal("outside-profile"),
    diagnostic: OutsideProfileDiagnostic,
  }),
]);
export type ObligationVerdict = typeof ObligationVerdict.Type;

export const Obligation = S.Struct({
  name: NE,
  provenance: SolverProvenance,
  verdict: ObligationVerdict,
});
export type Obligation = typeof Obligation.Type;

export const gatePasses: {
  (strict: boolean): (verdict: ObligationVerdict) => boolean;
  (verdict: ObligationVerdict, strict: boolean): boolean;
} = dual(2, (verdict: ObligationVerdict, strict: boolean): boolean =>
  Match.value(verdict.kind).pipe(
    Match.when("proven-certified", () => true),
    Match.when("proven-modulo", () => true),
    Match.when("refuted", () => false),
    Match.when("undecided", () => !strict),
    Match.when("outside-profile", () => !strict),
    Match.exhaustive
  )
);

export const obligationBucket = ({ provenance, verdict }: Obligation) =>
  Match.value(provenance).pipe(
    Match.when("z3-only", () => "tested" as const),
    Match.when("mbt-only", () => "tested" as const),
    Match.when("kernel-certified", () => {
      if (verdict.kind === "outside-profile") return "not-applicable" as const;
      return gatePasses(verdict, true)
        ? ("proven" as const)
        : ("tested" as const);
    }),
    Match.exhaustive
  );

export const renderVerdict = (verdict: ObligationVerdict): string =>
  Match.value(verdict).pipe(
    Match.when({ kind: "proven-certified" }, () => "PROVED"),
    Match.when(
      { kind: "proven-modulo" },
      ({ assumptions }) => `PROVED modulo ${A.join(assumptions, ", ")}`
    ),
    Match.when({ kind: "refuted" }, () => "REFUTED"),
    Match.when({ kind: "undecided" }, ({ reason }) => `UNDECIDED (${reason})`),
    Match.when(
      { kind: "outside-profile" },
      ({ diagnostic: d }) =>
        `OUTSIDE_PROFILE (${d.construct} at ${d.file}:${String(d.line)}:${String(d.column)})`
    ),
    Match.exhaustive
  );
