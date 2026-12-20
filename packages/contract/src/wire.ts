import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { WellFormedString as NE, WellFormedText as Txt } from "./text.ts";

const [St, A, F, U] = [S.Struct, S.Array, S.makeFilter, S.TaggedUnion];
const N0 = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Unit = S.Finite.check(S.isBetween({ minimum: 0, maximum: 1 }));
const IntS = S.String.check(S.isPattern(/^(?:0|-?[1-9][0-9]*)$/));
const HexS = S.String.check(S.isPattern(/^(?:[0-9a-f]{2})*$/));
type TV =
  | { readonly _tag: "none" }
  | { readonly _tag: "bool"; readonly value: boolean }
  | { readonly _tag: "int" | "str" | "bytes" | "enum"; readonly value: string }
  | { readonly _tag: "list" | "tuple"; readonly value: ReadonlyArray<TV> }
  | { readonly _tag: "struct"; readonly value: Record<string, TV> };
export type TaggedValue = TV;
const isNE = S.is(NE);
const recKey = F(
  (r: Record<string, TV>) => Arr.every(Rec.keys(r), isNE) || "k"
);
export const TaggedValue: S.Codec<TV> = S.suspend(() =>
  U({
    none: {},
    bool: { value: S.Boolean },
    int: { value: IntS },
    str: { value: Txt },
    bytes: { value: HexS },
    list: { value: A(TaggedValue) },
    tuple: { value: A(TaggedValue) },
    struct: { value: S.Record(S.String, TaggedValue).check(recKey) },
    enum: { value: NE },
  })
);
export const WorkerRequest = U({
  echo: { value: TaggedValue },
  eval: { input: TaggedValue },
  check_q: { input: TaggedValue, output: TaggedValue },
});
export const WorkerReply = U({
  ok: { value: TaggedValue },
  err: { code: NE, message: NE },
});
export const HarnessCheckReport = St({
  preflight: S.Boolean,
  codecEcho: S.Boolean,
  determinism: S.Boolean,
  fixtureCitation: S.Boolean,
  targetInvocation: S.Boolean,
  acceptanceRate: S.Boolean,
  mutantKill: S.Boolean,
  failures: A(NE),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  plantedMutantsTotal: N0,
  plantedMutantsKilled: N0,
  durationMs: N0,
}).check(
  F((r) => r.plantedMutantsKilled <= r.plantedMutantsTotal || "mutants")
);
const Kind = S.Literals([
  "value_mismatch",
  "error_mismatch",
  "refusal_asymmetry",
  "postcondition_violation",
  "protocol_error",
]);
export const DifferentialStatus = S.Literals(["conclusive", "inconclusive"]);
export type DifferentialStatus = typeof DifferentialStatus.Type;
export const DifferentialSummary = St({
  total: N0,
  accepted: N0,
  agreed: N0,
  discrepancies: N0,
  inconclusive: S.optionalKey(N0),
  status: S.optionalKey(DifferentialStatus),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  durationMs: N0,
  counterexamples: A(
    St({
      kind: Kind,
      shrunk: TaggedValue,
      left: WorkerReply,
      right: WorkerReply,
      steps: N0,
    })
  ),
}).check(
  F((s) => {
    const inc = s.inconclusive ?? 0;
    const statusOk =
      s.status === undefined ||
      s.status === (inc > 0 ? "inconclusive" : "conclusive");
    return (
      (Num.between(s.accepted, { minimum: s.agreed, maximum: s.total }) &&
        s.accepted + inc <= s.total &&
        statusOk) ||
      "n"
    );
  })
);
export type WorkerRequest = typeof WorkerRequest.Type;
export type WorkerReply = typeof WorkerReply.Type;
export type HarnessCheckReport = typeof HarnessCheckReport.Type;
export type DiscrepancyKind = typeof Kind.Type;
export type DifferentialSummary = typeof DifferentialSummary.Type;
