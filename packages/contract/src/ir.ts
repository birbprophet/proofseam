import * as Arr from "effect/Array";
import * as Match from "effect/Match";
import * as S from "effect/Schema";

import { WellFormedString } from "./text.ts";

const Str = WellFormedString;
const A = S.Array;
const NE = S.NonEmptyArray;
const St = S.Struct;
const Id = Str.check(S.isPattern(/^[A-Za-z_]\w*$/));
const uniq = (xs: ReadonlyArray<string>) => new Set(xs).size === xs.length;
const uniqN = (xs: ReadonlyArray<{ readonly name: string }>) =>
  uniq(Arr.map(xs, (x) => x.name));
const uInt = (m: number) =>
  S.Int.check(S.isBetween({ minimum: 0, maximum: m }));
const wideDec = (min: bigint, max: bigint) => {
  const re = min < 0n ? /^(?:0|-?[1-9]\d*)$/ : /^(?:0|[1-9]\d*)$/;
  const ok = (v: string) =>
    v.length <= 40 && re.test(v) && BigInt(v) >= min && BigInt(v) <= max;
  return S.String.check(S.makeFilter((v) => ok(v) || "invalid decimal"));
};
const SCALARS = ["bool", "u16", "u32", "u64", "u128", "i64", "i128"] as const;
export const SeamScalarKind = S.Literals(SCALARS);
export type SeamScalarKind = typeof SeamScalarKind.Type;
export const SeamScalarValue = S.TaggedUnion({
  bool: { value: S.Boolean },
  u16: { value: uInt(65_535) },
  u32: { value: uInt(4_294_967_295) },
  u64: { value: wideDec(0n, (1n << 64n) - 1n) },
  u128: { value: wideDec(0n, (1n << 128n) - 1n) },
  i64: { value: wideDec(-(1n << 63n), (1n << 63n) - 1n) },
  i128: { value: wideDec(-(1n << 127n), (1n << 127n) - 1n) },
});
export type SeamScalarValue = typeof SeamScalarValue.Type;
export const scalarJsonSchema = <K extends SeamScalarKind>(kind: K) =>
  SeamScalarValue.cases[kind].fields.value;
export type SeamType =
  | { readonly _tag: "scalar"; readonly kind: SeamScalarKind }
  | { readonly _tag: "option"; readonly inner: SeamType }
  | { readonly _tag: "list"; readonly item: SeamType }
  | { readonly _tag: "struct"; readonly name: string }
  | { readonly _tag: "result"; readonly ok: SeamType; readonly err: string };
export const SeamType: S.Codec<SeamType> = S.suspend(() =>
  S.Union([
    S.TaggedStruct("scalar", { kind: SeamScalarKind }),
    S.TaggedStruct("option", { inner: SeamType }),
    S.TaggedStruct("list", { item: SeamType }),
    S.TaggedStruct("struct", { name: Id }),
    S.TaggedStruct("result", { ok: SeamType, err: Id }),
  ])
);
const Field = St({ name: Id, type: SeamType });
export const SeamIrModule = St({
  schemaVersion: S.Literal("seam-ir/1"),
  moduleName: Str,
  constants: A(St({ name: Id, value: SeamScalarValue })),
  structs: A(St({ name: Id, fields: NE(Field) })),
  errors: A(St({ name: Id, variants: NE(Id) })),
  functions: A(St({ name: Id, params: A(Field), returns: SeamType })),
  invariants: A(St({ name: Id, theoremName: Str, description: Str })),
}).check(
  S.makeFilter((m) => {
    const ss = new Set(Arr.map(m.structs, (s) => s.name));
    const es = new Set(Arr.map(m.errors, (e) => e.name));
    const okT = (t: SeamType): boolean =>
      Match.value(t).pipe(
        Match.tagsExhaustive({
          scalar: () => true,
          option: ({ inner }) => okT(inner),
          list: ({ item }) => okT(item),
          struct: ({ name }) => ss.has(name),
          result: ({ ok, err }) => okT(ok) && es.has(err),
        })
      );
    const okFs = (fs: ReadonlyArray<typeof Field.Type>) =>
      uniqN(fs) && Arr.every(fs, (f) => okT(f.type));
    const tops = [m.constants, m.structs, m.errors, m.functions, m.invariants];
    const ok =
      Arr.every(tops, uniqN) &&
      Arr.every(m.errors, (e) => uniq(e.variants)) &&
      Arr.every(m.structs, (s) => okFs(s.fields)) &&
      Arr.every(m.functions, (fn) => okFs(fn.params) && okT(fn.returns));
    return ok || "duplicate name or unresolved reference";
  })
);
export type SeamIrModule = typeof SeamIrModule.Type;
export const ChallengeId = Str.pipe(S.brand("ChallengeId"));
export const TheoremSignature = St({
  name: Str,
  statementHash: Str,
  statement: Str,
  allowedAxioms: A(Str),
});
export type TheoremSignature = typeof TheoremSignature.Type;
export const StatementChallenge = St({
  challengeId: ChallengeId,
  moduleName: Str,
  requiredTheorems: NE(TheoremSignature),
}).check(S.makeFilter((c) => uniqN(c.requiredTheorems) || "dup theorem"));
export type StatementChallenge = typeof StatementChallenge.Type;
const REASONS = ["missing", "drift", "axiomViolation", "sorryPresent"] as const;
export const CompareVerdict = S.TaggedUnion({
  Matched: {
    challengeId: ChallengeId,
    matchedCount: S.Int.check(S.isGreaterThan(0)),
    checkedAxioms: A(Str),
  },
  Mismatch: {
    challengeId: ChallengeId,
    theoremName: Str,
    reason: S.Literals(REASONS),
    detail: Str,
  },
});
export type CompareVerdict = typeof CompareVerdict.Type;
