import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";

const strict = { onExcessProperty: "error" } as const;
type JsonRec = Record<string, S.Json>;
const hasOwn = (o: Readonly<JsonRec>, k: string): boolean => Rec.has(o, k);
const keyCount = (o: Readonly<JsonRec>): number => Rec.keys(o).length;
const isRecord = (v: unknown): v is JsonRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const isNat = (v: unknown): v is number =>
  typeof v === "number" && Number.isSafeInteger(v) && v >= 0;
const isBool = (v: unknown): v is boolean => typeof v === "boolean";
const isWfText = (v: unknown): v is string =>
  typeof v === "string" && v.isWellFormed();
const isWfStr = (v: unknown): v is string =>
  typeof v === "string" && v.length > 0 && v.isWellFormed();
const isBinderInfo = (v: unknown): boolean =>
  v === "default" ||
  v === "implicit" ||
  v === "strictImplicit" ||
  v === "instImplicit";
const isQuotKind = (v: unknown): v is "type" | "ctor" | "lift" | "ind" =>
  v === "type" || v === "ctor" || v === "lift" || v === "ind";
const decodeMdataData = S.decodeUnknownOption(
  S.Record(C.WellFormedString, S.Json),
  strict
);
const isHints = (v: unknown): boolean => {
  if (v === "abbrev" || v === "opaque") return true;
  if (!isRecord(v)) return false;
  return Rec.keys(v).length === 1 && hasOwn(v, "regular") && isNat(v.regular);
};
interface InductiveDeclShape {
  readonly name: number;
  readonly levelParams: ReadonlyArray<number>;
  readonly type: number;
  readonly isUnsafe: false;
  readonly numParams: number;
}
interface InductiveTypeShape extends InductiveDeclShape {
  readonly all: ReadonlyArray<number>;
  readonly ctors: ReadonlyArray<number>;
  readonly isRec: boolean;
  readonly flags: Readonly<Record<string, boolean>>;
  readonly numIndices: number;
  readonly numNested: number;
}
interface InductiveCtorShape extends InductiveDeclShape {
  readonly cidx: number;
  readonly induct: number;
  readonly numFields: number;
}
interface InductiveRuleShape {
  readonly ctor: number;
  readonly nfields: number;
  readonly rhs: number;
}
interface InductiveRecShape extends InductiveDeclShape {
  readonly all: ReadonlyArray<number>;
  readonly k: boolean;
  readonly numIndices: number;
  readonly numMinors: number;
  readonly numMotives: number;
  readonly rules: ReadonlyArray<InductiveRuleShape>;
}
interface InductiveShape {
  readonly types: ReadonlyArray<InductiveTypeShape>;
  readonly ctors: ReadonlyArray<InductiveCtorShape>;
  readonly recs: ReadonlyArray<InductiveRecShape>;
}
const legacyFlags = ["isReflexive"];
const currentFlags = [
  "isImpredicative",
  "isK",
  "hasProjections",
  "hasEta",
  "hasLargeElim",
];
const parseInductiveRow = (
  v320: boolean,
  v: unknown,
  isName: (x: unknown) => x is number,
  isClosed: (x: unknown) => x is number,
  isNameArray: (x: unknown) => x is Array<number>,
  isNonEmptyNames: (x: unknown) => x is [number, ...Array<number>]
): InductiveShape | undefined => {
  if (!isRecord(v) || Rec.keys(v).length !== 3) return undefined;
  if (!hasOwn(v, "types") || !hasOwn(v, "ctors") || !hasOwn(v, "recs"))
    return undefined;
  const { types: rawTypes, ctors: rawCtors, recs: rawRecs } = v;
  if (
    !Arr.isArray(rawTypes) ||
    rawTypes.length === 0 ||
    !Arr.isArray(rawCtors) ||
    !Arr.isArray(rawRecs)
  )
    return undefined;
  const parseBase = (o: JsonRec): InductiveDeclShape | undefined => {
    if (
      !hasOwn(o, "name") ||
      !hasOwn(o, "levelParams") ||
      !hasOwn(o, "type") ||
      !hasOwn(o, "isUnsafe") ||
      !hasOwn(o, "numParams") ||
      !isName(o.name) ||
      !isNameArray(o.levelParams) ||
      !isClosed(o.type) ||
      o.isUnsafe !== false ||
      !isNat(o.numParams)
    )
      return undefined;
    return {
      name: o.name,
      levelParams: o.levelParams,
      type: o.type,
      isUnsafe: false,
      numParams: o.numParams,
    };
  };
  const types: Array<InductiveTypeShape> = [];
  for (const t of rawTypes) {
    const keys = v320 ? currentFlags : legacyFlags;
    if (!isRecord(t) || Rec.keys(t).length !== 10 + keys.length)
      return undefined;
    const flags: Record<string, boolean> = {};
    for (const key of keys) {
      const flag = t[key];
      if (!hasOwn(t, key) || !isBool(flag)) return undefined;
      flags[key] = flag;
    }
    const base = parseBase(t);
    if (
      base === undefined ||
      !hasOwn(t, "all") ||
      !hasOwn(t, "ctors") ||
      !hasOwn(t, "isRec") ||
      !hasOwn(t, "numIndices") ||
      !hasOwn(t, "numNested") ||
      !isNonEmptyNames(t.all) ||
      !isNameArray(t.ctors) ||
      !isBool(t.isRec) ||
      !isNat(t.numIndices) ||
      !isNat(t.numNested)
    )
      return undefined;
    types.push({
      ...base,
      all: t.all,
      ctors: t.ctors,
      isRec: t.isRec,
      flags,
      numIndices: t.numIndices,
      numNested: t.numNested,
    });
  }
  const ctors: Array<InductiveCtorShape> = [];
  for (const c of rawCtors) {
    if (!isRecord(c) || Rec.keys(c).length !== 8) return undefined;
    const base = parseBase(c);
    if (
      base === undefined ||
      !hasOwn(c, "cidx") ||
      !hasOwn(c, "induct") ||
      !hasOwn(c, "numFields") ||
      !isNat(c.cidx) ||
      !isName(c.induct) ||
      !isNat(c.numFields)
    )
      return undefined;
    ctors.push({
      ...base,
      cidx: c.cidx,
      induct: c.induct,
      numFields: c.numFields,
    });
  }
  const recs: Array<InductiveRecShape> = [];
  for (const r of rawRecs) {
    if (!isRecord(r) || Rec.keys(r).length !== 11) return undefined;
    const base = parseBase(r);
    if (
      base === undefined ||
      !hasOwn(r, "all") ||
      !hasOwn(r, "k") ||
      !hasOwn(r, "numIndices") ||
      !hasOwn(r, "numMinors") ||
      !hasOwn(r, "numMotives") ||
      !hasOwn(r, "rules") ||
      !isNonEmptyNames(r.all) ||
      !isBool(r.k) ||
      !isNat(r.numIndices) ||
      !isNat(r.numMinors) ||
      !isNat(r.numMotives) ||
      !Arr.isArray(r.rules)
    )
      return undefined;
    const rules: Array<InductiveRuleShape> = [];
    for (const rule of r.rules) {
      if (
        !isRecord(rule) ||
        Rec.keys(rule).length !== 3 ||
        !hasOwn(rule, "ctor") ||
        !hasOwn(rule, "nfields") ||
        !hasOwn(rule, "rhs") ||
        !isName(rule.ctor) ||
        !isNat(rule.nfields) ||
        !isClosed(rule.rhs)
      )
        return undefined;
      rules.push({ ctor: rule.ctor, nfields: rule.nfields, rhs: rule.rhs });
    }
    recs.push({
      ...base,
      all: r.all,
      k: r.k,
      numIndices: r.numIndices,
      numMinors: r.numMinors,
      numMotives: r.numMotives,
      rules,
    });
  }
  return { types, ctors, recs };
};

const PINNED_AXIOMS = {
  propext: {
    levelParamCount: 0,
    typeDigest:
      "sha256:8b6c3024d8b5719f07eaee78894507191be2e9aed083804b22841b8622e4e797",
  },
  "Classical.choice": {
    levelParamCount: 1,
    typeDigest:
      "sha256:f1328b497113711ae566c1fb82a29a18bc237c96a644229c6164f65969253a38",
  },
  "Quot.sound": {
    levelParamCount: 1,
    typeDigest:
      "sha256:ec36f3c9671286829d4de3bf89ea48a1364876d6da681ce14d5e8952a8a0f123",
  },
} as const;

const PINNED_QUOTS = {
  Quot: {
    kind: "type",
    levelParamCount: 1,
    typeDigest:
      "sha256:048fdeb7dabdfaae9615e11effbed15fcb69f4a210f4296e7854349ff9056f87",
  },
  "Quot.mk": {
    kind: "ctor",
    levelParamCount: 1,
    typeDigest:
      "sha256:24de5842917fe72b14e4813f186291808032174e39f034d02927deea7a16cbe6",
  },
  "Quot.lift": {
    kind: "lift",
    levelParamCount: 2,
    typeDigest:
      "sha256:75642234932009a094f39ad5314322accd795ada9a961f17bc622e9c04232b18",
  },
  "Quot.ind": {
    kind: "ind",
    levelParamCount: 1,
    typeDigest:
      "sha256:71661e1de145074f2ffe4a3361f1641bbf7ea14d0ddcd1508b18a36870bc1c10",
  },
} as const;

const pins310 = {
  Iff: "sha256:b90296c3e507e2092d1522fcee64799f05bf9f7797e27bd082499cf2f2737cf2",
  Eq: "sha256:f62f40a07cd4e57f379759472ea0d6e2270e63067aac0e27a33c97f7e87ee6eb",
  Nonempty:
    "sha256:6fb12596ce24ecb4334592775798ef27284b7d6b42768ec0190482370851f129",
} as const;

const pins320 = {
  Iff: "sha256:36fd2c630ea418350380dbda0d1e6fe5ffcbe68475fe3b43dc3df4e9ae2bc97f",
  Eq: "sha256:f038330c156adea7a8f8a28523d1372ac8514d526cbc12c70d2716cfb06bc7d4",
  Nonempty:
    "sha256:08ee68748d5a93989e87852b44df529d6727242f7952602bd7862ef85797d5f9",
} satisfies Record<keyof typeof pins310, string>;
const RESERVED_KERNEL_NAMES = new Set<string>([
  ...Rec.keys(PINNED_AXIOMS),
  ...Rec.keys(PINNED_QUOTS),
  ...Rec.keys(pins310),
  "Eq.refl",
  "Eq.rec",
  "Iff.intro",
  "Iff.rec",
  "Nonempty.intro",
  "Nonempty.rec",
]);

const lookupPin = <T>(
  table: Readonly<Record<string, T>>,
  key: string
): T | undefined => (Rec.has(table, key) ? table[key] : undefined);

type LevelNode =
  | { readonly zero: true }
  | { readonly succ: number }
  | { readonly param: number }
  | { readonly max: readonly [number, number] }
  | { readonly imax: readonly [number, number] };

type ExprNode =
  | { readonly bvar: number }
  | { readonly sort: number }
  | {
      readonly const: {
        readonly name: number;
        readonly us: ReadonlyArray<number>;
      };
    }
  | { readonly app: { readonly fn: number; readonly arg: number } }
  | { readonly lam: { readonly type: number; readonly body: number } }
  | { readonly forallE: { readonly type: number; readonly body: number } }
  | {
      readonly letE: {
        readonly type: number;
        readonly value: number;
        readonly body: number;
        readonly nondep: boolean;
      };
    }
  | {
      readonly proj: {
        readonly typeName: number;
        readonly idx: number;
        readonly struct: number;
      };
    }
  | { readonly natVal: string }
  | { readonly strVal: string }
  | { readonly byteArrayVal: string }
  | { readonly mdata: { readonly expr: number } };

export type { ExprNode, JsonRec, LevelNode };

export const nanodaQuorumPins = {
  PINNED_AXIOMS,
  PINNED_QUOTS,
  RESERVED_KERNEL_NAMES,
  decodeMdataData,
  hasOwn,
  isBinderInfo,
  isBool,
  isHints,
  isNat,
  isQuotKind,
  isRecord,
  isWfStr,
  isWfText,
  keyCount,
  lookupPin,
  parseInductiveRow,
  pins310,
  pins320,
};
