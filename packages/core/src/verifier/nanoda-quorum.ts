import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import { bunParseJsonlExact } from "../bun-runtime.ts";
import * as C from "../contract/index.ts";

export const NanodaAxiomConfig = S.Struct({
  permitted_axioms: S.Tuple([
    S.Literal("propext"),
    S.Literal("Classical.choice"),
    S.Literal("Quot.sound"),
  ]),
  unpermitted_axiom_hard_error: S.Literal(true),
});

export const NANODA_STRICT_AXIOM_CONFIG = Object.freeze(
  NanodaAxiomConfig.make({
    permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
    unpermitted_axiom_hard_error: true,
  })
);
Object.freeze(NANODA_STRICT_AXIOM_CONFIG.permitted_axioms);

export const formatNanodaAxiomConfig = () =>
  S.encodeSync(S.fromJsonString(NanodaAxiomConfig))(NANODA_STRICT_AXIOM_CONFIG);

const PERMITTED = new Set<string>(NANODA_STRICT_AXIOM_CONFIG.permitted_axioms);
const permitted = (name: string) => PERMITTED.has(name);
const canonical = S.encodeSync(S.fromJsonString(S.Unknown));
const digest = (value: S.Json) => C.sha256Digest(canonical(value));
const parse = S.decodeUnknownOption(S.fromJsonString(S.Json));
const strict = { onExcessProperty: "error" } as const;
const NAT_LIT_RE = /^(?:0|[1-9][0-9]*)$/u;
const hasOwn = (o: Readonly<Record<string, unknown>>, k: string): boolean =>
  Rec.has(o, k);
const isRecord = (v: unknown): v is Record<string, unknown> =>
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
  const parseBase = (
    o: Record<string, unknown>
  ): InductiveDeclShape | undefined => {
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

export const LeanExportArtifact = S.Struct({
  payload: C.WellFormedString,
  expectedDigest: C.Sha256Digest,
});
export type LeanExportArtifact = typeof LeanExportArtifact.Type;

const version = S.Literals(["3.1.0", "3.2.0"]);
const Header = S.Struct({
  meta: S.Struct({
    exporter: S.Struct({ name: S.Literal("lean4export"), version }),
    format: S.Struct({ version }),
    lean: S.Struct({
      version: S.String.check(
        S.isPattern(/^4\.\d+\.\d+(?:-rc[1-9]\d{0,2})?$/u)
      ),
      githash: S.String.check(S.isPattern(/^[a-f0-9]{40}$/u)),
    }),
  }),
});

interface TypedDecl {
  readonly levelParamCount: number;
  readonly typeDigest: C.Sha256Digest;
}

type DeclEntry = { readonly deps: ReadonlyArray<string> } & (
  | (TypedDecl & { readonly kind: "thm" | "axiom" })
  | (TypedDecl & {
      readonly kind: "def";
      readonly valueDigest: C.Sha256Digest;
      readonly safety: "safe";
    })
  | (TypedDecl & {
      readonly kind: "quot";
      readonly quotKind: "type" | "ctor" | "lift" | "ind";
    })
  | { readonly kind: "inductive"; readonly blockDigest: C.Sha256Digest }
);

interface ExportIndex {
  readonly decls: Map<string, DeclEntry>;
  readonly theorems: Set<string>;
  readonly axioms: Set<string>;
}

export type StatementCompareResult =
  | { readonly ok: true; readonly compared: ReadonlyArray<string> }
  | { readonly ok: false; readonly reason: string };

const decodeHeader = S.decodeUnknownOption(Header, strict);
const isLeanExportArtifact = S.is(LeanExportArtifact);

interface CachedExport {
  readonly payload: string;
  readonly expectedDigest: C.Sha256Digest;
  readonly hasIndex: boolean;
  readonly index: ExportIndex;
}
const exportCache = new WeakMap<object, CachedExport>();

const cloneExportIndex = (
  src: ExportIndex,
  collectIndex: boolean
): ExportIndex => ({
  decls: new Map(collectIndex ? src.decls : []),
  theorems: new Set(src.theorems),
  axioms: new Set(src.axioms),
});

const children = (node: ExprNode): ReadonlyArray<number> => {
  if ("app" in node) return [node.app.fn, node.app.arg];
  if ("lam" in node) return [node.lam.type, node.lam.body];
  if ("forallE" in node) return [node.forallE.type, node.forallE.body];
  if ("letE" in node) return [node.letE.type, node.letE.value, node.letE.body];
  if ("proj" in node) return [node.proj.struct];
  if ("mdata" in node) return [node.mdata.expr];
  return [];
};

const natDeps = ["Nat", "Nat.zero", "Nat.succ"];
const listDeps = [...natDeps, "List", "List.nil", "List.cons"];
const stringDeps = [
  ...listDeps,
  "String",
  "String.ofList",
  "Char",
  "Char.ofNat",
];
const arrayDeps = [...listDeps, "Array", "Array.mk", "UInt8", "UInt8.ofNat"];
const byteDeps = [...arrayDeps, "ByteArray", "ByteArray.mk"];

const makeReader = (collectIndex: boolean) => {
  let v320 = false;
  const header = (value: unknown) => {
    const decoded = decodeHeader(value);
    if (Option.isNone(decoded)) return false;
    const { exporter, format } = decoded.value.meta;
    v320 = format.version === "3.2.0";
    return exporter.version === format.version;
  };
  const names = [""];
  const declared = new Set<number>();
  const references = new Set<number>();
  const levels: Array<LevelNode> = [{ zero: true }];
  const levelHasParam: Array<boolean> = [false];
  const constLevelHash: Array<C.Sha256Digest | undefined> = [];
  const exprs: Array<ExprNode> = [];
  const exprHasParam: Array<boolean> = [];
  const constExprHash: Array<C.Sha256Digest | undefined> = [];
  const lpLevelMemo = new Map<string, Map<number, C.Sha256Digest>>();
  const lpExprMemo = new Map<string, Map<number, C.Sha256Digest>>();
  const depths: number[] = [];
  const decls = new Map<string, DeclEntry>();
  const theorems = new Set<string>();
  const axioms = new Set<string>();
  const unique = new Set<string>();
  const depth = (i: number) => depths[i] ?? Infinity;
  let ended = false;
  const isPrefix = (v: unknown): v is number => isNat(v) && v < names.length;
  const isName = (v: unknown): v is number => isPrefix(v) && v > 0;
  const isLevel = (v: unknown): v is number => isNat(v) && v < levels.length;
  const isExpr = (v: unknown): v is number => isNat(v) && v < depths.length;
  const isClosed = (v: unknown): v is number => isExpr(v) && depth(v) === 0;
  const isLevelPair = (v: unknown): v is readonly [number, number] =>
    Arr.isArray(v) && v.length === 2 && isLevel(v[0]) && isLevel(v[1]);
  const isNameArray = (v: unknown): v is Array<number> => {
    if (!Arr.isArray(v)) return false;
    for (let i = 0; i < v.length; i += 1) if (!isName(v[i])) return false;
    return true;
  };
  const isNonEmptyNames = (v: unknown): v is [number, ...Array<number>] =>
    isNameArray(v) && v.length > 0;
  const isLevelArray = (v: unknown): v is Array<number> => {
    if (!Arr.isArray(v)) return false;
    for (let i = 0; i < v.length; i += 1) if (!isLevel(v[i])) return false;
    return true;
  };
  const isBinder = (
    v: unknown
  ): v is { readonly type: number; readonly body: number } =>
    isRecord(v) &&
    Rec.keys(v).length === 4 &&
    hasOwn(v, "name") &&
    hasOwn(v, "type") &&
    hasOwn(v, "body") &&
    hasOwn(v, "binderInfo") &&
    isPrefix(v.name) &&
    isExpr(v.type) &&
    isExpr(v.body) &&
    isBinderInfo(v.binderInfo);
  const hashLevel = (
    root: number,
    lp: ReadonlyArray<number>,
    lm: Map<number, C.Sha256Digest> | undefined
  ): C.Sha256Digest | undefined => {
    if (levelHasParam[root] !== true) {
      const hit = constLevelHash[root];
      if (hit !== undefined) return hit;
    } else if (lm !== undefined) {
      const hit = lm.get(root);
      if (hit !== undefined) return hit;
    }
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      const hasP = levelHasParam[id] === true;
      if (!hasP ? constLevelHash[id] !== undefined : lm?.has(id) === true)
        continue;
      const node = levels[id];
      if (node === undefined) return undefined;
      if (!expanded) {
        stack.push([id, true]);
        if ("succ" in node) stack.push([node.succ, false]);
        else if ("max" in node)
          stack.push([node.max[0], false], [node.max[1], false]);
        else if ("imax" in node)
          stack.push([node.imax[0], false], [node.imax[1], false]);
        continue;
      }
      const getL = (cid: number) =>
        levelHasParam[cid] === true ? lm?.get(cid) : constLevelHash[cid];
      let h: C.Sha256Digest | undefined;
      if ("zero" in node) h = digest(["zero"]);
      else if ("succ" in node) {
        const inner = getL(node.succ);
        if (inner === undefined) return undefined;
        h = digest(["succ", inner]);
      } else if ("param" in node) {
        const idx = lp.indexOf(node.param);
        if (idx < 0) return undefined;
        h = digest(["param", idx]);
      } else {
        const [a, b] = "max" in node ? node.max : node.imax;
        const [ha, hb] = [getL(a), getL(b)];
        if (ha === undefined || hb === undefined) return undefined;
        h = digest(["max" in node ? "max" : "imax", ha, hb]);
      }
      if (!hasP) constLevelHash[id] = h;
      else lm?.set(id, h);
    }
    return levelHasParam[root] === true ? lm?.get(root) : constLevelHash[root];
  };
  const hashExpr = (
    root: number,
    lp: ReadonlyArray<number>
  ): C.Sha256Digest | undefined => {
    if (lp.length > 1 && new Set(lp).size !== lp.length) return undefined;
    const rootHasP = exprHasParam[root] === true;
    if (!rootHasP) {
      const hit = constExprHash[root];
      if (hit !== undefined) return hit;
    }
    let lm: Map<number, C.Sha256Digest> | undefined;
    let em: Map<number, C.Sha256Digest> | undefined;
    if (rootHasP) {
      const lpKey = lp.length === 0 ? "" : Arr.join(Arr.map(lp, String), ",");
      lm = lpLevelMemo.get(lpKey);
      if (lm === undefined) {
        lm = new Map();
        lpLevelMemo.set(lpKey, lm);
      }
      em = lpExprMemo.get(lpKey);
      if (em === undefined) {
        em = new Map();
        lpExprMemo.set(lpKey, em);
      }
      const hit = em.get(root);
      if (hit !== undefined) return hit;
    }
    const getE = (cid: number) =>
      exprHasParam[cid] === true ? em?.get(cid) : constExprHash[cid];
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      const hasP = exprHasParam[id] === true;
      if (!hasP ? constExprHash[id] !== undefined : em?.has(id) === true)
        continue;
      const node = exprs[id];
      if (node === undefined) return undefined;
      if (!expanded) {
        stack.push([id, true]);
        for (const child of children(node)) stack.push([child, false]);
        continue;
      }
      let h: C.Sha256Digest | undefined;
      if ("bvar" in node) h = digest(["bvar", node.bvar]);
      else if ("natVal" in node) h = digest(["natVal", node.natVal]);
      else if ("strVal" in node) h = digest(["strVal", node.strVal]);
      else if ("byteArrayVal" in node)
        h = digest(["byteArrayVal", node.byteArrayVal]);
      else if ("sort" in node) {
        const u = hashLevel(node.sort, lp, lm);
        if (u === undefined) return undefined;
        h = digest(["sort", u]);
      } else if ("const" in node) {
        const cname = names[node.const.name];
        if (cname === undefined) return undefined;
        const us: Array<C.Sha256Digest> = [];
        for (const u of node.const.us) {
          const hu = hashLevel(u, lp, lm);
          if (hu === undefined) return undefined;
          us.push(hu);
        }
        h = digest(["const", cname, us]);
      } else if ("proj" in node) {
        const [tn, st] = [names[node.proj.typeName], getE(node.proj.struct)];
        if (tn === undefined || st === undefined) return undefined;
        h = digest(["proj", tn, node.proj.idx, st]);
      } else if ("mdata" in node) {
        const inner = getE(node.mdata.expr);
        if (inner === undefined) return undefined;
        h = inner;
      } else if ("app" in node) {
        const [fn, arg] = [getE(node.app.fn), getE(node.app.arg)];
        if (fn === undefined || arg === undefined) return undefined;
        h = digest(["app", fn, arg]);
      } else if ("lam" in node) {
        const [ty, bd] = [getE(node.lam.type), getE(node.lam.body)];
        if (ty === undefined || bd === undefined) return undefined;
        h = digest(["lam", ty, bd]);
      } else if ("forallE" in node) {
        const [ty, bd] = [getE(node.forallE.type), getE(node.forallE.body)];
        if (ty === undefined || bd === undefined) return undefined;
        h = digest(["forallE", ty, bd]);
      } else {
        const [ty, val, bd] = [
          getE(node.letE.type),
          getE(node.letE.value),
          getE(node.letE.body),
        ];
        if (ty === undefined || val === undefined || bd === undefined)
          return undefined;
        h = digest(["letE", ty, val, bd, node.letE.nondep]);
      }
      if (!hasP) constExprHash[id] = h;
      else em?.set(id, h);
    }
    return rootHasP ? em?.get(root) : constExprHash[root];
  };
  const collectDeps = (root: number): Array<string> | undefined => {
    const seen = new Set<number>();
    const out = new Set<string>();
    const stack: Array<number> = [root];
    while (stack.length > 0) {
      const id = stack.pop();
      if (id === undefined || seen.has(id)) continue;
      seen.add(id);
      const node = exprs[id];
      if (node === undefined) return undefined;
      if ("const" in node) {
        const cname = names[node.const.name];
        if (cname === undefined) return undefined;
        out.add(cname);
      } else if ("proj" in node) {
        const tn = names[node.proj.typeName];
        if (tn === undefined) return undefined;
        out.add(tn);
      } else if ("natVal" in node) {
        for (const name of natDeps) out.add(name);
      } else if ("strVal" in node) {
        for (const name of stringDeps) out.add(name);
      } else if ("byteArrayVal" in node) {
        for (const name of byteDeps) out.add(name);
      }
      for (const child of children(node)) stack.push(child);
    }
    return Arr.fromIterable(out);
  };
  const declare = (id: number) => {
    if (declared.has(id)) return false;
    declared.add(id);
    return true;
  };
  const readNameRow = (
    obj: Record<string, unknown>,
    otherKey: string
  ): boolean => {
    if (!isNat(obj.in) || obj.in !== names.length) return false;
    const payload = obj[otherKey];
    if (!isRecord(payload) || Rec.keys(payload).length !== 2) return false;
    if (!hasOwn(payload, "pre") || !isPrefix(payload.pre)) return false;
    let part: string;
    if (otherKey === "str") {
      if (!hasOwn(payload, "str") || !isWfStr(payload.str)) return false;
      part = payload.str;
    } else if (otherKey === "num") {
      if (!hasOwn(payload, "i") || !isNat(payload.i)) return false;
      part = String(payload.i);
    } else return false;
    const parent = names[payload.pre];
    if (parent === undefined || part === "" || Str.includes(part, "."))
      return false;
    const full = parent === "" ? part : `${parent}.${part}`;
    if (unique.has(full)) return false;
    unique.add(full);
    names.push(full);
    ended = false;
    return true;
  };
  const readLevelRow = (
    obj: Record<string, unknown>,
    otherKey: string
  ): boolean => {
    if (!isNat(obj.il) || obj.il !== levels.length) return false;
    const v = obj[otherKey];
    let node: LevelNode;
    let hasP: boolean;
    switch (otherKey) {
      case "succ":
        if (!isLevel(v)) return false;
        node = { succ: v };
        hasP = levelHasParam[v] === true;
        break;
      case "param":
        if (!isName(v)) return false;
        node = { param: v };
        hasP = true;
        break;
      case "max":
        if (!isLevelPair(v)) return false;
        node = { max: v };
        hasP = levelHasParam[v[0]] === true || levelHasParam[v[1]] === true;
        break;
      case "imax":
        if (!isLevelPair(v)) return false;
        node = { imax: v };
        hasP = levelHasParam[v[0]] === true || levelHasParam[v[1]] === true;
        break;
      default:
        return false;
    }
    levels.push(node);
    levelHasParam.push(hasP);
    ended = false;
    return true;
  };
  const readExprRow = (
    obj: Record<string, unknown>,
    otherKey: string
  ): boolean => {
    if (!isNat(obj.ie) || obj.ie !== depths.length) return false;
    const v = obj[otherKey];
    let node: ExprNode;
    let d: number;
    let hasP = false;
    switch (otherKey) {
      case "bvar":
        if (!isNat(v)) return false;
        node = { bvar: v };
        d = v + 1;
        break;
      case "sort":
        if (!isLevel(v)) return false;
        node = { sort: v };
        d = 0;
        hasP = levelHasParam[v] === true;
        break;
      case "const":
        if (
          !isRecord(v) ||
          Rec.keys(v).length !== 2 ||
          !hasOwn(v, "name") ||
          !hasOwn(v, "us") ||
          !isName(v.name) ||
          !isLevelArray(v.us)
        )
          return false;
        references.add(v.name);
        node = { const: { name: v.name, us: v.us } };
        d = 0;
        for (const u of v.us)
          if (levelHasParam[u] === true) {
            hasP = true;
            break;
          }
        break;
      case "app":
        if (
          !isRecord(v) ||
          Rec.keys(v).length !== 2 ||
          !hasOwn(v, "fn") ||
          !hasOwn(v, "arg") ||
          !isExpr(v.fn) ||
          !isExpr(v.arg)
        )
          return false;
        node = { app: { fn: v.fn, arg: v.arg } };
        d = Math.max(depth(v.fn), depth(v.arg));
        hasP = exprHasParam[v.fn] === true || exprHasParam[v.arg] === true;
        break;
      case "lam":
        if (!isBinder(v)) return false;
        node = { lam: { type: v.type, body: v.body } };
        d = Math.max(depth(v.type), depth(v.body) - 1);
        hasP = exprHasParam[v.type] === true || exprHasParam[v.body] === true;
        break;
      case "forallE":
        if (!isBinder(v)) return false;
        node = { forallE: { type: v.type, body: v.body } };
        d = Math.max(depth(v.type), depth(v.body) - 1);
        hasP = exprHasParam[v.type] === true || exprHasParam[v.body] === true;
        break;
      case "letE":
        if (
          !isRecord(v) ||
          Rec.keys(v).length !== 5 ||
          !hasOwn(v, "name") ||
          !hasOwn(v, "type") ||
          !hasOwn(v, "value") ||
          !hasOwn(v, "body") ||
          !hasOwn(v, "nondep") ||
          !isPrefix(v.name) ||
          !isExpr(v.type) ||
          !isExpr(v.value) ||
          !isExpr(v.body) ||
          !isBool(v.nondep)
        )
          return false;
        node = {
          letE: {
            type: v.type,
            value: v.value,
            body: v.body,
            nondep: v.nondep,
          },
        };
        d = Math.max(depth(v.type), depth(v.value), depth(v.body) - 1);
        hasP =
          exprHasParam[v.type] === true ||
          exprHasParam[v.value] === true ||
          exprHasParam[v.body] === true;
        break;
      case "proj":
        if (
          !isRecord(v) ||
          Rec.keys(v).length !== 3 ||
          !hasOwn(v, "typeName") ||
          !hasOwn(v, "idx") ||
          !hasOwn(v, "struct") ||
          !isName(v.typeName) ||
          !isNat(v.idx) ||
          !isExpr(v.struct)
        )
          return false;
        references.add(v.typeName);
        node = {
          proj: { typeName: v.typeName, idx: v.idx, struct: v.struct },
        };
        d = depth(v.struct);
        hasP = exprHasParam[v.struct] === true;
        break;
      case "natVal":
        if (typeof v !== "string" || !NAT_LIT_RE.test(v)) return false;
        node = { natVal: v };
        d = 0;
        break;
      case "byteArrayVal":
        if (!v320 || typeof v !== "string" || !/^(?:[0-9a-f]{2})*$/u.test(v))
          return false;
        node = { byteArrayVal: v };
        d = 0;
        break;
      case "strVal":
        if (!isWfText(v)) return false;
        node = { strVal: v };
        d = 0;
        break;
      case "mdata":
        if (
          !isRecord(v) ||
          Rec.keys(v).length !== 2 ||
          !hasOwn(v, "data") ||
          !hasOwn(v, "expr") ||
          !isExpr(v.expr) ||
          Option.isNone(decodeMdataData(v.data))
        )
          return false;
        node = { mdata: { expr: v.expr } };
        d = depth(v.expr);
        hasP = exprHasParam[v.expr] === true;
        break;
      default:
        return false;
    }
    exprs.push(node);
    exprHasParam.push(hasP);
    depths.push(d);
    ended = false;
    return true;
  };
  const readInductiveRow = (v: unknown): boolean => {
    const ind = parseInductiveRow(
      v320,
      v,
      isName,
      isClosed,
      isNameArray,
      isNonEmptyNames
    );
    if (ind === undefined) return false;
    const { types, ctors, recs } = ind;
    ended = true;
    const ids = Arr.map(types, (t) => t.name);
    const constructors = Arr.map(ctors, (c) => c.name);
    const okShape =
      Arr.every(
        types,
        (t) =>
          Arr.every(t.ctors, (c) => constructors.includes(c)) &&
          Arr.every(t.all, (i) => ids.includes(i))
      ) &&
      Arr.every(ctors, (c) => ids.includes(c.induct)) &&
      Arr.every(
        recs,
        (r) =>
          Arr.every(r.rules, (rule) => constructors.includes(rule.ctor)) &&
          Arr.every(r.all, (i) => ids.includes(i))
      );
    if (!okShape) return false;
    const allDecls = [...types, ...ctors, ...recs];
    const isReserved = Arr.some(allDecls, (d) =>
      RESERVED_KERNEL_NAMES.has(names[d.name] ?? "")
    );
    if (isReserved || collectIndex) {
      const blockDeps = new Set<string>();
      const addDeps = (root: number) => {
        if (!collectIndex) return true;
        const ds = collectDeps(root);
        if (ds === undefined) return false;
        for (const d of ds) blockDeps.add(d);
        return true;
      };
      const fpTypes: Array<S.Json> = [];
      for (const t of types) {
        const td = hashExpr(t.type, t.levelParams);
        if (td === undefined || !addDeps(t.type)) return false;
        fpTypes.push({
          name: names[t.name] ?? "",
          levelParamCount: t.levelParams.length,
          typeDigest: td,
          isUnsafe: t.isUnsafe,
          isRec: t.isRec,
          ...t.flags,
          numParams: t.numParams,
          numIndices: t.numIndices,
          numNested: t.numNested,
          ctors: Arr.map(t.ctors, (c) => names[c] ?? ""),
          all: Arr.map(t.all, (i) => names[i] ?? ""),
        });
      }
      const fpCtors: Array<S.Json> = [];
      for (const c of ctors) {
        const td = hashExpr(c.type, c.levelParams);
        if (td === undefined || !addDeps(c.type)) return false;
        fpCtors.push({
          name: names[c.name] ?? "",
          induct: names[c.induct] ?? "",
          cidx: c.cidx,
          numParams: c.numParams,
          numFields: c.numFields,
          isUnsafe: c.isUnsafe,
          levelParamCount: c.levelParams.length,
          typeDigest: td,
        });
      }
      const fpRecs: Array<S.Json> = [];
      for (const r of recs) {
        const td = hashExpr(r.type, r.levelParams);
        if (td === undefined || !addDeps(r.type)) return false;
        const rules: Array<S.Json> = [];
        for (const rule of r.rules) {
          const rd = hashExpr(rule.rhs, r.levelParams);
          if (rd === undefined || !addDeps(rule.rhs)) return false;
          rules.push({
            ctor: names[rule.ctor] ?? "",
            nfields: rule.nfields,
            rhsDigest: rd,
          });
        }
        fpRecs.push({
          name: names[r.name] ?? "",
          all: Arr.map(r.all, (i) => names[i] ?? ""),
          k: r.k,
          isUnsafe: r.isUnsafe,
          numParams: r.numParams,
          numIndices: r.numIndices,
          numMotives: r.numMotives,
          numMinors: r.numMinors,
          levelParamCount: r.levelParams.length,
          typeDigest: td,
          rules,
        });
      }
      const blockDigest = digest({
        types: fpTypes,
        ctors: fpCtors,
        recs: fpRecs,
      });
      if (isReserved) {
        const t0 = types[0];
        if (types.length !== 1 || t0 === undefined) return false;
        const pins = v320 ? pins320 : pins310;
        const pin = lookupPin(pins, names[t0.name] ?? "");
        if (pin === undefined || blockDigest !== pin) return false;
      }
      if (collectIndex) {
        const deps = Arr.fromIterable(blockDeps);
        for (const d of allDecls) {
          const dn = names[d.name];
          if (dn !== undefined)
            decls.set(dn, { kind: "inductive", blockDigest, deps });
        }
      }
    }
    return Arr.every(allDecls, (d) => declare(d.name));
  };
  const readQuotRow = (v: unknown): boolean => {
    if (
      !isRecord(v) ||
      Rec.keys(v).length !== 4 ||
      !hasOwn(v, "name") ||
      !hasOwn(v, "levelParams") ||
      !hasOwn(v, "type") ||
      !hasOwn(v, "kind") ||
      !isName(v.name) ||
      !isNameArray(v.levelParams) ||
      !isClosed(v.type) ||
      v320 ||
      !isQuotKind(v.kind)
    )
      return false;
    const q = {
      name: v.name,
      levelParams: v.levelParams,
      type: v.type,
      kind: v.kind,
    };
    ended = true;
    const qname = names[q.name] ?? "";
    const pin = lookupPin(PINNED_QUOTS, qname);
    const td = hashExpr(q.type, q.levelParams);
    if (
      pin === undefined ||
      q.kind !== pin.kind ||
      q.levelParams.length !== pin.levelParamCount ||
      td !== pin.typeDigest
    )
      return false;
    if (collectIndex) {
      const deps = collectDeps(q.type);
      if (deps === undefined) return false;
      decls.set(qname, {
        kind: "quot",
        quotKind: q.kind,
        levelParamCount: q.levelParams.length,
        typeDigest: td,
        deps,
      });
    }
    return declare(q.name);
  };
  const readAxiomRow = (v: unknown): boolean => {
    if (
      !isRecord(v) ||
      Rec.keys(v).length !== 4 ||
      !hasOwn(v, "name") ||
      !hasOwn(v, "levelParams") ||
      !hasOwn(v, "type") ||
      !hasOwn(v, "isUnsafe") ||
      !isName(v.name) ||
      !isNameArray(v.levelParams) ||
      !isClosed(v.type) ||
      v.isUnsafe !== false
    )
      return false;
    const a = {
      name: v.name,
      levelParams: v.levelParams,
      type: v.type,
      isUnsafe: false as const,
    };
    ended = true;
    const aname = names[a.name] ?? "";
    const pin = lookupPin(PINNED_AXIOMS, aname);
    const td = hashExpr(a.type, a.levelParams);
    if (
      (v320 && aname === "Quot.sound") ||
      !permitted(aname) ||
      pin === undefined ||
      a.levelParams.length !== pin.levelParamCount ||
      td !== pin.typeDigest
    )
      return false;
    axioms.add(aname);
    if (collectIndex) {
      const deps = collectDeps(a.type);
      if (deps === undefined) return false;
      decls.set(aname, {
        kind: "axiom",
        levelParamCount: a.levelParams.length,
        typeDigest: td,
        deps,
      });
    }
    return declare(a.name);
  };
  const readDefOrThmRow = (v: unknown, isDef: boolean): boolean => {
    if (!isRecord(v)) return false;
    const keys = Rec.keys(v);
    if (keys.length !== (isDef ? 7 : 5)) return false;
    if (
      !hasOwn(v, "name") ||
      !hasOwn(v, "levelParams") ||
      !hasOwn(v, "type") ||
      !hasOwn(v, "all") ||
      !hasOwn(v, "value") ||
      !isName(v.name) ||
      !isNameArray(v.levelParams) ||
      !isClosed(v.type) ||
      !isNonEmptyNames(v.all) ||
      !isClosed(v.value)
    )
      return false;
    if (isDef) {
      if (
        !hasOwn(v, "hints") ||
        !hasOwn(v, "safety") ||
        !isHints(v.hints) ||
        v.safety !== "safe"
      )
        return false;
    }
    ended = true;
    const { name, levelParams, type, all, value } = v;
    const dname = names[name] ?? "";
    if (RESERVED_KERNEL_NAMES.has(dname)) return false;
    Arr.forEach(all, (i) => references.add(i));
    if (!all.includes(name)) return false;
    if (!isDef && dname !== "") theorems.add(dname);
    if (collectIndex) {
      const td = hashExpr(type, levelParams);
      const typeDeps = collectDeps(type);
      if (td === undefined || typeDeps === undefined) return false;
      if (isDef) {
        const vd = hashExpr(value, levelParams);
        const valDeps = collectDeps(value);
        if (vd === undefined || valDeps === undefined) return false;
        decls.set(dname, {
          kind: "def",
          levelParamCount: levelParams.length,
          typeDigest: td,
          valueDigest: vd,
          safety: "safe",
          deps: Arr.fromIterable(new Set([...typeDeps, ...valDeps])),
        });
      } else {
        decls.set(dname, {
          kind: "thm",
          levelParamCount: levelParams.length,
          typeDigest: td,
          deps: typeDeps,
        });
      }
    }
    return declare(name);
  };
  const read = (value: unknown): boolean => {
    if (!isRecord(value)) return false;
    const keys = Rec.keys(value);
    if (keys.length === 2) {
      const [k0, k1] = keys;
      if (k0 === "ie") return readExprRow(value, k1 ?? "");
      if (k1 === "ie") return readExprRow(value, k0 ?? "");
      if (k0 === "in") return readNameRow(value, k1 ?? "");
      if (k1 === "in") return readNameRow(value, k0 ?? "");
      if (k0 === "il") return readLevelRow(value, k1 ?? "");
      if (k1 === "il") return readLevelRow(value, k0 ?? "");
      return false;
    }
    if (keys.length === 1) {
      const k = keys[0];
      if (k === "def") return readDefOrThmRow(value.def, true);
      if (k === "thm") return readDefOrThmRow(value.thm, false);
      if (k === "inductive") return readInductiveRow(value.inductive);
      if (k === "quot") return readQuotRow(value.quot);
      if (k === "axiom") return readAxiomRow(value.axiom);
      return false;
    }
    return false;
  };
  return {
    header,
    read,
    index: { decls, theorems, axioms },
    complete: () =>
      ended &&
      declared.size > 0 &&
      Arr.every([...references], (i) => declared.has(i)),
  };
};

export const parseLeanExportArtifact = ({
  artifact,
  collectIndex,
}: {
  readonly artifact: LeanExportArtifact;
  readonly collectIndex: boolean;
}): ExportIndex | undefined => {
  if (!isRecord(artifact)) return undefined;
  const payload = artifact.payload;
  const expectedDigest = artifact.expectedDigest;
  if (!isLeanExportArtifact({ payload, expectedDigest })) return undefined;
  const cached = exportCache.get(artifact);
  if (
    cached !== undefined &&
    cached.payload === payload &&
    cached.expectedDigest === expectedDigest &&
    (!collectIndex || cached.hasIndex)
  )
    return cloneExportIndex(cached.index, collectIndex);
  if (
    C.sha256Digest(payload) !== expectedDigest ||
    !Str.endsWith(payload, "\n")
  )
    return undefined;
  const lines = Str.split(Str.slice(payload, 0, -1), "\n");
  const fast = bunParseJsonlExact({
    text: payload,
    expectedCount: lines.length,
  });
  const reader = makeReader(collectIndex);
  const ok =
    Arr.every(lines, (line, index) => {
      let value: unknown;
      if (fast !== undefined) {
        value = fast[index];
        if (canonical(value) !== line) return false;
      } else {
        const json = parse(line);
        if (Option.isNone(json) || canonical(json.value) !== line) return false;
        value = json.value;
      }
      if (index === 0) return reader.header(value);
      return reader.read(value);
    }) && reader.complete();
  if (!ok) return undefined;
  for (const entry of reader.index.decls.values()) {
    Object.freeze(entry.deps);
    Object.freeze(entry);
  }
  exportCache.set(artifact, {
    payload,
    expectedDigest,
    hasIndex: collectIndex,
    index: reader.index,
  });
  return cloneExportIndex(reader.index, collectIndex);
};

export const validateLeanExportArtifact = (
  artifact: LeanExportArtifact
): boolean =>
  parseLeanExportArtifact({ artifact, collectIndex: false }) !== undefined;

const entryJson = (name: string, e: DeclEntry): S.Json => {
  if (e.kind === "inductive") return [e.kind, name, e.blockDigest];
  if (e.kind === "quot")
    return [e.kind, name, e.quotKind, e.levelParamCount, e.typeDigest];
  const row = [e.kind, name, e.levelParamCount, e.typeDigest];
  return e.kind === "def" ? [...row, e.valueDigest, e.safety] : row;
};

const closureDigest = (
  index: ExportIndex,
  root: string
): C.Sha256Digest | undefined => {
  const visited = new Set<string>();
  const stack: Array<string> = [root];
  while (stack.length > 0) {
    const name = stack.pop();
    if (name === undefined || visited.has(name)) continue;
    const entry = index.decls.get(name);
    if (entry === undefined) return undefined;
    visited.add(name);
    for (const dep of entry.deps) stack.push(dep);
  }
  const rows: Array<S.Json> = [];
  for (const name of Arr.sort(Arr.fromIterable(visited), Order.String)) {
    const entry = index.decls.get(name);
    if (entry === undefined) return undefined;
    rows.push(entryJson(name, entry));
  }
  return digest(rows);
};

export const compareLeanExportStatements = ({
  actual,
  expected,
  requiredClaims = [],
}: {
  readonly actual: LeanExportArtifact;
  readonly expected: LeanExportArtifact;
  readonly requiredClaims?: ReadonlyArray<string>;
}): StatementCompareResult => {
  const actualIdx = parseLeanExportArtifact({
    artifact: actual,
    collectIndex: true,
  });
  if (actualIdx === undefined)
    return { ok: false, reason: "invalid actual export artifact" };
  const expectedIdx = parseLeanExportArtifact({
    artifact: expected,
    collectIndex: true,
  });
  if (expectedIdx === undefined)
    return { ok: false, reason: "invalid compare export artifact" };
  const targets = Arr.sort(
    Arr.fromIterable(
      new Set(requiredClaims.length > 0 ? requiredClaims : expectedIdx.theorems)
    ),
    Order.String
  );
  if (targets.length === 0)
    return { ok: false, reason: "compare artifact declares no theorems" };
  for (const name of targets) {
    if (!expectedIdx.theorems.has(name))
      return {
        ok: false,
        reason: `missing theorem ${name} in compare artifact`,
      };
    if (!actualIdx.theorems.has(name))
      return { ok: false, reason: `missing theorem ${name} in export` };
    const [aDig, eDig] = [
      closureDigest(actualIdx, name),
      closureDigest(expectedIdx, name),
    ];
    if (aDig === undefined || eDig === undefined || aDig !== eDig)
      return { ok: false, reason: `statement mismatch for ${name}` };
  }
  return { ok: true, compared: targets };
};

export const NanodaReport = S.Struct({
  ...C.QuorumCheckerResult.fields,
  digest: C.Sha256Digest,
  axioms: S.Array(C.WellFormedString),
});
type Report = typeof NanodaReport.Type;
const outcomes = {
  proven: "Proven",
  rejected: "Rejected",
  disagreement: "Disagreement",
  inconclusive: "Inconclusive",
} as const;

export const evaluateKernelQuorum = ({
  artifact,
  required,
  reports,
}: {
  artifact: LeanExportArtifact;
  required: ReadonlyArray<C.QuorumKernelSpec>;
  reports: ReadonlyArray<Report>;
}) => {
  if (
    !validateLeanExportArtifact(artifact) ||
    !S.is(S.Array(NanodaReport))(reports) ||
    Arr.some(
      reports,
      (r) =>
        r.digest !== artifact.expectedDigest || !Arr.every(r.axioms, permitted)
    )
  )
    return "Rejected";
  if (!S.is(S.Array(C.QuorumKernelSpec))(required)) return "Inconclusive";
  const ids = Arr.map(required, (k) => k.kernelId);
  if (
    ids.length < 2 ||
    new Set(ids).size !== ids.length ||
    new Set(Arr.map(required, (k) => k.kernelFamily)).size !== ids.length ||
    reports.length !== ids.length ||
    new Set(Arr.map(reports, (r) => r.kernelId)).size !== ids.length
  )
    return "Inconclusive";
  return outcomes[C.evalQuorum(ids, reports)];
};

export const evaluateNanodaQuorum = (
  input: Parameters<typeof evaluateKernelQuorum>[0]
) => evaluateKernelQuorum(input);

export class CheckerUnavailable extends S.TaggedError<
  CheckerUnavailable,
  { readonly brand: unique symbol }
>()("CheckerUnavailable", {}) {}
export interface WasmKernelReplayBackend {
  readonly replay: (
    artifact: LeanExportArtifact
  ) => Effect.Effect<C.QuorumCheckerVerdict, CheckerUnavailable>;
  readonly drop: Effect.Effect<void>;
}

export const makeWasmKernelReplayPool = (
  instantiate: Effect.Effect<WasmKernelReplayBackend, CheckerUnavailable>
) =>
  Effect.gen(function* () {
    const lock = yield* Semaphore.make(1);
    const [get, invalidate] = yield* Effect.cachedInvalidateWithTTL(
      instantiate,
      "Infinity"
    );
    return (artifact: LeanExportArtifact) =>
      lock.withPermits(1)(
        Effect.gen(function* () {
          if (!validateLeanExportArtifact(artifact)) return "reject" as const;
          const kernel = yield* get.pipe(Effect.onError(() => invalidate));
          return yield* kernel
            .replay(artifact)
            .pipe(
              Effect.onError(() => Effect.andThen(invalidate, kernel.drop))
            );
        })
      );
  });
