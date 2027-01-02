import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";
import { permitted } from "./axioms.ts";
import { strict, digest } from "./encoding.ts";
import { makeExpressionTable } from "./expressions.ts";
import { nanodaQuorumPins } from "./pins.ts";

const {
  PINNED_AXIOMS,
  PINNED_QUOTS,
  RESERVED_KERNEL_NAMES,
  hasOwn,
  isHints,
  isQuotKind,
  isRecord,
  lookupPin,
  parseInductiveRow,
  pins310,
  pins320,
} = nanodaQuorumPins;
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
export type DeclEntry = { readonly deps: ReadonlyArray<string> } & (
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
export interface ExportIndex {
  readonly decls: Map<string, DeclEntry>;
  readonly theorems: Set<string>;
  readonly axioms: Set<string>;
}
const decodeHeader = S.decodeUnknownOption(Header, strict);
export const makeReader = (collectIndex: boolean) => {
  let v320 = false;
  let ended = false;
  const header = (value: unknown) => {
    const decoded = decodeHeader(value);
    if (Option.isNone(decoded)) return false;
    const { exporter, format } = decoded.value.meta;
    v320 = format.version === "3.2.0";
    return exporter.version === format.version;
  };
  const {
    names,
    references,
    isClosed,
    isName,
    isNameArray,
    isNonEmptyNames,
    hashExpr,
    collectDeps,
    readNameRow,
    readLevelRow,
    readExprRow,
  } = makeExpressionTable(() => {
    ended = false;
  });
  const declared = new Set<number>();
  const decls = new Map<string, DeclEntry>();
  const theorems = new Set<string>();
  const axioms = new Set<string>();

  const declare = (id: number) => {
    if (declared.has(id)) return false;
    declared.add(id);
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
      if (k0 === "ie") return readExprRow(value, k1 ?? "", v320);
      if (k1 === "ie") return readExprRow(value, k0 ?? "", v320);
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
