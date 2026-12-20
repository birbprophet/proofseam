import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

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

const permitted = (name: string) =>
  Arr.some(NANODA_STRICT_AXIOM_CONFIG.permitted_axioms, (a) => a === name);

const digest = (value: S.Json) => C.sha256Digest(canonical(value));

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

const PINNED_INDUCTIVES = {
  Iff: "sha256:b90296c3e507e2092d1522fcee64799f05bf9f7797e27bd082499cf2f2737cf2",
  Eq: "sha256:f62f40a07cd4e57f379759472ea0d6e2270e63067aac0e27a33c97f7e87ee6eb",
  Nonempty:
    "sha256:6fb12596ce24ecb4334592775798ef27284b7d6b42768ec0190482370851f129",
} as const;

const RESERVED_KERNEL_NAMES = new Set<string>([
  "propext",
  "Classical.choice",
  "Quot.sound",
  "Quot",
  "Quot.mk",
  "Quot.lift",
  "Quot.ind",
  "Eq",
  "Eq.refl",
  "Eq.rec",
  "Iff",
  "Iff.intro",
  "Iff.rec",
  "Nonempty",
  "Nonempty.intro",
  "Nonempty.rec",
]);

const distinct = (ids: ReadonlyArray<number>) =>
  new Set(ids).size === ids.length;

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
  | { readonly mdata: { readonly expr: number } };

export const LeanExportArtifact = S.Struct({
  payload: C.WellFormedString,
  expectedDigest: C.Sha256Digest,
});
export type LeanExportArtifact = typeof LeanExportArtifact.Type;

const formatParts = S.Tuple([S.Literal("3"), S.Literal("1"), S.Literal("0")]);
const version = S.String.check(
  S.makeFilter((v) => S.is(formatParts)(Str.split(v, ".")))
);
const Header = S.Struct({
  meta: S.Struct({
    exporter: S.Struct({ name: S.Literal("lean4export"), version }),
    format: S.Struct({ version }),
    lean: S.Struct({
      version: S.String.check(S.isPattern(/^4\.\d+\.\d+$/u)),
      githash: S.String.check(S.isPattern(/^[a-f0-9]{40}$/u)),
    }),
  }),
});
const nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const strict = { onExcessProperty: "error" } as const;
const parse = S.decodeUnknownOption(S.fromJsonString(S.Json));
const canonical = S.encodeSync(S.fromJsonString(S.Json));

type DeclEntry =
  | {
      readonly kind: "thm";
      readonly levelParamCount: number;
      readonly typeDigest: C.Sha256Digest;
      readonly deps: ReadonlyArray<string>;
    }
  | {
      readonly kind: "def";
      readonly levelParamCount: number;
      readonly typeDigest: C.Sha256Digest;
      readonly valueDigest: C.Sha256Digest;
      readonly safety: "safe";
      readonly deps: ReadonlyArray<string>;
    }
  | {
      readonly kind: "axiom";
      readonly levelParamCount: number;
      readonly typeDigest: C.Sha256Digest;
      readonly deps: ReadonlyArray<string>;
    }
  | {
      readonly kind: "quot";
      readonly quotKind: "type" | "ctor" | "lift" | "ind";
      readonly levelParamCount: number;
      readonly typeDigest: C.Sha256Digest;
      readonly deps: ReadonlyArray<string>;
    }
  | {
      readonly kind: "inductive";
      readonly blockDigest: C.Sha256Digest;
      readonly deps: ReadonlyArray<string>;
    };
interface ExportIndex {
  readonly decls: Map<string, DeclEntry>;
  readonly theorems: Set<string>;
}
export type StatementCompareResult =
  | { readonly ok: true; readonly compared: ReadonlyArray<string> }
  | { readonly ok: false; readonly reason: string };

const makeReader = (collectIndex: boolean) => {
  const names = [""];
  const declared = new Set<number>();
  const references = new Set<number>();
  const levels: Array<LevelNode> = [{ zero: true }];
  const exprs: Array<ExprNode> = [];
  const depths: number[] = [];
  const decls = new Map<string, DeclEntry>();
  const theorems = new Set<string>();
  const depth = (i: number) => depths[i] ?? Infinity;
  let ended = false;
  const unique = new Set<string>();
  const ref = (bound: () => number) =>
    nat.check(S.makeFilter((i) => i < bound()));
  const prefix = ref(() => names.length);
  const name = prefix.check(S.isGreaterThan(0));
  const level = ref(() => levels.length);
  const expr = ref(() => depths.length);
  const closed = expr.check(S.makeFilter((i) => depth(i) === 0));
  const pair = S.Tuple([level, level]);
  const natLiteral = S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u));
  const binder = S.Struct({
    name: prefix,
    type: expr,
    body: expr,
    binderInfo: S.Literals([
      "default",
      "implicit",
      "strictImplicit",
      "instImplicit",
    ]),
  });
  const base = { name, levelParams: S.Array(name), type: closed };
  const safe = S.Literal(false);
  const all = S.NonEmptyArray(name);
  const params = { ...base, isUnsafe: safe, numParams: nat };
  const inductive = S.Struct({
    types: S.NonEmptyArray(
      S.Struct({
        ...params,
        all,
        ctors: S.Array(name),
        isRec: S.Boolean,
        isReflexive: S.Boolean,
        numIndices: nat,
        numNested: nat,
      })
    ),
    ctors: S.Array(
      S.Struct({ ...params, cidx: nat, induct: name, numFields: nat })
    ),
    recs: S.Array(
      S.Struct({
        ...params,
        all,
        k: S.Boolean,
        numIndices: nat,
        numMinors: nat,
        numMotives: nat,
        rules: S.Array(S.Struct({ ctor: name, nfields: nat, rhs: closed })),
      })
    ),
  });
  const decode = S.decodeUnknownOption(
    S.Union([
      S.Struct({
        in: nat,
        str: S.Struct({ pre: prefix, str: C.WellFormedString }),
      }),
      S.Struct({ in: nat, num: S.Struct({ pre: prefix, i: nat }) }),
      S.Struct({ il: nat, succ: level }),
      S.Struct({ il: nat, param: name }),
      S.Struct({ il: nat, max: pair }),
      S.Struct({ il: nat, imax: pair }),
      S.Struct({ ie: nat, bvar: nat }),
      S.Struct({ ie: nat, sort: level }),
      S.Struct({ ie: nat, const: S.Struct({ name, us: S.Array(level) }) }),
      S.Struct({ ie: nat, app: S.Struct({ fn: expr, arg: expr }) }),
      S.Struct({ ie: nat, lam: binder }),
      S.Struct({ ie: nat, forallE: binder }),
      S.Struct({
        ie: nat,
        letE: S.Struct({
          name: prefix,
          type: expr,
          value: expr,
          body: expr,
          nondep: S.Boolean,
        }),
      }),
      S.Struct({
        ie: nat,
        proj: S.Struct({ typeName: name, idx: nat, struct: expr }),
      }),
      S.Struct({ ie: nat, natVal: natLiteral }),
      S.Struct({ ie: nat, strVal: C.WellFormedText }),
      S.Struct({
        ie: nat,
        mdata: S.Struct({ data: S.Record(C.WellFormedString, S.Json), expr }),
      }),
      S.Struct({
        quot: S.Struct({
          ...base,
          kind: S.Literals(["type", "ctor", "lift", "ind"]),
        }),
      }),
      S.Struct({ axiom: S.Struct({ ...base, isUnsafe: safe }) }),
      S.Struct({
        def: S.Struct({
          ...base,
          all,
          hints: S.Union([
            S.Struct({ regular: nat }),
            S.Literals(["abbrev", "opaque"]),
          ]),
          safety: S.Literal("safe"),
          value: closed,
        }),
      }),
      S.Struct({ thm: S.Struct({ ...base, all, value: closed }) }),
      S.Struct({ inductive }),
    ]),
    strict
  );
  const hashLevel = (
    root: number,
    lp: ReadonlyArray<number>,
    memo: Map<number, C.Sha256Digest>
  ): C.Sha256Digest | undefined => {
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      if (memo.has(id)) continue;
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
      if ("zero" in node) memo.set(id, digest(["zero"]));
      else if ("succ" in node) {
        const inner = memo.get(node.succ);
        if (inner === undefined) return undefined;
        memo.set(id, digest(["succ", inner]));
      } else if ("param" in node) {
        const idx = lp.indexOf(node.param);
        if (idx < 0) return undefined;
        memo.set(id, digest(["param", idx]));
      } else {
        const [a, b] = "max" in node ? node.max : node.imax;
        const ha = memo.get(a);
        const hb = memo.get(b);
        if (ha === undefined || hb === undefined) return undefined;
        memo.set(id, digest(["max" in node ? "max" : "imax", ha, hb]));
      }
    }
    return memo.get(root);
  };
  const hashExpr = (
    root: number,
    lp: ReadonlyArray<number>
  ): C.Sha256Digest | undefined => {
    if (!distinct(lp)) return undefined;
    const lm = new Map<number, C.Sha256Digest>();
    const memo = new Map<number, C.Sha256Digest>();
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      if (memo.has(id)) continue;
      const node = exprs[id];
      if (node === undefined) return undefined;
      if (!expanded) {
        stack.push([id, true]);
        if ("app" in node)
          stack.push([node.app.fn, false], [node.app.arg, false]);
        else if ("lam" in node)
          stack.push([node.lam.type, false], [node.lam.body, false]);
        else if ("forallE" in node)
          stack.push([node.forallE.type, false], [node.forallE.body, false]);
        else if ("letE" in node)
          stack.push(
            [node.letE.type, false],
            [node.letE.value, false],
            [node.letE.body, false]
          );
        else if ("proj" in node) stack.push([node.proj.struct, false]);
        else if ("mdata" in node) stack.push([node.mdata.expr, false]);
        continue;
      }
      if ("bvar" in node) memo.set(id, digest(["bvar", node.bvar]));
      else if ("natVal" in node) memo.set(id, digest(["natVal", node.natVal]));
      else if ("strVal" in node) memo.set(id, digest(["strVal", node.strVal]));
      else if ("sort" in node) {
        const u = hashLevel(node.sort, lp, lm);
        if (u === undefined) return undefined;
        memo.set(id, digest(["sort", u]));
      } else if ("const" in node) {
        const cname = names[node.const.name];
        if (cname === undefined) return undefined;
        const us: Array<C.Sha256Digest> = [];
        for (const u of node.const.us) {
          const hu = hashLevel(u, lp, lm);
          if (hu === undefined) return undefined;
          us.push(hu);
        }
        memo.set(id, digest(["const", cname, us]));
      } else if ("app" in node) {
        const fn = memo.get(node.app.fn);
        const arg = memo.get(node.app.arg);
        if (fn === undefined || arg === undefined) return undefined;
        memo.set(id, digest(["app", fn, arg]));
      } else if ("lam" in node || "forallE" in node) {
        const b = "lam" in node ? node.lam : node.forallE;
        const t = memo.get(b.type);
        const body = memo.get(b.body);
        if (t === undefined || body === undefined) return undefined;
        memo.set(id, digest(["lam" in node ? "lam" : "forallE", t, body]));
      } else if ("letE" in node) {
        const t = memo.get(node.letE.type);
        const v = memo.get(node.letE.value);
        const body = memo.get(node.letE.body);
        if (t === undefined || v === undefined || body === undefined)
          return undefined;
        memo.set(id, digest(["letE", t, v, body, node.letE.nondep]));
      } else if ("proj" in node) {
        const tn = names[node.proj.typeName];
        const st = memo.get(node.proj.struct);
        if (tn === undefined || st === undefined) return undefined;
        memo.set(id, digest(["proj", tn, node.proj.idx, st]));
      } else {
        const inner = memo.get(node.mdata.expr);
        if (inner === undefined) return undefined;
        memo.set(id, inner);
      }
    }
    return memo.get(root);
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
      } else if ("app" in node) stack.push(node.app.fn, node.app.arg);
      else if ("lam" in node) stack.push(node.lam.type, node.lam.body);
      else if ("forallE" in node)
        stack.push(node.forallE.type, node.forallE.body);
      else if ("letE" in node)
        stack.push(node.letE.type, node.letE.value, node.letE.body);
      else if ("proj" in node) {
        const tn = names[node.proj.typeName];
        if (tn === undefined) return undefined;
        out.add(tn);
        stack.push(node.proj.struct);
      } else if ("mdata" in node) stack.push(node.mdata.expr);
    }
    return Arr.fromIterable(out);
  };
  const declare = (id: number) => {
    if (declared.has(id)) return false;
    declared.add(id);
    return true;
  };
  const read = (value: unknown) => {
    const decoded = decode(value);
    if (Option.isNone(decoded)) return false;
    const row = decoded.value;
    ended = !("in" in row || "il" in row || "ie" in row);
    if ("in" in row) {
      const parent = names["str" in row ? row.str.pre : row.num.pre];
      if (row.in !== names.length || parent === undefined) return false;
      const part = "str" in row ? row.str.str : String(row.num.i);
      if (part === "" || Str.includes(part, ".")) return false;
      const full = parent === "" ? part : `${parent}.${part}`;
      if (unique.has(full)) return false;
      unique.add(full);
      names.push(full);
      return true;
    }
    if ("il" in row) {
      if (row.il !== levels.length) return false;
      levels.push(row);
      return true;
    }
    if ("ie" in row) {
      if (row.ie !== depths.length) return false;
      if ("const" in row) references.add(row.const.name);
      else if ("proj" in row) references.add(row.proj.typeName);
      exprs.push(row);
      if ("bvar" in row) depths.push(row.bvar + 1);
      else if ("app" in row)
        depths.push(Math.max(depth(row.app.fn), depth(row.app.arg)));
      else if ("lam" in row || "forallE" in row) {
        const b = "lam" in row ? row.lam : row.forallE;
        depths.push(Math.max(depth(b.type), depth(b.body) - 1));
      } else if ("letE" in row)
        depths.push(
          Math.max(
            depth(row.letE.type),
            depth(row.letE.value),
            depth(row.letE.body) - 1
          )
        );
      else if ("proj" in row) depths.push(depth(row.proj.struct));
      else if ("mdata" in row) depths.push(depth(row.mdata.expr));
      else depths.push(0);
      return true;
    }
    if ("inductive" in row) {
      const { types, ctors, recs } = row.inductive;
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
        const fpTypes: Array<S.Json> = [];
        const blockDeps = new Set<string>();
        const addDeps = (root: number) => {
          if (!collectIndex) return true;
          const ds = collectDeps(root);
          if (ds === undefined) return false;
          for (const d of ds) blockDeps.add(d);
          return true;
        };
        for (const t of types) {
          const td = hashExpr(t.type, t.levelParams);
          if (td === undefined || !addDeps(t.type)) return false;
          fpTypes.push({
            name: names[t.name] ?? "",
            levelParamCount: t.levelParams.length,
            typeDigest: td,
            isUnsafe: t.isUnsafe,
            isRec: t.isRec,
            isReflexive: t.isReflexive,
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
          if (types.length !== 1) return false;
          const pin = lookupPin(PINNED_INDUCTIVES, names[types[0].name] ?? "");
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
    }
    if ("quot" in row) {
      const q = row.quot;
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
    }
    if ("axiom" in row) {
      const a = row.axiom;
      const aname = names[a.name] ?? "";
      const pin = lookupPin(PINNED_AXIOMS, aname);
      const td = hashExpr(a.type, a.levelParams);
      if (
        !permitted(aname) ||
        pin === undefined ||
        a.levelParams.length !== pin.levelParamCount ||
        td !== pin.typeDigest
      )
        return false;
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
    }
    const d = "def" in row ? row.def : row.thm;
    const dname = names[d.name] ?? "";
    if (RESERVED_KERNEL_NAMES.has(dname)) return false;
    Arr.forEach(d.all, (i) => references.add(i));
    if (!d.all.includes(d.name)) return false;
    if (collectIndex) {
      const td = hashExpr(d.type, d.levelParams);
      const typeDeps = collectDeps(d.type);
      if (td === undefined || typeDeps === undefined) return false;
      if ("def" in row) {
        const vd = hashExpr(row.def.value, d.levelParams);
        const valDeps = collectDeps(row.def.value);
        if (vd === undefined || valDeps === undefined) return false;
        const deps = Arr.fromIterable(new Set([...typeDeps, ...valDeps]));
        decls.set(dname, {
          kind: "def",
          levelParamCount: d.levelParams.length,
          typeDigest: td,
          valueDigest: vd,
          safety: row.def.safety,
          deps,
        });
      } else {
        decls.set(dname, {
          kind: "thm",
          levelParamCount: d.levelParams.length,
          typeDigest: td,
          deps: typeDeps,
        });
        theorems.add(dname);
      }
    }
    return declare(d.name);
  };
  return {
    read,
    index: { decls, theorems },
    complete: () =>
      ended &&
      declared.size > 0 &&
      Arr.every([...references], (i) => declared.has(i)),
  };
};

const parseLeanExportArtifact = (
  artifact: LeanExportArtifact,
  collectIndex: boolean
): ExportIndex | undefined => {
  if (!S.is(LeanExportArtifact)(artifact)) return undefined;
  const { payload, expectedDigest } = artifact;
  if (
    C.sha256Digest(payload) !== expectedDigest ||
    !Str.endsWith(payload, "\n")
  )
    return undefined;
  const lines = Str.split(Str.slice(payload, 0, -1), "\n");
  const reader = makeReader(collectIndex);
  const ok =
    Arr.every(lines, (line, index) => {
      const json = parse(line);
      if (Option.isNone(json) || canonical(json.value) !== line) return false;
      if (index === 0)
        return Option.isSome(S.decodeUnknownOption(Header, strict)(json.value));
      return reader.read(json.value);
    }) && reader.complete();
  return ok ? reader.index : undefined;
};

export const validateLeanExportArtifact = (
  artifact: LeanExportArtifact
): boolean => parseLeanExportArtifact(artifact, false) !== undefined;

const entryJson = (name: string, e: DeclEntry): S.Json => {
  if (e.kind === "thm") return ["thm", name, e.levelParamCount, e.typeDigest];
  if (e.kind === "def")
    return [
      "def",
      name,
      e.levelParamCount,
      e.typeDigest,
      e.valueDigest,
      e.safety,
    ];
  if (e.kind === "axiom")
    return ["axiom", name, e.levelParamCount, e.typeDigest];
  if (e.kind === "quot")
    return ["quot", name, e.quotKind, e.levelParamCount, e.typeDigest];
  return ["inductive", name, e.blockDigest];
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
  const sorted = Arr.sort(Arr.fromIterable(visited), Order.String);
  const rows: Array<S.Json> = [];
  for (const name of sorted) {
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
  const actualIdx = parseLeanExportArtifact(actual, true);
  if (actualIdx === undefined)
    return { ok: false, reason: "invalid actual export artifact" };
  const expectedIdx = parseLeanExportArtifact(expected, true);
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
    const aDig = closureDigest(actualIdx, name);
    const eDig = closureDigest(expectedIdx, name);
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

export const evaluateNanodaQuorum = ({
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
    new Set(ids).size !== ids.length ||
    new Set(Arr.map(required, (k) => k.kernelFamily)).size < 2
  )
    return "Inconclusive";
  return outcomes[C.evalQuorum(ids, reports)];
};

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
