import * as Arr from "effect/Array";
import * as Fn from "effect/Function";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { ConformanceVector, WellFormedString } from "../contract/index.ts";
import { formatSchemaIssueSummary } from "./rust-spec.ts";

const DEPTH_ERR = "Type nesting exceeds max depth 8";
const okArity = Num.between({ minimum: 2, maximum: 12 });
const { Struct: St, Literal: Lit } = S;
const ObjStr = S.fromJsonString(S.Record(S.String, S.Unknown));
const U_INTS = ["u8", "u16", "u32", "u64", "u128", "usize"] as const;
const I_INTS = ["i8", "i16", "i32", "i64", "i128", "isize"] as const;
const pat = (re: RegExp) => WellFormedString.check(S.isPattern(re));
const kwFilter = (words: string, sep: string) => {
  const set = new Set(Str.split(words, " "));
  return S.makeFilter(
    (s: string) =>
      Arr.every(Str.split(s, sep), (x) => !set.has(x)) || "reserved identifier"
  );
};
const RUST_KW =
  "__proto__ constructor prototype _ abstract as async await become box break const continue crate do dyn else enum extern false final fn for gen if impl in let loop macro match mod move mut override priv pub ref return self Self static struct super trait true try type typeof unsafe unsized use virtual where while yield";
const LEAN_KW =
  "_ Prop Sort Type abbrev at attribute axiom by calc catch class decreasing_by def deriving do elab elab_rules else end example exists export extends false finally for from fun have if import in include inductive infix infixl infixr instance lemma let local macro macro_rules match mutual namespace nofun nomatch noncomputable notation omit opaque open partial postfix prefix private protected rec return scoped section set_option show sorry structure suffices syntax termination_by then theorem this true try universe unless unsafe variable where with";
const rustKw = kwFilter(RUST_KW, "::");
const leanKw = kwFilter(LEAN_KW, ".");
export const RustIntType = S.Literals([...U_INTS, ...I_INTS]);
export type RustIntType = typeof RustIntType.Type;
export const RustScalarType = S.Literals([...U_INTS, ...I_INTS, "bool"]);
export type RustScalarType = typeof RustScalarType.Type;
export type RustType =
  | { readonly kind: "scalar"; readonly scalar: RustScalarType }
  | { readonly kind: "tuple"; readonly elements: ReadonlyArray<RustType> }
  | {
      readonly kind: "array";
      readonly element: RustType;
      readonly length: number;
    }
  | { readonly kind: "slice"; readonly element: RustType }
  | { readonly kind: "option"; readonly inner: RustType }
  | { readonly kind: "result"; readonly ok: RustType; readonly err: RustType };
type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };
const isObj = (v: unknown): v is Record<string, JsonVal> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
export const MAX_RUST_SEQUENCE_LENGTH = 1024;
export const MAX_KERNEL_SEQUENCE_LENGTH = 64;
export const exceedsKernelSequence = (v: unknown): boolean =>
  Arr.isArray(v)
    ? v.length > MAX_KERNEL_SEQUENCE_LENGTH ||
      Arr.some(v, exceedsKernelSequence)
    : isObj(v) && Arr.some(Rec.values(v), exceedsKernelSequence);
const seqLength = S.Int.check(
  S.isBetween({ minimum: 0, maximum: MAX_RUST_SEQUENCE_LENGTH })
);
const tupFilter = S.makeFilter(
  (xs: ReadonlyArray<RustType>) =>
    okArity(xs.length) || "tuple arity must be 2..12"
);
export const RustType: S.Codec<RustType> = S.suspend(() =>
  S.Union([
    St({ kind: Lit("scalar"), scalar: RustScalarType }),
    St({ kind: Lit("tuple"), elements: S.Array(RustType).check(tupFilter) }),
    St({ kind: Lit("array"), element: RustType, length: seqLength }),
    St({ kind: Lit("slice"), element: RustType }),
    St({ kind: Lit("option"), inner: RustType }),
    St({ kind: Lit("result"), ok: RustType, err: RustType }),
  ])
);
const R_PATH = /^[a-z_][a-z0-9_]*(?:::[a-z_][a-z0-9_]*)*$/u;
const L_PATH = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u;
export const RustIdent = pat(/^[a-z_][a-z0-9_]*$/u).check(rustKw);
const ParamIdent = RustIdent.check(leanKw);
export const RustFnPath = pat(R_PATH).check(rustKw);
export const LeanQualifiedIdent = pat(L_PATH).check(leanKw);
export const SignedOrUnsignedDecimalString = pat(/^(?:0|-?[1-9]\d*)$/u);
export const RustParam = St({ name: ParamIdent, type: RustType });
export type RustParam = typeof RustParam.Type;
const OP_LIST = ["lt", "le", "gt", "ge", "eq", "ne"] as const;
export const RustPreconditionOp = S.Literals(OP_LIST);
export type RustPreconditionOp = typeof RustPreconditionOp.Type;
export const RustPreconditionRhs = S.Union([
  St({ kind: Lit("param"), name: ParamIdent }),
  St({ kind: Lit("int"), value: SignedOrUnsignedDecimalString }),
]);
export type RustPreconditionRhs = typeof RustPreconditionRhs.Type;
export const RustPrecondition = St({
  op: RustPreconditionOp,
  lhs: ParamIdent,
  rhs: RustPreconditionRhs,
});
export type RustPrecondition = typeof RustPrecondition.Type;
export const MAX_ROUNDING_TOLERANCE_UNITS = 1;
export const RoundingTolerance = St({
  maxUnits: S.Int.check(
    S.isBetween({ minimum: 1, maximum: MAX_ROUNDING_TOLERANCE_UNITS })
  ),
  reason: WellFormedString.check(
    S.makeFilter((s: string) => Str.trim(s) !== "" || "blank reason")
  ),
});
export type RoundingTolerance = typeof RoundingTolerance.Type;
export const RustFunctionSignature = St({
  rustPath: RustFnPath,
  leanName: LeanQualifiedIdent,
  params: S.Array(RustParam),
  returnType: RustType,
  preconditions: S.optionalKey(S.Array(RustPrecondition)),
  pointerWidth: S.optionalKey(S.Literals([32, 64])),
  roundingTolerance: S.optionalKey(RoundingTolerance),
});
export type RustFunctionSignature = typeof RustFunctionSignature.Type;
export interface ValidatedTypedConformanceVector {
  readonly caseId: ConformanceVector["caseId"];
  readonly inputs: Readonly<Record<string, S.Json>>;
  readonly expected: S.Json;
}
type Res<A> = R.Result<A, string>;
const OPS = {
  lt: ["<", "<", (a: bigint, b: bigint) => a < b],
  le: ["<=", "≤", (a: bigint, b: bigint) => a <= b],
  gt: [">", ">", (a: bigint, b: bigint) => a > b],
  ge: [">=", "≥", (a: bigint, b: bigint) => a >= b],
  eq: ["==", "=", (a: bigint, b: bigint) => a === b],
  ne: ["!=", "≠", (a: bigint, b: bigint) => a !== b],
} as const;
const { fail, succeed: ok, isFailure } = R;
const intOf = (t: RustType): RustIntType | undefined =>
  t.kind === "scalar" && S.is(RustIntType)(t.scalar) ? t.scalar : undefined;
const parseIntLit = (t: RustIntType, raw: unknown, pw = 32): Res<bigint> => {
  if (typeof raw !== "string") return fail(`expected decimal string for ${t}`);
  if (!/^(?:0|-?[1-9]\d*)$/u.test(raw))
    return fail(`non-canonical decimal "${raw}"`);
  if (raw.length > 40) return fail(`${raw} out of range for ${t}`);
  const b = Str.endsWith("size")(t) ? BigInt(pw) : BigInt(Str.slice(1)(t));
  const [min, max] = Str.startsWith("i")(t)
    ? [-(1n << (b - 1n)), (1n << (b - 1n)) - 1n]
    : [0n, (1n << b) - 1n];
  const n = BigInt(raw);
  return n >= min && n <= max ? ok(n) : fail(`${raw} out of range for ${t}`);
};
const checkType = (t: RustType, p: string, d: number): string | undefined => {
  if (d > 8) return `${p}: type depth exceeds 8`;
  if (t.kind === "scalar") return undefined;
  if (t.kind === "slice" && d > 0)
    return `${p}: slice is only valid as a whole parameter type`;
  if (t.kind === "array" || t.kind === "slice")
    return checkType(t.element, `${p}.element`, d + 1);
  const c = (x: RustType, k: string) => checkType(x, `${p}${k}`, d + 1);
  if (t.kind === "option") return c(t.inner, ".inner");
  if (t.kind === "result") return c(t.ok, ".ok") ?? c(t.err, ".err");
  const rs = Arr.map(t.elements, (el, i) => c(el, `[${String(i)}]`));
  const hit = Arr.findFirst(rs, (r): r is string => r !== undefined);
  return hit._tag === "Some" ? hit.value : undefined;
};
const decSig = S.decodeUnknownResult(RustFunctionSignature);
const decType = S.decodeUnknownResult(RustType);
const decVec = S.decodeUnknownResult(ConformanceVector);
const intParam = (m: ReadonlyMap<string, RustType>, name: string) => {
  const t = m.get(name);
  if (t === undefined) return fail(`unknown param "${name}"`);
  const i = intOf(t);
  return i === undefined ? fail(`non-integer "${name}"`) : ok(i);
};
const exceedsRawDepth = (raw: unknown, max: number): boolean => {
  const st: Array<readonly [unknown, number]> = [[raw, 0]];
  let visits = 0;
  for (let t = st.pop(); t !== undefined; t = st.pop()) {
    visits += 1;
    if (visits > 4096) return true;
    if (!Arr.isArray(t[0]) && !isObj(t[0])) continue;
    if (t[1] > max) return true;
    for (const v of Arr.isArray(t[0]) ? t[0] : Rec.values(t[0]))
      if (typeof v === "object" && v !== null) st.push([v, t[1] + 1]);
  }
  return false;
};
const checkSig = (raw: unknown): Res<RustFunctionSignature> => {
  if (exceedsRawDepth(raw, 24)) return fail(DEPTH_ERR);
  const dec = decSig(raw, { onExcessProperty: "error" });
  if (isFailure(dec)) {
    const detail = formatSchemaIssueSummary(dec.failure);
    return fail(
      detail === "" ? "Invalid signature" : `Invalid signature: ${detail}`
    );
  }
  const sig = dec.success;
  const pTypes = new Map<string, RustType>();
  for (const p of sig.params) {
    if (pTypes.has(p.name)) return fail(`Duplicate param "${p.name}"`);
    const err = checkType(p.type, `params.${p.name}`, 0);
    if (err !== undefined) return fail(err);
    pTypes.set(p.name, p.type);
  }
  if (sig.returnType.kind === "slice")
    return fail("returnType: slice is only valid as a whole parameter type");
  const retErr = checkType(sig.returnType, "returnType", 0);
  if (retErr !== undefined) return fail(retErr);
  if (
    sig.roundingTolerance !== undefined &&
    intOf(sig.returnType) === undefined
  )
    return fail("roundingTolerance requires a scalar integer returnType");
  const pw = sig.pointerWidth ?? 32;
  for (const [i, pre] of (sig.preconditions ?? []).entries()) {
    const f = (m: string) => fail(`preconditions[${String(i)}]: ${m}`);
    const li = intParam(pTypes, pre.lhs);
    if (isFailure(li)) return f(li.failure);
    if (pre.rhs.kind === "param") {
      const ri = intParam(pTypes, pre.rhs.name);
      if (isFailure(ri)) return f(ri.failure);
      if (ri.success !== li.success)
        return f(`mismatched types (${li.success} vs ${ri.success})`);
    } else {
      const lit = parseIntLit(li.success, pre.rhs.value, pw);
      if (isFailure(lit)) return f(lit.failure);
    }
  }
  return ok(sig);
};
export const validateRustFunctionSignature = checkSig;
const rt = (t: RustType): string => {
  if (t.kind === "scalar") return t.scalar;
  if (t.kind === "tuple") return `(${Arr.join(Arr.map(t.elements, rt), ", ")})`;
  if (t.kind === "array") return `[${rt(t.element)}; ${String(t.length)}]`;
  if (t.kind === "slice") return `&[${rt(t.element)}]`;
  if (t.kind === "option") return `Option<${rt(t.inner)}>`;
  return `Result<${rt(t.ok)}, ${rt(t.err)}>`;
};
export const renderRustType = rt;
const AE = "Aeneas.Std";
const RESULT = `${AE}.core.result.Result`;
const lt = (t: RustType): string => {
  if (t.kind === "scalar")
    return t.scalar === "bool" ? "Bool" : `${AE}.${Str.capitalize(t.scalar)}`;
  if (t.kind === "tuple") {
    const f = (el: RustType) => (el.kind === "tuple" ? `(${lt(el)})` : lt(el));
    return Arr.join(Arr.map(t.elements, f), " × ");
  }
  const a = (x: RustType) => (x.kind === "scalar" ? lt(x) : `(${lt(x)})`);
  if (t.kind === "array")
    return `${AE}.Array ${a(t.element)} (${AE}.Usize.ofNat ${String(t.length)})`;
  if (t.kind === "slice") return `${AE}.Slice ${a(t.element)}`;
  return t.kind === "option"
    ? `Option ${a(t.inner)}`
    : `${RESULT} ${a(t.ok)} ${a(t.err)}`;
};
export const renderAeneasLeanType = lt;
type ValLit = {
  readonly json: S.Json;
  readonly rust: string;
  readonly lean: string;
};
const leanSequence = (
  kind: "array" | "slice",
  items: ReadonlyArray<string>
) => {
  const list = `[${Arr.join(items, ", ")}]`;
  return kind === "array"
    ? `(_root_.${AE}.Array.from ${list} _root_.rfl)`
    : `(_root_.${AE}.Slice.from ${list} (by scalar_tac))`;
};
const leanInt = (t: RustIntType, n: bigint): string => {
  const ty = `_root_.${AE}.${Str.capitalize(t)}`;
  if (Str.startsWith("u")(t)) return `(${ty}.ofNat (nat_lit ${String(n)}))`;
  const int =
    n < 0n
      ? `_root_.Int.negSucc (nat_lit ${String(-n - 1n)})`
      : `_root_.Int.ofNat (nat_lit ${String(n)})`;
  return `(${ty}.ofInt (${int}))`;
};
type ValInput = { type: unknown; value: unknown; pointerWidth?: number };
const valAt = (t: RustType, v: unknown, p: string, pw = 32): Res<ValLit> => {
  if (t.kind === "scalar") {
    if (t.scalar === "bool")
      return typeof v === "boolean"
        ? ok({ json: v, rust: String(v), lean: `_root_.Bool.${String(v)}` })
        : fail(`${p}: expected boolean`);
    const n = parseIntLit(t.scalar, v, pw);
    if (isFailure(n)) return fail(`${p}: ${n.failure}`);
    const s = String(n.success);
    return ok({
      json: s,
      rust: `${s}${t.scalar}`,
      lean: leanInt(t.scalar, n.success),
    });
  }
  if (t.kind === "tuple") {
    if (!Arr.isArray(v) || v.length !== t.elements.length)
      return fail(`${p}: expected tuple length ${String(t.elements.length)}`);
    const [js, rs, ls]: [Array<S.Json>, Array<string>, Array<string>] = [
      [],
      [],
      [],
    ];
    for (const [i, el] of t.elements.entries()) {
      const r = valAt(el, v[i], `${p}[${String(i)}]`, pw);
      if (isFailure(r)) return r;
      js.push(r.success.json);
      rs.push(r.success.rust);
      ls.push(r.success.lean);
    }
    return ok({
      json: js,
      rust: `(${Arr.join(rs, ", ")})`,
      lean: `(${Arr.join(ls, ", ")})`,
    });
  }
  if (t.kind === "array" || t.kind === "slice") {
    if (!Arr.isArray(v)) return fail(`${p}: expected ${t.kind} elements`);
    if (t.kind === "array" && v.length !== t.length)
      return fail(`${p}: expected array length ${String(t.length)}`);
    if (v.length > MAX_RUST_SEQUENCE_LENGTH)
      return fail(
        `${p}: slice length exceeds ${String(MAX_RUST_SEQUENCE_LENGTH)}`
      );
    return R.map(
      R.all(
        Arr.map(v, (x, i) => valAt(t.element, x, `${p}[${String(i)}]`, pw))
      ),
      (items) => ({
        json: Arr.map(items, (x) => x.json),
        rust: `${t.kind === "slice" ? "&" : ""}[${Arr.join(
          Arr.map(items, (x) => x.rust),
          ", "
        )}]`,
        lean: leanSequence(
          t.kind,
          Arr.map(items, (x) => x.lean)
        ),
      })
    );
  }
  if (!isObj(v) || Rec.keys(v).length !== 1)
    return fail(`${p}: ${t.kind} needs one tag key`);
  const k = Rec.keys(v)[0];
  const w = (x: RustType, key: string, c: string, l: string) =>
    R.map(valAt(x, v[key], `${p}.${key}`, pw), (r) => ({
      json: { [key]: r.json },
      rust: `${c}(${r.rust})`,
      lean: `(_root_.${l} ${r.lean})`,
    }));
  if (t.kind === "option") {
    if (k === "none")
      return v["none"] === true
        ? ok({
            json: { none: true },
            rust: `Option::None::<${rt(t.inner)}>`,
            lean: "_root_.Option.none",
          })
        : fail(`${p}.none: expected true`);
    if (k === "some") return w(t.inner, "some", "Option::Some", "Option.some");
    return fail(`${p}: bad option tag "${k ?? ""}"`);
  }
  const ty = `${rt(t.ok)}, ${rt(t.err)}`;
  if (k === "ok") return w(t.ok, "ok", `Result::<${ty}>::Ok`, `${RESULT}.Ok`);
  if (k === "err")
    return w(t.err, "err", `Result::<${ty}>::Err`, `${RESULT}.Err`);
  return fail(`${p}: bad result tag "${k ?? ""}"`);
};
const ck = (i: ValInput): Res<ValLit> => {
  if (!isObj(i)) return fail("Invalid value input");
  if (i.pointerWidth !== undefined && ![32, 64].includes(i.pointerWidth))
    return fail("Invalid pointerWidth");
  if (exceedsRawDepth(i, 24)) return fail(DEPTH_ERR);
  const dec = decType(i.type, { onExcessProperty: "error" });
  if (isFailure(dec)) {
    const detail = formatSchemaIssueSummary(dec.failure);
    return fail(
      detail === "" ? "Invalid RustType" : `Invalid RustType: ${detail}`
    );
  }
  const err = checkType(dec.success, "$", 0);
  const r = valAt(dec.success, i.value, "$", i.pointerWidth ?? 32);
  return err !== undefined ? fail(err) : r;
};
export const validateRustValue = (i: ValInput) => R.map(ck(i), (r) => r.json);
export const renderRustLiteral = (i: ValInput) => R.map(ck(i), (r) => r.rust);
export const renderAeneasLeanLiteral = (i: ValInput) =>
  R.map(ck(i), (r) => r.lean);
export const renderRustPreconditionExpr: {
  (lhsType: RustIntType | undefined): (pre: RustPrecondition) => string;
  (pre: RustPrecondition, lhsType?: RustIntType): string;
} = Fn.dual(
  (args) => typeof args[0] === "object" && args[0] !== null,
  (p: RustPrecondition, t?: RustIntType): string => {
    const r = p.rhs.kind === "param" ? p.rhs.name : `${p.rhs.value}${t ?? ""}`;
    return `${p.lhs} ${OPS[p.op][0]} ${r}`;
  }
);
export const renderLeanPreconditionProp = (p: RustPrecondition): string =>
  `${p.lhs}.val ${OPS[p.op][1]} ${p.rhs.kind === "param" ? `${p.rhs.name}.val` : p.rhs.value}`;
type VecInput = { readonly signature: unknown; readonly vector: unknown };
export const validateTypedConformanceVector = (i: VecInput) => {
  if (!isObj(i)) return fail("Invalid vector input");
  if (exceedsRawDepth(i, 24)) return fail(DEPTH_ERR);
  const v = decVec(i.vector, { onExcessProperty: "error" });
  if (isFailure(v)) {
    const detail = formatSchemaIssueSummary(v.failure);
    return fail(detail === "" ? "Invalid vector" : `Invalid vector: ${detail}`);
  }
  const sigRes = checkSig(i.signature);
  if (isFailure(sigRes)) return fail(sigRes.failure);
  const sig = sigRes.success;
  const pw = sig.pointerWidth ?? 32;
  const { caseId: id, inputJson, expectedJson } = v.success;
  const f = (m: string) => fail(`${id}: ${m}`);
  const rawIn = S.decodeResult(ObjStr)(inputJson);
  if (isFailure(rawIn)) return f("inputJson must be an object");
  const names = new Set(Arr.map(sig.params, (p) => p.name));
  for (const k of Rec.keys(rawIn.success))
    if (!names.has(k)) return f(`unexpected param "${k}"`);
  const entries: Array<readonly [string, S.Json]> = [];
  const ints = new Map<string, bigint>();
  for (const p of sig.params) {
    if (!Rec.has(rawIn.success, p.name)) return f(`missing param "${p.name}"`);
    const r = valAt(p.type, rawIn.success[p.name], `input.${p.name}`, pw);
    if (isFailure(r)) return f(r.failure);
    entries.push([p.name, r.success.json]);
    if (intOf(p.type) !== undefined && typeof r.success.json === "string")
      ints.set(p.name, BigInt(r.success.json));
  }
  const rawExp = S.decodeResult(S.fromJsonString(S.Json))(expectedJson);
  if (isFailure(rawExp)) return f("invalid expectedJson");
  const exp = valAt(sig.returnType, rawExp.success, "expected", pw);
  if (isFailure(exp)) return f(exp.failure);
  for (const pre of sig.preconditions ?? []) {
    const lhs = ints.get(pre.lhs);
    const rhs =
      pre.rhs.kind === "param" ? ints.get(pre.rhs.name) : BigInt(pre.rhs.value);
    if (lhs === undefined || rhs === undefined || !OPS[pre.op][2](lhs, rhs))
      return f(`precondition violated (${renderRustPreconditionExpr(pre)})`);
  }
  const inputs = Rec.fromEntries(entries);
  return ok({ caseId: id, inputs, expected: exp.success.json });
};
