import { describe, expect, it } from "@effect/vitest";
import { CaseId } from "@proofseam/core/contract";
import * as Ir from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

type RT = Ir.RustType;
type Op = Ir.RustPreconditionOp;
type Pre = Ir.RustPrecondition;
type Sig = Ir.RustFunctionSignature;
type Res = R.Result<unknown, string>;
const { validateRustValue: vVal, renderRustLiteral: rLit } = Ir;
const { validateRustFunctionSignature: checkSig, renderRustType: rt } = Ir;
const { renderAeneasLeanType: lt, validateTypedConformanceVector: vVec } = Ir;
const { renderRustPreconditionExpr: rP, renderLeanPreconditionProp: lP } = Ir;
const sc = (scalar: Ir.RustScalarType): RT => ({ kind: "scalar", scalar });
const [u8, u128, us, is] = [sc("u8"), sc("u128"), sc("usize"), sc("isize")];
const tup = (...elements: Array<RT>): RT => ({ kind: "tuple", elements });
const opt = (inner: RT): RT => ({ kind: "option", inner });
const res = (ok: RT, err: RT): RT => ({ kind: "result", ok, err });
const prm = (name: string, s: Ir.RustScalarType) => ({ name, type: sc(s) });
const p = (op: Op, lhs: string, rhs: Pre["rhs"]): Pre => ({ op, lhs, rhs });
const pp = (o: Op, l: string, n: string) => p(o, l, { kind: "param", name: n });
const pi = (o: Op, l: string, v: string) => p(o, l, { kind: "int", value: v });
const cid = S.decodeSync(CaseId);
const eq = (a: unknown, b: unknown) => expect(a).toBe(b);
const isOk = (r: Res) => eq(R.isSuccess(r), true);
const isNo = (r: Res) => eq(R.isFailure(r), true);
const hasF = (r: Res, s: string) =>
  expect(R.isFailure(r) ? r.failure : "").toContain(s);
const val = (type: unknown, value: unknown, pw = 32) =>
  vVal({ type, value, pointerWidth: pw });
const lit = (type: unknown, value: unknown) => rLit({ type, value });
const okLit = (t: RT, v: unknown, e: string) =>
  expect(lit(t, v)).toStrictEqual(R.succeed(e));
const nOpt = (n: number, t: RT) => Arr.reduce(Arr.replicate(0, n), t, opt);
const nS = (n: number, v: S.Json): S.Json =>
  n < 1 ? v : { some: nS(n - 1, v) };
const uMax = "340282366920938463463374607431768211455";
const uOver = "340282366920938463463374607431768211456";
const iMin = "-170141183460469231731687303715884105728";
const [preR, preDen] = [pp("lt", "r", "den"), pi("ne", "den", "0")];
const f0 = { rustPath: "f", leanName: "F", returnType: u8 };
const uPs = Arr.map(["q", "r", "y", "part", "den"], (n) => prm(n, "u128"));
const accumSig: Sig = {
  rustPath: "math::widening::accum_step",
  leanName: "Math.Widening.accumStep",
  params: [...uPs, prm("over", "bool")],
  returnType: tup(u128, u128, sc("bool")),
  preconditions: [preR, pp("lt", "part", "den"), preDen],
};
const j = JSON.stringify;
const vec = (signature: Sig, id: string, i: unknown, e: unknown) => {
  const vector = { caseId: cid(id), inputJson: j(i), expectedJson: j(e) };
  return vVec({ signature, vector });
};
describe("rust-ir", () => {
  it("validates widening vector, emits Rust/Lean, rejects bad inputs", () => {
    isOk(checkSig(accumSig));
    const rM = "340282366920938463463374607431768211454";
    const x = { q: uMax, r: rM, y: "1", part: "42", den: uMax, over: false };
    isOk(vec(accumSig, "near-max", x, [uMax, "41", true]));
    eq(rt(accumSig.returnType), "(u128, u128, bool)");
    eq(lt(accumSig.returnType), "Aeneas.Std.U128 × Aeneas.Std.U128 × Bool");
    okLit(accumSig.returnType, ["1", "2", false], "(1u128, 2u128, false)");
    eq(`${rP(preR)}|${rP(preDen, "u128")}`, "r < den|den != 0u128");
    eq(`${lP(preR)}|${lP(preDen)}`, "r.val < den.val|den.val ≠ 0");
    const b = { q: "1", r: "2", y: "3", part: "4", den: "10", over: false };
    for (const [id, inp, sub] of [
      ["r-eq-den", { ...b, r: "10" }, "precondition"],
      ["part-gt-den", { ...b, part: "11" }, "precondition"],
      ["den-zero", { ...b, r: "0", part: "0", den: "0" }, "precondition"],
      ["missing", { q: "1", r: "2", y: "3", part: "4", den: "10" }, "missing"],
      ["excess", { ...b, extra: "1" }, "unexpected"],
      ["u128-over", { ...b, q: uOver }, "out of range"],
    ] as const)
      hasF(vec(accumSig, id, inp, ["0", "0", false]), sub);
    for (const w of ["01", "-0", "+1", " 1", "1 "]) hasF(val(u128, w), "canon");
    hasF(val(u128, 1), "decimal string");
    hasF(val(sc("i8"), "-129"), "out of range");
  });
  it("handles composites, Aeneas Result, sig errors, depth, tuple cap", () => {
    const oo = opt(opt(sc("u32")));
    eq(rt(oo), "Option<Option<u32>>");
    okLit(oo, { some: { some: "7" } }, "Option::Some(Option::Some(7u32))");
    okLit(oo, { some: { none: true } }, "Option::Some(Option::None::<u32>)");
    okLit(oo, { none: true }, "Option::None::<Option<u32>>");
    const aeR = "Aeneas.Std.core.result.Result";
    const rT = res(tup(sc("i128"), sc("bool")), u8);
    eq(rt(rT), "Result<(i128, bool), u8>");
    eq(lt(rT), `${aeR} (Aeneas.Std.I128 × Bool) Aeneas.Std.U8`);
    const okE = `Result::<(i128, bool), u8>::Ok((${iMin}i128, true))`;
    okLit(rT, { ok: [iMin, true] }, okE);
    const rr = res(res(u8, u8), u8);
    eq(lt(rr), `${aeR} (${aeR} Aeneas.Std.U8 Aeneas.Std.U8) Aeneas.Std.U8`);
    const nt = tup(tup(u8, sc("u16")), tup(sc("i32"), sc("bool")));
    eq(rt(nt), "((u8, u16), (i32, bool))");
    eq(lt(nt), "(Aeneas.Std.U8 × Aeneas.Std.U16) × (Aeneas.Std.I32 × Bool)");
    for (const v of [{ some: "1", x: 1 }, { none: false }, {}])
      isNo(val(opt(u8), v));
    for (const v of [{ ok: "1", err: "2" }, { ok: "1", x: 1 }, {}])
      isNo(val(res(u8, u8), v));
    const ps = [prm("a", "u64"), prm("b", "u32"), prm("f", "bool")];
    const base: Sig = { ...f0, params: ps };
    const t13 = tup(...Arr.replicate(u8, 13));
    isOk(checkSig({ ...base, returnType: tup(...Arr.replicate(u8, 12)) }));
    const badSigs: Array<[Sig, string]> = [
      [{ ...base, params: [prm("a", "u64"), prm("a", "u64")] }, "Duplicate"],
      [{ ...base, preconditions: [pp("lt", "a", "b")] }, "mismatched"],
      [{ ...base, preconditions: [pi("lt", "f", "1")] }, "non-integer"],
      [{ ...base, preconditions: [pi("lt", "z", "1")] }, "unknown"],
      [{ ...base, preconditions: [pi("lt", "b", "-1")] }, "out of range"],
      [{ ...base, returnType: t13 }, "tuple"],
    ];
    for (const [s, sub] of badSigs) hasF(checkSig(s), sub);
    const [d8, d9, d10k] = [nOpt(8, u8), nOpt(9, u8), nOpt(10_000, u8)];
    const dag = Arr.reduce(Arr.replicate(0, 22), u8, (d) => res(d, d));
    Arr.map([checkSig({ ...base, returnType: d8 }), val(d8, nS(8, "1"))], isOk);
    for (const d of [d9, d10k, dag]) {
      hasF(checkSig({ ...base, returnType: d }), "depth");
      hasF(val(d, { none: true }), "depth");
      hasF(lit(d, { none: true }), "depth");
    }
    const zSig: Sig = { ...f0, params: [] };
    const noS = (x: unknown) => isNo(checkSig(x));
    const pS = (n: string) => ({ ...f0, params: [prm(n, "u8")] });
    const bPre = [{ op: "lt", lhs: "x", rhs: null }];
    const bS = { ...pS("x"), preconditions: bPre };
    for (const n of ["__proto__", "theorem", "yield", "elab"]) noS(pS(n));
    for (const leanName of ["Type", "for", "for.x"]) noS({ ...zSig, leanName });
    for (const r of [null, { ...f0, params: {} }, bS]) noS(r);
    for (const t of [null, { kind: "tuple" }])
      Arr.map([val(t, []), lit(t, 1)], isNo);
    const noId = (f: (x: unknown) => boolean, xs: string) =>
      Arr.map(Str.split(xs, " "), (x) => eq(f(x), false));
    noId(S.is(Ir.RustIdent), "__proto__ constructor prototype _ fn yield");
    noId(S.is(Ir.RustFnPath), "crate::match a::fn a::__proto__");
    const zExp = R.succeed({ caseId: cid("zero"), inputs: {}, expected: "7" });
    expect(vec(zSig, "zero", {}, "7")).toStrictEqual(zExp);
    const noCid = { inputJson: "{}", expectedJson: '"7"' };
    hasF(vVec({ signature: zSig, vector: noCid }), "Invalid vector");
    eq(`${lt(us)}|${lt(is)}`, "Aeneas.Std.Usize|Aeneas.Std.Isize");
    okLit(us, "42", "42usize");
    okLit(is, "-7", "-7isize");
    hasF(val(us, "-1"), "out of range");
    hasF(val(us, "4294967296"), "out of range");
    hasF(val(is, "2147483648"), "out of range");
    isOk(val(us, "4294967296", 64));
    isOk(val(is, "2147483648", 64));
    isOk(val(us, "18446744073709551615", 64));
    isOk(val(is, "9223372036854775807", 64));
    isOk(val(is, "-2147483648"));
    hasF(val(is, "-2147483649"), "out of range");
    isOk(val(is, "-9223372036854775808", 64));
    hasF(val(is, "0", 16), "Invalid pointerWidth");
    const pwSig: Sig = { ...zSig, returnType: us, pointerWidth: 64 };
    isOk(vec(pwSig, "pw", {}, "4294967296"));
    const [geS, leU] = [pi("ge", "s", iMin), pi("le", "u", uMax)];
    const opPre = [leU, pi("eq", "u", uMax), geS, pi("gt", "u", "0")];
    const ps2 = [prm("u", "u128"), prm("s", "i128")];
    const opSig: Sig = { ...f0, params: ps2, preconditions: opPre };
    const bIn = { u: uMax, s: iMin };
    Arr.map([checkSig(opSig), vec(opSig, "ops-ok", bIn, "0")], isOk);
  });
});
