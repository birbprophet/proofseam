import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { sha256Digest } from "@proofseam/core/contract";
import {
  diffTrace,
  type RustPrecondition,
  validateTypedConformanceVector,
} from "@proofseam/core/realize";
import * as A from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Console from "effect/Console";
import * as Effect from "effect/Effect";
import * as N from "effect/Number";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const grid = [-2147483648, ...Arr.range(-4, 4), 2147483647] as const;
const int = (minimum: number, maximum: number) =>
  A.schema(S.Int.check(S.isBetween({ minimum, maximum })));
const small = int(-4, 4);
const leaf = A.all({
  scale: small,
  offset: small,
  divisor: int(1, 5),
  subtract: A.schema(S.Boolean),
  mod: A.schema(S.Boolean),
});
const program = A.all({
  returns: A.array(
    A.all({ cut: small, except: small, or: A.schema(S.Boolean), value: leaf }),
    { minLength: 1, maxLength: 3 }
  ),
  match: small,
  hit: leaf,
  pivot: small,
  threshold: small,
  low: leaf,
  high: leaf,
});
type Program = typeof program extends A.Arbitrary<infer P> ? P : never;

const concrete = (p: Program, x: number) => {
  const evalLeaf = (v: Program["hit"]) => {
    const n = v.subtract ? x * v.scale - v.offset : x * v.scale + v.offset;
    return v.mod ? n % v.divisor : Math.trunc(n / v.divisor);
  };
  for (const arm of p.returns) {
    const lt = x < arm.cut;
    const different = !(x === arm.except);
    if (arm.or ? lt || different : lt && different) return evalLeaf(arm.value);
  }
  if (x === p.match) return evalLeaf(p.hit);
  return evalLeaf(x < p.pivot ? p.low : p.high);
};

const type = { kind: "scalar", scalar: "i64" } as const;
const SIG_PARAMS = [
  { name: "x", type },
  { name: "result", type },
] as const;
const SIG_CACHE = new Map<
  string,
  Parameters<typeof validateTypedConformanceVector>[0]["signature"]
>();
const signatureFor = (
  lhs: string,
  op: RustPrecondition["op"],
  rhs: number | "x"
) => {
  const key = `${lhs}:${op}:${String(rhs)}`;
  const cached = SIG_CACHE.get(key);
  if (cached !== undefined) return cached;
  const sig = {
    rustPath: "branch",
    leanName: "Branch",
    params: SIG_PARAMS,
    returnType: type,
    preconditions: [
      {
        lhs,
        op,
        rhs:
          rhs === "x"
            ? { kind: "param" as const, name: rhs }
            : { kind: "int" as const, value: String(rhs) },
      },
    ],
  };
  SIG_CACHE.set(key, sig);
  return sig;
};
const predicate = (
  x: number,
  result: bigint,
  lhs: string,
  op: RustPrecondition["op"],
  rhs: number | "x"
) => {
  const expectedJson = JSON.stringify(String(result));
  const checked = validateTypedConformanceVector({
    signature: signatureFor(lhs, op, rhs),
    vector: {
      caseId: "grid",
      inputJson: JSON.stringify({ x: String(x), result: String(result) }),
      expectedJson,
    },
  });
  if (Result.isSuccess(checked)) return true;
  assert.include(checked.failure, "grid: precondition violated (");
  return false;
};

const EXPECTED_FULL = Arr.map(grid, (_, tick) => ({
  tick,
  state: { holds: true },
}));
const EXPECTED_PARTIAL = Arr.dropRight(EXPECTED_FULL, 1);

const lower = (p: Program, x: number) => {
  const test = (op: RustPrecondition["op"], n: number) =>
    predicate(x, 0n, "x", op, n);
  let v = test("lt", p.pivot) ? p.low : p.high;
  if (test("eq", p.match)) v = p.hit;
  for (const arm of Arr.reverse(p.returns)) {
    const take = arm.or
      ? test("lt", arm.cut) || test("ne", arm.except)
      : test("lt", arm.cut) && test("ne", arm.except);
    if (take) v = arm.value;
  }
  const n =
    BigInt(x) * BigInt(v.scale) + BigInt(v.subtract ? -v.offset : v.offset);
  return v.mod ? n % BigInt(v.divisor) : n / BigInt(v.divisor);
};

const check = (p: Program, seed: number) => {
  const rows = Arr.map(grid, (x) => ({ x, y: concrete(p, x), z: lower(p, x) }));
  const ys = Arr.map(rows, (r) => r.y);
  const [min, max] = [Arr.min(ys, N.Order), Arr.max(ys, N.Order)];
  const digest = sha256Digest(JSON.stringify(p));
  const counts = { PROVEN: 0, REFUTED: 0, UNDECIDED: 0 };
  for (const contract of [
    "range",
    "nonnegative",
    "greater",
    "equal",
    "boolean",
    "partial",
  ] as const) {
    const valid = Arr.map(rows, ({ x, y }) => {
      switch (contract) {
        case "nonnegative":
          return y >= 0;
        case "greater":
          return y > x;
        case "boolean":
          return y >= p.threshold === x >= 0;
        case "equal":
          return y === x;
        case "partial":
        case "range":
          return N.between(y, { minimum: min, maximum: max });
      }
    });
    const port = Arr.map(rows, ({ x, z }, tick) => {
      const test = (op: RustPrecondition["op"], rhs: number | "x") =>
        predicate(x, z, "result", op, rhs);
      let holds: boolean;
      if (contract === "greater") holds = test("gt", "x");
      else if (contract === "boolean")
        holds = test("ge", p.threshold) === predicate(x, z, "x", "ge", 0);
      else if (contract === "equal") holds = test("eq", "x");
      else if (contract === "nonnegative") holds = test("ge", 0);
      else holds = test("ge", min) && test("le", max);
      return { tick, state: { holds } };
    });
    const partial = contract === "partial";
    const steps = partial ? Arr.dropRight(port, 1) : port;
    const obligation = JSON.stringify({
      contract,
      min,
      max,
      threshold: p.threshold,
      grid,
    });
    const spec = sha256Digest(obligation);
    const receipt = diffTrace(
      partial ? EXPECTED_PARTIAL : EXPECTED_FULL,
      steps,
      {
        seamId: "branch",
        seed,
        expectedMinTicks: grid.length,
        reference: { entrypoint: "contract", digest: spec },
        port: { entrypoint: "branch", digest },
      }
    );
    const tick = receipt.firstDivergence?.tick;
    if (receipt.verdict === "equivalent") {
      assert.isFalse(partial);
      assert.strictEqual(receipt.ticksChecked, grid.length);
      assert.isTrue(Arr.every(valid, Boolean));
      counts.PROVEN++;
    } else if (receipt.verdict === "diverged") {
      assert.isDefined(tick);
      assert.strictEqual(valid[tick], false);
      counts.REFUTED++;
    } else {
      assert.isTrue(partial);
      assert.strictEqual(receipt.verdict, "incomplete");
      counts.UNDECIDED++;
    }
    if (tick !== undefined) assert.strictEqual(tick, valid.indexOf(false));
    assert.deepStrictEqual(
      Arr.map(port, (s) => s.state.holds),
      valid
    );
  }
  assert.deepStrictEqual(
    Arr.map(rows, (r) => r.z),
    Arr.map(ys, BigInt)
  );
  assert.isAbove(counts.PROVEN, 0);
  assert.isAbove(counts.REFUTED, 0);
  return counts;
};

it.live("replays bounded branch obligations against concrete execution", () =>
  Effect.gen(function* () {
    const totals = { PROVEN: 0, REFUTED: 0, UNDECIDED: 0 };
    let completed = 0;
    const verdict = yield* checkTape({
      runs: 64,
      seed: 0x89ab,
      gen: (t) => t.next(),
      prop: (seed) =>
        Effect.gen(function* () {
          const programs = yield* A.sampleEffect(program, { seed, count: 1 });
          assert.lengthOf(programs, 1);
          for (const p of programs) {
            const counts = check(p, seed);
            totals.PROVEN += counts.PROVEN;
            totals.REFUTED += counts.REFUTED;
            totals.UNDECIDED += counts.UNDECIDED;
          }
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 64);
    yield* Console.log({ programs: verdict.runs, ...totals });
  })
);
