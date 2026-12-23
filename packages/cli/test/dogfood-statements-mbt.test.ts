import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  buildStatementBaseline,
  decodeStatementBaseline,
  disclosedChanges,
  judgeStatements,
  modulesToMeasure,
  type StatementBaseline,
  statementPair,
} from "../scripts/dogfood-statements.ts";

const TIMEOUT = 60_000;
const SECRET = "statement-secret";
const TOOLCHAIN = "lean";

interface Unit {
  readonly name: string;
  readonly spec: C.Sha256Digest;
  readonly theorems: Readonly<Record<string, C.Sha256Digest>>;
  readonly imported: ReadonlyArray<string>;
}

const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;

const theoremName = (module: number, index: number) =>
  `M${String(module)}.t${String(index)}`;
const unitsOf = (
  sizes: ReadonlyArray<number>,
  salt: number
): ReadonlyArray<Unit> =>
  Arr.map(sizes, (size, module) => ({
    name: `proofseam.m${String(module)}`,
    spec: C.sha256Digest(`spec ${String(salt)} ${String(module)}`),
    theorems: Rec.fromEntries(
      Arr.makeBy(size, (index) => {
        const name = theoremName(module, index);
        return [name, C.sha256Digest(`${String(salt)} ${name}`)] as const;
      })
    ),
    imported: Arr.flatMap(Arr.take(sizes, module), (count, from) =>
      Arr.makeBy(count, (index) => theoremName(from, index))
    ),
  }));

const baselineOf = (
  units: ReadonlyArray<Unit>,
  toolchain = TOOLCHAIN
): StatementBaseline => ({
  schemaVersion: "statement-baseline/1",
  toolchain,
  modules: Rec.fromEntries(
    Arr.map(units, (u) => [u.name, { specHash: u.spec, theorems: u.theorems }])
  ),
});
const unsignedOf = (unit: Unit): C.VerificationReceipt => {
  const names = [...unit.imported, ...Rec.keys(unit.theorems)];
  return {
    moduleName: unit.name,
    specHash: unit.spec,
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 1,
    deBruijnBudgetLoc: 2_200,
    theoremCount: names.length,
    claims: Arr.map(names, (name) => ({
      name,
      status: "proven" as const,
      evidence: "lean4 kernel proof; axioms: propext; mem=none",
    })),
    mode: "strict",
  };
};
const receiptOf = (unit: Unit, secret = SECRET) =>
  settled(C.signReceiptHmac(unsignedOf(unit), secret));
const reportOf = (unit: Unit): V.StatementInspectReport => ({
  schemaVersion: "statement-inspect/1",
  moduleName: unit.name,
  specHash: unit.spec,
  toolchain: TOOLCHAIN,
  backend: "lean4",
  zeroCache: true,
  cacheBypassed: true,
  cacheHits: 0,
  sandbox: "bwrap",
  memGuard: "none",
  theorems: Arr.map(Rec.toEntries(unit.theorems), ([name, statement]) => ({
    name,
    module: unit.name,
    levelParams: [],
    elaboratedType: "True",
    rawType: "True",
    statementHash: statement,
    transitiveClosureHash: statement,
    axioms: [],
    directReferences: [],
    closureNames: [],
  })),
  closure: [],
  reportDigest: unit.spec,
});

interface World {
  readonly baseline: StatementBaseline;
  readonly trusted: StatementBaseline | undefined;
  readonly head: ReadonlyArray<C.VerificationReceipt>;
  readonly reports: ReadonlyArray<V.StatementInspectReport>;
}
const worldOf = (
  recorded: ReadonlyArray<Unit>,
  current: ReadonlyArray<Unit>
): World => ({
  baseline: baselineOf(recorded),
  trusted: baselineOf(recorded),
  head: Arr.map(current, (u) => receiptOf(u)),
  reports: Arr.map(current, reportOf),
});

interface Edit {
  readonly units: ReadonlyArray<Unit>;
  readonly at: number;
  readonly target: Unit;
  readonly theorem: string;
}
const NEXT = C.sha256Digest("next");
const swap = ({ units, at }: Edit, unit: Unit) =>
  Arr.map(units, (u, i) => (i === at ? unit : u));
const respec = (edit: Edit): Unit => ({ ...edit.target, spec: NEXT });
const weaken = (edit: Edit): Unit => ({
  ...respec(edit),
  theorems: { ...edit.target.theorems, [edit.theorem]: NEXT },
});
const only = (world: World, edit: Edit) =>
  Arr.filter(world.reports, (r) => r.moduleName === edit.target.name);

const WORLDS = {
  same: ({ units }) => worldOf(units, units),
  unknownBase: ({ units }) => ({
    ...worldOf(units, units),
    trusted: undefined,
  }),
  proofOnly: (e) => worldOf(e.units, swap(e, respec(e))),
  disclosed: (e) => {
    const next = swap(e, weaken(e));
    return { ...worldOf(next, next), trusted: baselineOf(e.units) };
  },
  otherToolchain: ({ units }) => ({
    ...worldOf(units, units),
    trusted: baselineOf(units, "older"),
  }),
  weakened: (e) => worldOf(e.units, swap(e, weaken(e))),
  forgedSpec: (e) => ({
    ...worldOf(swap(e, respec(e)), swap(e, weaken(e))),
    trusted: baselineOf(e.units),
  }),
  forgedStatement: (e) => ({
    ...worldOf(e.units, e.units),
    baseline: baselineOf(swap(e, { ...weaken(e), spec: e.target.spec })),
  }),
  dropped: (e) =>
    worldOf(
      swap(e, {
        ...e.target,
        theorems: { ...e.target.theorems, "Gone.t": NEXT },
      }),
      swap(e, respec(e))
    ),
  droppedModule: (e) =>
    worldOf(
      [
        ...e.units,
        {
          name: "gone",
          spec: NEXT,
          theorems: { "Gone.t": NEXT },
          imported: [],
        },
      ],
      e.units
    ),
  added: (e) =>
    worldOf(
      e.units,
      swap(e, {
        ...respec(e),
        theorems: { ...e.target.theorems, "New.t": NEXT },
      })
    ),
  addedModule: (e) =>
    worldOf(e.units, [
      ...e.units,
      { name: "new", spec: NEXT, theorems: { "New.t": NEXT }, imported: [] },
    ]),
  unowned: (e) =>
    worldOf(
      e.units,
      swap(e, { ...e.target, imported: [...e.target.imported, "Stray.t"] })
    ),
  unclaimed: (e) => {
    const world = worldOf(e.units, swap(e, respec(e)));
    return {
      ...world,
      reports: Arr.map(world.reports, (r) => ({
        ...r,
        theorems: [
          ...r.theorems,
          ...Arr.map(Arr.take(r.theorems, 1), (t) => ({
            ...t,
            name: "Hidden.t",
          })),
        ],
      })),
    };
  },
  twoOwners: (e) =>
    worldOf(e.units, [
      ...e.units,
      {
        name: "copy",
        spec: NEXT,
        theorems: { [e.theorem]: NEXT },
        imported: [],
      },
    ]),
  noReport: (e) => ({
    ...worldOf(e.units, swap(e, respec(e))),
    reports: [],
  }),
  twoReports: (e) => {
    const world = worldOf(e.units, swap(e, respec(e)));
    return { ...world, reports: [...world.reports, ...only(world, e)] };
  },
  staleReport: (e) => ({
    ...worldOf(e.units, swap(e, respec(e))),
    reports: Arr.map(e.units, reportOf),
  }),
  otherReportToolchain: (e) => {
    const world = worldOf(e.units, swap(e, respec(e)));
    return {
      ...world,
      reports: Arr.map(world.reports, (r) => ({ ...r, toolchain: "older" })),
    };
  },
  foreignKey: (e) => ({
    ...worldOf(e.units, e.units),
    head: Arr.map(e.units, (u) => receiptOf(u, "foreign")),
  }),
  unsigned: (e) => ({
    ...worldOf(e.units, e.units),
    head: Arr.map(e.units, unsignedOf),
  }),
} as const satisfies Record<string, (edit: Edit) => World>;
type Kind = keyof typeof WORLDS;
const EXPECTED: Readonly<Record<Kind, RegExp | null>> = {
  same: null,
  unknownBase: null,
  proofOnly: null,
  disclosed: null,
  otherToolchain: null,
  weakened: /\[statement-altered\].*vp run statements:update/u,
  forgedSpec: /\[statement-altered\]/u,
  forgedStatement: /\[statement-altered\]/u,
  dropped: /\[theorem-deleted\]/u,
  droppedModule: /\[missing-receipt\]/u,
  added: /^Theorems missing from .*New\.t/u,
  addedModule: /^Theorems missing from .*New\.t/u,
  unowned: /^theorems without a statement: Stray\.t$/u,
  unclaimed: /does not claim every theorem it states$/u,
  twoOwners: /has two owning modules$/u,
  noReport: /expected 1 statement report, got 0$/u,
  twoReports: /expected 1 statement report, got 2$/u,
  staleReport: /measured different sources$/u,
  otherReportToolchain: /measured different sources$/u,
  foreignKey: /hmac-mismatch$/u,
  unsigned: /missing-hmac$/u,
};
const KINDS = [
  "same",
  "unknownBase",
  "proofOnly",
  "disclosed",
  "otherToolchain",
  "weakened",
  "forgedSpec",
  "forgedStatement",
  "dropped",
  "droppedModule",
  "added",
  "addedModule",
  "unowned",
  "unclaimed",
  "twoOwners",
  "noReport",
  "twoReports",
  "staleReport",
  "otherReportToolchain",
  "foreignKey",
  "unsigned",
] as const satisfies ReadonlyArray<Kind>;
const MEASURED: Readonly<Partial<Record<Kind, "all" | "none">>> = {
  same: "none",
  unknownBase: "all",
  otherToolchain: "all",
};

const judge = (world: World) =>
  Result.flatMap(statementPair({ ...world, secret: SECRET }), (pair) =>
    judgeStatements({
      verdict: V.compareStatementImmutability({
        baseReceipt: pair.base,
        headReceipt: pair.head,
      }),
      head: pair.head,
    })
  );

it.effect(
  "accepts the Lean tree only when every owned statement matches the recorded baseline",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x232_0001,
        runs: 400,
        gen: (t) => ({
          kind: t.pick(KINDS) ?? "same",
          sizes: Arr.makeBy(t.int(1, 4), () => t.int(1, 4)),
          at: t.int(0, 3),
          pick: t.int(0, 3),
          salt: t.int(0, 0xffff),
        }),
        prop: ({ kind, sizes, at: rawAt, pick, salt }) =>
          Effect.sync(() => {
            seen.add(kind);
            const units = unitsOf(sizes, salt);
            const at = rawAt % units.length;
            const target = units[at];
            assert.isDefined(target);
            const names = Rec.keys(target.theorems);
            const theorem = names[pick % names.length];
            assert.isDefined(theorem);
            const world = WORLDS[kind]({ units, at, target, theorem });
            const measured = modulesToMeasure(world);
            const scope = MEASURED[kind];
            if (scope !== undefined)
              assert.strictEqual(
                measured.length,
                scope === "all" ? units.length : 0,
                kind
              );
            const result = judge(world);
            const expected = EXPECTED[kind];
            if (expected === null) {
              assert.strictEqual(settled(result), Num.sumAll(sizes));
            } else {
              assert.isTrue(Result.isFailure(result), kind);
              if (Result.isFailure(result))
                assert.match(result.failure, expected, kind);
            }
            if (world.trusted === undefined) return;
            const disclosed = disclosedChanges({
              baseline: world.baseline,
              trusted: world.trusted,
            });
            assert.deepStrictEqual(
              disclosed,
              kind === "disclosed" ? [`altered \`${theorem}\``] : disclosed
            );
            if (kind === "same") assert.deepStrictEqual(disclosed, []);
            const without = baselineOf(
              swap(
                { units, at, target, theorem },
                { ...target, theorems: { "Kept.t": NEXT } }
              )
            );
            assert.sameMembers(
              [
                ...disclosedChanges({
                  baseline: without,
                  trusted: baselineOf(units),
                }),
              ],
              Arr.map(names, (n) => `dropped \`${n}\``)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...KINDS]);
    }),
  TIMEOUT
);

it.effect(
  "refuses verdicts that skip a module or a theorem",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: ["none", "module", "theorem"] as const,
          size: [1, 2, 3],
        },
        prop: ({ fault, size }) =>
          Effect.sync(() => {
            const units = unitsOf([size, size], size);
            const { base, head } = settled(
              statementPair({ ...worldOf(units, units), secret: SECRET })
            );
            const full = V.compareStatementImmutability({
              baseReceipt: base,
              headReceipt: head,
            });
            const result = judgeStatements({
              head,
              verdict: {
                ...full,
                ...(fault === "module"
                  ? { modulesCompared: Arr.drop(full.modulesCompared, 1) }
                  : {}),
                ...(fault === "theorem"
                  ? { preservedTheorems: Arr.drop(full.preservedTheorems, 1) }
                  : {}),
              },
            });
            if (fault === "none") {
              assert.strictEqual(settled(result), 2 * size);
              return;
            }
            assert.isTrue(Result.isFailure(result));
            if (Result.isFailure(result))
              assert.include(
                result.failure,
                `does not cover every Lean ${fault}`
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "reads back exactly the baselines it builds and refuses malformed ones",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0002,
        runs: 100,
        gen: (t) => ({
          sizes: Arr.makeBy(t.int(1, 4), () => t.int(1, 5)),
          salt: t.int(0, 0xffff),
        }),
        prop: ({ sizes, salt }) =>
          Effect.sync(() => {
            const units = unitsOf(sizes, salt);
            const reports = Arr.map(units, reportOf);
            const built = settled(buildStatementBaseline(reports));
            assert.deepStrictEqual(
              settled(buildStatementBaseline(Arr.reverse(reports))),
              built
            );
            assert.deepStrictEqual(built, baselineOf(units));
            const text = JSON.stringify(built);
            assert.deepStrictEqual(
              settled(decodeStatementBaseline(text)),
              built
            );
            const refused = [
              "",
              Str.replace("{", '{"extra":1,')(text),
              Str.replace("{", '{"toolchain":"lean",')(text),
              JSON.stringify({ ...built, modules: {} }),
              JSON.stringify({
                ...built,
                modules: {
                  ...built.modules,
                  empty: { specHash: NEXT, theorems: {} },
                },
              }),
            ];
            for (const raw of refused)
              assert.isTrue(
                Result.isFailure(decodeStatementBaseline(raw)),
                raw
              );
            const mixed = Arr.map(units, (u, i) => ({
              ...reportOf(u),
              toolchain: `lean${String(i)}`,
            }));
            assert.strictEqual(
              Result.isFailure(buildStatementBaseline(mixed)),
              units.length > 1
            );
            assert.isTrue(Result.isFailure(buildStatementBaseline([])));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
