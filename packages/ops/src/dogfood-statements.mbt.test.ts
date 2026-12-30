import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  buildStatementBaseline,
  decodeStatementBaseline,
  judgeStatements,
  modulesToMeasure,
  nextBaseline,
  type StatementBaseline,
  statementPair,
  statementRegressions,
} from "./dogfood-statements.ts";

const TIMEOUT = 60_000;
const SECRET = "statement-secret";
const TOOLCHAIN = "lean";

interface Unit {
  readonly name: string;
  readonly spec: C.Sha256Digest;
  readonly theorems: Readonly<Record<string, string>>;
  readonly definition: string;
  readonly axioms: ReadonlyArray<string>;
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
        return [name, `${String(salt)} ${name}`] as const;
      })
    ),
    definition: `value ${String(salt)} ${String(module)}`,
    axioms: ["propext"],
    imported: Arr.flatMap(Arr.take(sizes, module), (count, from) =>
      Arr.makeBy(count, (index) => theoremName(from, index))
    ),
  }));

const reportOf = (
  unit: Unit,
  toolchain = TOOLCHAIN
): V.StatementInspectReport => {
  const definition: V.StatementClosureEntry = {
    name: "shared.definition",
    module: unit.name,
    kind: "def",
    levelParams: [],
    elaboratedType: "Nat",
    rawType: "Nat",
    elaboratedValue: unit.definition,
    rawValue: unit.definition,
    axioms: unit.axioms,
    references: [],
  };
  return {
    schemaVersion: "statement-inspect/1",
    moduleName: unit.name,
    specHash: unit.spec,
    toolchain,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "none",
    theorems: Arr.map(Rec.toEntries(unit.theorems), ([name, rawType]) => ({
      name,
      module: unit.name,
      levelParams: [],
      elaboratedType: rawType,
      rawType,
      statementHash: V.computeStatementHash({ name, levelParams: [], rawType }),
      transitiveClosureHash: V.computeTransitiveClosureHash({
        toolchain,
        name,
        levelParams: [],
        rawType,
        axioms: unit.axioms,
        definitions: [definition],
      }),
      axioms: unit.axioms,
      directReferences: [definition.name],
      closureNames: [definition.name],
    })),
    closure: [definition],
    reportDigest: unit.spec,
  };
};
const baselineOf = (
  units: ReadonlyArray<Unit>,
  toolchain = TOOLCHAIN
): StatementBaseline =>
  settled(
    buildStatementBaseline(Arr.map(units, (u) => reportOf(u, toolchain)))
  );
const unsignedOf = (
  unit: Unit,
  toolchain = TOOLCHAIN
): C.VerificationReceipt => {
  const names = [...unit.imported, ...Rec.keys(unit.theorems)];
  return {
    moduleName: unit.name,
    specHash: unit.spec,
    backend: "lean4",
    toolchain,
    tcbLoc: 1,
    deBruijnBudgetLoc: 2_200,
    theoremCount: names.length,
    claims: Arr.map(names, (name) => ({
      name,
      status: "proven" as const,
      evidence: `lean4 kernel proof; axioms: ${Arr.join(unit.axioms, ",")}; mem=none`,
    })),
    mode: "strict",
    policy: C.DEFAULT_VERIFICATION_POLICY,
  };
};
const receiptOf = (unit: Unit, secret = SECRET, toolchain = TOOLCHAIN) =>
  settled(C.signReceiptHmac(unsignedOf(unit, toolchain), secret));

interface World {
  readonly baseline: StatementBaseline;
  readonly trusted: StatementBaseline | undefined;
  readonly head: ReadonlyArray<C.VerificationReceipt>;
  readonly reports: ReadonlyArray<V.StatementInspectReport>;
  readonly toolchain: string;
}
const worldOf = (input: {
  readonly base: ReadonlyArray<Unit> | undefined;
  readonly recorded: ReadonlyArray<Unit>;
  readonly current: ReadonlyArray<Unit>;
}): World => ({
  baseline: baselineOf(input.recorded),
  trusted: input.base === undefined ? undefined : baselineOf(input.base),
  head: Arr.map(input.current, (u) => receiptOf(u)),
  reports: Arr.map(input.current, (u) => reportOf(u)),
  toolchain: TOOLCHAIN,
});
const steady = (units: ReadonlyArray<Unit>) =>
  worldOf({ base: units, recorded: units, current: units });
const updated = (base: ReadonlyArray<Unit>, next: ReadonlyArray<Unit>) =>
  worldOf({ base, recorded: next, current: next });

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
  theorems: { ...edit.target.theorems, [edit.theorem]: "True" },
});
const extend = (edit: Edit): Unit => ({
  ...respec(edit),
  theorems: { ...edit.target.theorems, "New.t": "new" },
});
const reduce = (edit: Edit): Unit => ({
  ...respec(edit),
  theorems: Rec.filter(edit.target.theorems, (_, n) => n !== edit.theorem),
});
const extra = (name: string, theorem: string): Unit => ({
  name,
  spec: NEXT,
  theorems: { [theorem]: "extra" },
  definition: "extra",
  axioms: ["propext"],
  imported: [],
});
const spared = (edit: Edit) => {
  const kept = extra("proofseam.kept", "Kept.t");
  return { ...edit, units: [...edit.units, kept] };
};

const WEAK_POLICY = C.makeVerificationPolicy({
  ...C.DEFAULT_VERIFICATION_POLICY,
  sandboxMode: "auto",
});
const reissued = (
  { units, at }: Edit,
  policy: C.VerificationPolicy | undefined
): World => ({
  ...steady(units),
  head: Arr.map(units, (u, i) => {
    if (i !== at) return receiptOf(u);
    const { policy: _, ...rest } = unsignedOf(u);
    return settled(
      C.signReceiptHmac(
        { ...rest, ...(policy === undefined ? {} : { policy }) },
        SECRET
      )
    );
  }),
});

const WORLDS = {
  same: ({ units }) => steady(units),
  unknownBase: ({ units }) =>
    worldOf({ base: undefined, recorded: units, current: units }),
  proofOnly: (e) => updated(e.units, swap(e, respec(e))),
  otherAxioms: (e) =>
    updated(e.units, swap(e, { ...respec(e), axioms: ["Quot.sound"] })),
  added: (e) => updated(e.units, swap(e, extend(e))),
  addedModule: (e) => updated(e.units, [...e.units, extra("new", "New.t")]),
  renamedModule: (e) =>
    updated(e.units, swap(e, { ...respec(e), name: "proofseam.renamed" })),
  newToolchain: ({ units }) => ({
    ...steady(units),
    baseline: baselineOf(units, "newer"),
    head: Arr.map(units, (u) => receiptOf(u, SECRET, "newer")),
    reports: Arr.map(units, (u) => reportOf(u, "newer")),
    toolchain: "newer",
  }),
  replaced: (e) => updated(e.units, swap(e, weaken(e))),
  replacedDefinition: (e) =>
    updated(e.units, swap(e, { ...respec(e), definition: "weaker" })),
  replacedDrop: (edit) => {
    const e = {
      ...edit,
      target: {
        ...edit.target,
        theorems: { ...edit.target.theorems, "Kept.t": "kept" },
      },
    };
    return updated(swap(e, e.target), swap(e, reduce(e)));
  },
  replacedDropModule: (edit) => {
    const e = spared(edit);
    return updated(e.units, edit.units);
  },
  staleSpec: (e) =>
    worldOf({
      base: e.units,
      recorded: e.units,
      current: swap(e, respec(e)),
    }),
  staleWeakened: (e) =>
    worldOf({
      base: e.units,
      recorded: e.units,
      current: swap(e, weaken(e)),
    }),
  staleToolchain: ({ units }) => ({
    ...steady(units),
    baseline: baselineOf(units, "older"),
  }),
  otherReceiptToolchain: ({ units }) => ({
    ...steady(units),
    head: Arr.map(units, (u) => receiptOf(u, SECRET, "older")),
  }),
  forgedSpec: (e) =>
    worldOf({
      base: e.units,
      recorded: swap(e, respec(e)),
      current: swap(e, weaken(e)),
    }),
  forgedStatement: (e) =>
    worldOf({
      base: undefined,
      recorded: swap(e, { ...weaken(e), spec: e.target.spec }),
      current: e.units,
    }),
  dropped: (e) =>
    worldOf({
      base: e.units,
      recorded: swap(e, extend(e)),
      current: swap(e, respec(e)),
    }),
  droppedModule: (e) =>
    worldOf({
      base: e.units,
      recorded: [...e.units, extra("gone", "Gone.t")],
      current: e.units,
    }),
  unrecorded: (e) =>
    worldOf({
      base: e.units,
      recorded: swap(e, respec(e)),
      current: swap(e, extend(e)),
    }),
  unrecordedModule: (e) =>
    worldOf({
      base: e.units,
      recorded: e.units,
      current: [...e.units, extra("new", "New.t")],
    }),
  unowned: (e) =>
    worldOf({
      base: e.units,
      recorded: e.units,
      current: swap(e, {
        ...e.target,
        imported: [...e.target.imported, "Stray.t"],
      }),
    }),
  unclaimed: (e) => {
    const world = updated(e.units, swap(e, respec(e)));
    const hidden = Arr.map(swap(e, extend(e)), (u) => reportOf(u));
    return { ...world, reports: hidden };
  },
  twoOwners: (e) => updated(e.units, [...e.units, extra("copy", e.theorem)]),
  noReport: (e) => ({
    ...updated(e.units, swap(e, respec(e))),
    reports: [],
  }),
  twoReports: (e) => {
    const world = updated(e.units, swap(e, respec(e)));
    return { ...world, reports: [...world.reports, reportOf(respec(e))] };
  },
  staleReport: (e) => ({
    ...updated(e.units, swap(e, respec(e))),
    reports: Arr.map(e.units, (u) => reportOf(u)),
  }),
  otherReportToolchain: (e) => ({
    ...updated(e.units, swap(e, respec(e))),
    reports: Arr.map(swap(e, respec(e)), (u) => reportOf(u, "older")),
  }),
  contradictoryReport: (e) => {
    const world = updated(e.units, swap(e, respec(e)));
    return {
      ...world,
      reports: Arr.map(world.reports, (r) => ({ ...r, closure: [] })),
    };
  },
  foreignKey: ({ units }) => ({
    ...steady(units),
    head: Arr.map(units, (u) => receiptOf(u, "foreign")),
  }),
  unsigned: ({ units }) => ({
    ...steady(units),
    head: Arr.map(units, (u) => unsignedOf(u)),
  }),
  weakPolicy: (e) => reissued(e, WEAK_POLICY),
  noPolicy: (e) => reissued(e, undefined),
} as const satisfies Record<string, (edit: Edit) => World>;
type Kind = keyof typeof WORLDS;
const EXPECTED: Readonly<Record<Kind, RegExp | null>> = {
  same: null,
  unknownBase: null,
  proofOnly: null,
  otherAxioms: null,
  added: null,
  addedModule: null,
  renamedModule: null,
  newToolchain: null,
  replaced: /weakens the merge base: altered M\d\.t\d\. Restore/u,
  replacedDefinition: /weakens the merge base: altered M/u,
  replacedDrop: /weakens the merge base: dropped M\d\.t\d\. Restore/u,
  replacedDropModule: /weakens the merge base: dropped Kept\.t\. Restore/u,
  staleSpec: /records other sources for proofseam\.m\d\. Run/u,
  staleWeakened: /records other sources for proofseam\.m\d\. Run/u,
  staleToolchain: /records toolchain older, not lean\. Run/u,
  otherReceiptToolchain: /\[unmatched-receipt\] Toolchain pin lean/u,
  forgedSpec: /\[statement-altered\]/u,
  forgedStatement: /\[statement-altered\]/u,
  dropped: /\[theorem-deleted\]/u,
  droppedModule: /\[missing-receipt\]/u,
  unrecorded: /^Theorems missing from .*New\.t/u,
  unrecordedModule: /^Theorems missing from .*New\.t/u,
  unowned: /^theorems without a statement: Stray\.t$/u,
  unclaimed: /does not claim every theorem it states$/u,
  twoOwners: /has two owning modules$/u,
  noReport: /expected 1 statement report, got 0$/u,
  twoReports: /expected 1 statement report, got 2$/u,
  staleReport: /measured different sources$/u,
  otherReportToolchain: /measured different sources$/u,
  contradictoryReport: /contradicts itself on/u,
  foreignKey: /hmac-mismatch$/u,
  unsigned: /missing-hmac$/u,
  weakPolicy: /\[policy-weakened\] Sandbox mode weakened/u,
  noPolicy: /\[policy-weakened\] Head receipt records no policy/u,
};
const KINDS = Rec.keys(WORLDS);
const MEASURED: Readonly<Partial<Record<Kind, "all" | "none" | "one">>> = {
  same: "none",
  unknownBase: "all",
  newToolchain: "all",
  proofOnly: "one",
  replaced: "one",
};

const judge = (world: World) =>
  Result.flatMap(statementPair({ ...world, secret: SECRET }), (pair) =>
    judgeStatements({
      verdict: V.compareStatementImmutability(pair),
      head: pair.headReceipt,
    })
  );

it.effect(
  "accepts a Lean tree only when its baseline matches it and keeps every merge-base statement",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x232_0001,
        runs: 600,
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
                { all: units.length, none: 0, one: 1 }[scope],
                kind
              );
            const result = judge(world);
            const expected = EXPECTED[kind];
            if (expected === null) {
              const added = Str.startsWith("added")(kind) ? 1 : 0;
              assert.strictEqual(settled(result), Num.sumAll(sizes) + added);
            } else {
              assert.isTrue(Result.isFailure(result), kind);
              if (Result.isFailure(result))
                assert.match(result.failure, expected, kind);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], KINDS);
    }),
  TIMEOUT
);

const UPDATES = ["none", "proof", "add", "weaken", "define", "drop"] as const;
it.effect(
  "never writes a baseline that weakens the merge base",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0007,
        runs: 200,
        gen: (t) => ({
          sizes: Arr.makeBy(t.int(1, 3), () => t.int(2, 4)),
          at: t.int(0, 2),
          pick: t.int(0, 3),
          update: t.pick(UPDATES) ?? "none",
          based: t.int(0, 3) > 0,
        }),
        prop: ({ sizes, at: rawAt, pick, update, based }) =>
          Effect.sync(() => {
            const units = unitsOf(sizes, pick);
            const at = rawAt % units.length;
            const target = units[at];
            assert.isDefined(target);
            const names = Rec.keys(target.theorems);
            const theorem = names[pick % names.length];
            assert.isDefined(theorem);
            const edit = { units, at, target, theorem };
            const next = swap(
              edit,
              {
                none: target,
                proof: respec(edit),
                add: extend(edit),
                weaken: weaken(edit),
                define: { ...respec(edit), definition: "weaker" },
                drop: reduce(edit),
              }[update]
            );
            const lost = {
              none: [],
              proof: [],
              add: [],
              weaken: [`altered ${theorem}`],
              define: Arr.map(names, (n) => `altered ${n}`),
              drop: [`dropped ${theorem}`],
            }[update];
            assert.sameMembers(
              [
                ...statementRegressions({
                  baseline: baselineOf(next),
                  trusted: baselineOf(units),
                }),
              ],
              lost
            );
            const written = nextBaseline({
              reports: Arr.map(next, (u) => reportOf(u)),
              trusted: based ? baselineOf(units) : undefined,
            });
            assert.strictEqual(
              Result.isSuccess(written),
              !based || lost.length === 0
            );
            if (Result.isSuccess(written))
              assert.deepStrictEqual(written.success, baselineOf(next));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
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
          improved: [0, 1, 2],
        },
        prop: ({ fault, size, improved }) =>
          Effect.sync(() => {
            const pair = settled(
              statementPair({
                ...steady(unitsOf([size, size], size)),
                secret: SECRET,
              })
            );
            const compared = V.compareStatementImmutability(pair);
            const full = {
              ...compared,
              preservedTheorems: Arr.dropRight(
                compared.preservedTheorems,
                improved
              ),
              strengthenedTheorems: Arr.takeRight(
                compared.preservedTheorems,
                improved
              ),
            };
            const omitted =
              full.preservedTheorems.length > 0
                ? { preservedTheorems: Arr.drop(full.preservedTheorems, 1) }
                : {
                    strengthenedTheorems: Arr.drop(
                      full.strengthenedTheorems,
                      1
                    ),
                  };
            const result = judgeStatements({
              head: pair.headReceipt,
              verdict: {
                ...full,
                ...(fault === "module"
                  ? { modulesCompared: Arr.drop(full.modulesCompared, 1) }
                  : {}),
                ...(fault === "theorem" ? omitted : {}),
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
            const reports = Arr.map(units, (u) => reportOf(u));
            const built = settled(buildStatementBaseline(reports));
            assert.deepStrictEqual(
              settled(buildStatementBaseline(Arr.reverse(reports))),
              built
            );
            assert.deepStrictEqual(
              Rec.map(built.modules, (m) => Rec.keys(m.theorems)),
              Rec.fromEntries(
                Arr.map(units, (u) => [u.name, Rec.keys(u.theorems)])
              )
            );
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
            const mixed = Arr.map(units, (u, i) =>
              reportOf(u, `lean${String(i)}`)
            );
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
