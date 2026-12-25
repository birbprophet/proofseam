import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { DOGFOOD_SHARD_COUNT } from "../../../.github/scripts/select-shards.ts";
import { MINT_BINDINGS } from "../scripts/dogfood-mint.ts";
import { parseDogfoodShard, planDogfood } from "../scripts/dogfood-shard.ts";
import {
  type StatementBaseline,
  statementPair,
} from "../scripts/dogfood-statements.ts";

const TIMEOUT = 60_000;
const PROGRAM = path.resolve(import.meta.dirname, "../scripts/dogfood-self.ts");
const MINTED = Arr.map(MINT_BINDINGS, ({ moduleName }) => moduleName);
const REFUSED = [
  "",
  " ",
  "0/1",
  "1/0",
  "2/1",
  "4/3",
  "10/9",
  "1/10",
  "01/3",
  "1/03",
  "+1/3",
  "1.0/3",
  "1/3 ",
  " 1/3",
  "1 / 3",
  "1/3\n",
  "1/3/3",
  "1",
  "/3",
  "1/",
  "a/b",
  "１/３",
] as const;
const sorted = Arr.sort(Order.String);

const kernelModules = (): ReadonlyArray<string> => {
  const source = fs.readFileSync(PROGRAM, "utf8");
  const [, list = ""] =
    /const KERNEL_CLEAN = \[([^\]]*)\] as const;/u.exec(source) ?? [];
  return Arr.map(
    Arr.fromIterable(Str.matchAll(list, /"([^"]+)"/gu)),
    ([, name]) => name ?? ""
  );
};

const assertPartition = (input: {
  readonly modules: ReadonlyArray<string>;
  readonly total: number;
}) => {
  const planned = planDogfood(input);
  assert.isTrue(Result.isSuccess(planned), JSON.stringify(planned));
  if (Result.isFailure(planned)) return;
  const plans = planned.success;
  assert.lengthOf(plans, input.total);
  assert.deepStrictEqual(
    sorted(Arr.flatMap(plans, ({ modules }) => modules)),
    sorted(input.modules)
  );
  for (const { lake, mints, modules } of plans) {
    assert.deepStrictEqual(
      Arr.map(mints, ({ moduleName }) => moduleName),
      Arr.filter(MINTED, (name) => Arr.contains(modules, name))
    );
    assert.deepStrictEqual(mints, lake ? MINT_BINDINGS : []);
  }
  for (const stage of ["seam", "lake"] as const)
    assert.lengthOf(
      Arr.filter(plans, (plan) => plan[stage]),
      1,
      stage
    );
};

it.effect(
  "runs every kernel module, mint, seam scan, and Lake fixture in exactly one shard, with every mint beside Lake",
  () =>
    Effect.gen(function* () {
      const real = kernelModules();
      assert.isAbove(real.length, 30);
      const repository = yield* exhaustive({
        axes: { total: [1, 2, 3, 4, 5, 6, 7, 8, 9] as const },
        prop: ({ total }) =>
          Effect.sync(() => {
            assertPartition({ modules: real, total });
          }),
      });
      assert.strictEqual(repository._tag, "Passed", JSON.stringify(repository));
      const whole = planDogfood({ modules: real, total: 1 });
      assert.deepStrictEqual(
        whole,
        Result.succeed([
          { modules: real, mints: MINT_BINDINGS, seam: true, lake: true },
        ])
      );
      const generated = yield* checkTape({
        seed: 0x222_d06f,
        runs: 200,
        gen: (t) => ({
          total: t.int(1, 9),
          extra: t.int(0, 60),
          omit: t.int(0, 3),
          repeat: t.int(0, 3) === 0,
        }),
        prop: ({ total, extra, omit, repeat }) =>
          Effect.sync(() => {
            const modules = [
              ...Arr.filter(MINTED, (_, at) => at !== omit),
              ...Arr.makeBy(extra, (n) => `generated.m${String(n)}`),
              ...(repeat ? Arr.take(MINTED, 1) : []),
            ];
            const distinct = new Set(modules).size === modules.length;
            const complete = Arr.every(MINTED, (name) =>
              Arr.contains(modules, name)
            );
            const planned = planDogfood({ modules, total });
            if (!distinct || !complete || modules.length < total)
              assert.isTrue(Result.isFailure(planned));
            else if (Result.isSuccess(planned))
              assertPartition({ modules, total });
          }),
      });
      assert.strictEqual(generated._tag, "Passed", JSON.stringify(generated));
    }),
  TIMEOUT
);

it.effect(
  "accepts only a well-formed shard, runs everything without one, and refuses the rest",
  () =>
    Effect.gen(function* () {
      assert.deepStrictEqual(
        parseDogfoodShard(undefined),
        Result.succeed({ index: 1, total: 1 })
      );
      const digits = [1, 2, 3, 4, 5, 6, 7, 8, 9] as const;
      const accepted = yield* exhaustive({
        axes: { index: digits, total: digits },
        prop: ({ index, total }) =>
          Effect.sync(() => {
            const parsed = parseDogfoodShard(
              `${String(index)}/${String(total)}`
            );
            if (index <= total)
              assert.deepStrictEqual(parsed, Result.succeed({ index, total }));
            else assert.isTrue(Result.isFailure(parsed));
          }),
      });
      assert.strictEqual(accepted._tag, "Passed", JSON.stringify(accepted));
      const refused = yield* exhaustive({
        axes: { raw: REFUSED },
        prop: ({ raw }) =>
          Effect.sync(() => {
            assert.isTrue(Result.isFailure(parseDogfoodShard(raw)), raw);
          }),
      });
      assert.strictEqual(refused._tag, "Passed", JSON.stringify(refused));
      for (const index of Arr.range(1, DOGFOOD_SHARD_COUNT))
        assert.isTrue(
          Result.isSuccess(
            parseDogfoodShard(`${String(index)}/${String(DOGFOOD_SHARD_COUNT)}`)
          )
        );
    }),
  TIMEOUT
);

const DIGEST = C.sha256Digest("sources");
const SECRET = "shard-secret";
const theoremOf = (moduleName: string) => `${moduleName}.thm`;
const receiptOf = (moduleName: string, claimed: ReadonlyArray<string>) =>
  C.signReceiptHmac(
    {
      moduleName,
      specHash: DIGEST,
      backend: "lean4",
      toolchain: "lean",
      tcbLoc: 1,
      deBruijnBudgetLoc: 2_200,
      theoremCount: claimed.length,
      claims: Arr.map(claimed, (name) => ({
        name,
        status: "proven" as const,
        evidence: "lean4 kernel: axiom-free proof",
      })),
      mode: "strict",
    },
    SECRET
  );

it.effect(
  "compares every recorded statement in exactly one shard and refuses what no shard owns",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x222_57a7,
        runs: 200,
        gen: (t) => ({
          owners: Arr.makeBy(t.int(1, 8), () => t.int(1, 3)),
          fault:
            t.pick(["none", "stray", "shared", "unrecorded"] as const) ??
            "none",
        }),
        prop: ({ owners, fault }) =>
          Effect.sync(() => {
            const modules = Arr.map(owners, (_, n) => `m${String(n)}`);
            const recorded = [...modules, ...(fault === "stray" ? ["z"] : [])];
            const baseline: StatementBaseline = {
              schemaVersion: "statement-baseline/1",
              toolchain: "lean",
              modules: R.fromEntries(
                Arr.map(recorded, (name, n) => [
                  name,
                  {
                    specHash: DIGEST,
                    theorems: {
                      [theoremOf(name)]: DIGEST,
                      ...(fault === "shared" && n < 2 ? { both: DIGEST } : {}),
                    },
                  },
                ])
              ),
            };
            const pairs = Arr.map([1, 2, 3], (shard) => {
              const mine = Arr.filter(modules, (_, n) => owners[n] === shard);
              return Result.flatMap(
                Result.all(
                  Arr.map(mine, (name) =>
                    receiptOf(name, [
                      ...Arr.map(
                        Arr.take(modules, modules.indexOf(name) + 1),
                        theoremOf
                      ),
                      ...(fault === "unrecorded" ? ["unrecorded"] : []),
                      ...(fault === "shared" && modules.indexOf(name) < 2
                        ? ["both"]
                        : []),
                    ])
                  )
                ),
                (head) =>
                  statementPair({
                    baseline,
                    trusted: baseline,
                    head,
                    toolchain: "lean",
                    elsewhere: Arr.filter(
                      modules,
                      (name) => !Arr.contains(mine, name)
                    ),
                    reports: [],
                    secret: SECRET,
                  })
              );
            });
            const compared = Arr.flatMap(pairs, (pair) =>
              Result.isSuccess(pair)
                ? Arr.map(pair.success.baseReceipt, (r) => r.moduleName)
                : []
            );
            if (fault === "none")
              assert.deepStrictEqual(sorted(compared), sorted(modules));
            if (fault === "stray")
              assert.lengthOf(
                Arr.filter(compared, (name) => name === "z"),
                Arr.filter(pairs, Result.isSuccess).length
              );
            if (fault === "shared" && modules.length > 1)
              assert.isTrue(Arr.some(pairs, Result.isFailure));
            if (fault === "unrecorded")
              for (const [n, pair] of pairs.entries())
                assert.strictEqual(
                  Result.isFailure(pair),
                  Arr.contains(owners, n + 1)
                );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
