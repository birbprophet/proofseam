import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Result from "effect/Result";

import { MINT_BINDINGS, type MintBinding } from "./dogfood-mint.ts";

export const SHARD_VARIABLE = "DOGFOOD_SHARD";
const MAX_SHARDS = 9;
const DEFAULT_COST = 1.5;
const SEAM_COST = 14;
const LAKE_COST = 14;
const MINT_COST = 9;
const MODULE_COST: ReadonlyMap<string, number> = new Map([
  ["proofseam.kcheck.session", 32],
  ["proofseam.kcheck.whnfconformance", 31],
  ["proofseam.kcheck.arena", 28],
  ["proofseam.kcheck.jsoncodec", 17],
  ["proofseam.kcheck.conformance", 12],
  ["proofseam.strengthening", 11],
  ["proofseam.tsconformance", 11],
  ["proofseam.transcript", 7],
  ["proofseam.witnesssound", 7],
  ["proofseam.controlmatrix", 7],
  ["proofseam.bindingcomp", 6],
  ["proofseam.kcheck.whnf", 6],
  ["proofseam.scope", 5],
  ["proofseam.quorum", 5],
  ["proofseam.kcheck.policy", 4],
]);

export interface DogfoodShard {
  readonly index: number;
  readonly total: number;
}

export interface DogfoodPlan {
  readonly modules: ReadonlyArray<string>;
  readonly mints: ReadonlyArray<MintBinding>;
  readonly seam: boolean;
  readonly lake: boolean;
}

interface Task {
  readonly modules: ReadonlyArray<string>;
  readonly seam: boolean;
  readonly lake: boolean;
}

export const parseDogfoodShard = (
  raw: string | undefined
): Result.Result<DogfoodShard, string> => {
  if (raw === undefined) return Result.succeed({ index: 1, total: 1 });
  const [, index = "", total = ""] = /^([1-9])\/([1-9])$/u.exec(raw) ?? [];
  const shard = { index: Number(index), total: Number(total) };
  return shard.index > 0 && shard.index <= shard.total
    ? Result.succeed(shard)
    : Result.fail(
        `${SHARD_VARIABLE} must be INDEX/TOTAL with 1 <= INDEX <= TOTAL <= ${String(MAX_SHARDS)}, got ${JSON.stringify(raw)}`
      );
};

const mintsOf = (modules: ReadonlyArray<string>): ReadonlyArray<MintBinding> =>
  Arr.filter(MINT_BINDINGS, (binding) =>
    Arr.contains(modules, binding.moduleName)
  );

const costOf = ({ lake, modules, seam }: Task): number =>
  (seam ? SEAM_COST : 0) +
  (lake ? LAKE_COST : 0) +
  MINT_COST * mintsOf(modules).length +
  Num.sumAll(Arr.map(modules, (name) => MODULE_COST.get(name) ?? DEFAULT_COST));

const covers = (input: {
  readonly plans: ReadonlyArray<DogfoodPlan>;
  readonly modules: ReadonlyArray<string>;
}): boolean => {
  const { modules, plans } = input;
  const sorted = Arr.sort(Order.String);
  const same = (a: ReadonlyArray<string>, b: ReadonlyArray<string>) =>
    JSON.stringify(sorted(a)) === JSON.stringify(sorted(b));
  return (
    new Set(modules).size === modules.length &&
    same(
      Arr.flatMap(plans, (plan) => plan.modules),
      modules
    ) &&
    same(
      Arr.flatMap(plans, (plan) => Arr.map(plan.mints, (m) => m.moduleName)),
      Arr.map(MINT_BINDINGS, (m) => m.moduleName)
    ) &&
    Arr.filter(plans, (plan) => plan.seam).length === 1 &&
    Arr.filter(plans, (plan) => plan.lake).length === 1 &&
    Arr.every(
      plans,
      (plan) => plan.mints.length === (plan.lake ? MINT_BINDINGS.length : 0)
    )
  );
};

export const planDogfood = (input: {
  readonly modules: ReadonlyArray<string>;
  readonly total: number;
}): Result.Result<ReadonlyArray<DogfoodPlan>, string> => {
  const { modules, total } = input;
  const mints = (name: string) => mintsOf([name]).length > 0;
  const minted = Arr.filter(modules, mints);
  const others = Arr.filter(modules, (name) => !mints(name));
  const tasks: ReadonlyArray<Task> = [
    { modules: [], seam: true, lake: false },
    { modules: minted, seam: false, lake: true },
    ...Arr.map(others, (name) => ({
      modules: [name],
      seam: false,
      lake: false,
    })),
  ];
  const bins = Arr.makeBy(total, () => new Array<Task>());
  const load = (bin: ReadonlyArray<Task>) => Num.sumAll(Arr.map(bin, costOf));
  for (const task of Arr.sortWith(tasks, costOf, Order.flip(Order.Number)))
    Arr.sortWith(bins, load, Order.Number).at(0)?.push(task);
  const plans = Arr.map(bins, (bin): DogfoodPlan => {
    const owned = new Set(Arr.flatMap(bin, (task) => task.modules));
    const mine = Arr.filter(modules, (name) => owned.has(name));
    return {
      modules: mine,
      mints: mintsOf(mine),
      seam: Arr.some(bin, (task) => task.seam),
      lake: Arr.some(bin, (task) => task.lake),
    };
  });
  const idle = Arr.some(plans, (plan) => plan.modules.length === 0);
  return !idle && covers({ plans, modules })
    ? Result.succeed(plans)
    : Result.fail(
        `${String(total)} dogfood shards do not run every check exactly once`
      );
};
