import { it as vitest } from "@effect/vitest";
import * as Arr from "effect/Array";

type Register = () => void;
interface Split {
  readonly tests: ReadonlyArray<string> | undefined;
  readonly cases: ReadonlyArray<string> | undefined;
}

let split: Split | undefined;
const registered = new Map<string, Register>();
const offered = new Set<string>();

const add = (name: string, register: Register): void => {
  if (split?.tests === undefined) {
    register();
    return;
  }
  if (registered.has(name)) throw new Error(`two tests are named: ${name}`);
  registered.set(name, register);
};

export const it = {
  effect: (...args: Parameters<typeof vitest.effect>): void => {
    add(args[0], () => {
      vitest.effect(...args);
    });
  },
  live: (...args: Parameters<typeof vitest.live>): void => {
    add(args[0], () => {
      vitest.live(...args);
    });
  },
};

export const casesOf = <const K extends string>(
  keys: ReadonlyArray<K>
): Arr.NonEmptyReadonlyArray<K> => {
  for (const key of keys) offered.add(key);
  const wanted = split?.cases;
  const kept =
    wanted === undefined
      ? keys
      : Arr.flatMap(wanted, (name) => Arr.filter(keys, (key) => key === name));
  if (!Arr.isReadonlyArrayNonEmpty(kept))
    throw new Error("the split keeps no case");
  return kept;
};

export const splitSuite = async ({
  tests,
  cases,
  suite,
}: {
  readonly tests?: Arr.NonEmptyReadonlyArray<string>;
  readonly cases?: Arr.NonEmptyReadonlyArray<string>;
  readonly suite: () => Promise<unknown>;
}): Promise<void> => {
  split = { tests, cases };
  await suite();
  for (const name of cases ?? [])
    if (!offered.has(name)) throw new Error(`the suite has no case: ${name}`);
  for (const name of tests ?? []) {
    const register = registered.get(name);
    if (register === undefined)
      throw new Error(`the suite has no test: ${name}`);
    registered.delete(name);
    register();
  }
};
