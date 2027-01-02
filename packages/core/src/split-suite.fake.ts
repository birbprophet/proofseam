import { it as vitest } from "@effect/vitest";
import * as Arr from "effect/Array";

type Register = () => void;
interface Split {
  readonly tests: ReadonlyArray<string> | undefined;
  readonly cases: ReadonlyArray<string> | undefined;
}

interface Selection extends Split {
  readonly registered: Map<string, Register>;
  readonly offered: Set<string>;
}
export interface SelectedTest {
  readonly name: string;
  readonly register: Register;
}

interface Registrar {
  readonly effect: (...args: Parameters<typeof vitest.effect>) => void;
  readonly live: (...args: Parameters<typeof vitest.live>) => void;
}

let current: Selection | undefined;
const defaultRegistrar: Registrar = {
  effect: (...args) => {
    vitest.effect(...args);
  },
  live: (...args) => {
    vitest.live(...args);
  },
};
let registrar: Registrar = defaultRegistrar;

const add = (name: string, register: Register): void => {
  if (current?.tests === undefined) {
    register();
    return;
  }
  const { registered } = current;
  if (registered.has(name)) throw new Error(`two tests are named: ${name}`);
  registered.set(name, register);
};

export const collectRegistered = (run: () => void): ReadonlyArray<string> => {
  const names: Array<string> = [];
  const previous = registrar;
  registrar = {
    effect: (...args) => {
      names.push(args[0]);
    },
    live: (...args) => {
      names.push(args[0]);
    },
  };
  try {
    run();
  } finally {
    registrar = previous;
  }
  return names;
};

export const it = {
  effect: (...args: Parameters<typeof vitest.effect>): void => {
    add(args[0], () => {
      registrar.effect(...args);
    });
  },
  live: (...args: Parameters<typeof vitest.live>): void => {
    add(args[0], () => {
      registrar.live(...args);
    });
  },
};

export const partitionControls = (delegated: ReadonlyArray<string>) => ({
  effect: (...args: Parameters<typeof vitest.effect>): void => {
    if (
      current === undefined &&
      process.env["FORMAL_MUTANT_PLAN"] !== undefined &&
      delegated.includes(args[0])
    )
      return;
    it.effect(...args);
  },
  live: (...args: Parameters<typeof vitest.live>): void => {
    if (
      current === undefined &&
      process.env["FORMAL_MUTANT_PLAN"] !== undefined &&
      delegated.includes(args[0])
    )
      return;
    it.live(...args);
  },
});

export const casesOf = <const K extends string>(
  keys: ReadonlyArray<K>
): Arr.NonEmptyReadonlyArray<K> => {
  for (const key of keys) current?.offered.add(key);
  const wanted = current?.cases;
  const kept =
    wanted === undefined
      ? keys
      : Arr.flatMap(wanted, (name) => Arr.filter(keys, (key) => key === name));
  if (!Arr.isReadonlyArrayNonEmpty(kept))
    throw new Error("the split keeps no case");
  return kept;
};

const requested = (
  kind: string,
  names: ReadonlyArray<string> | undefined
): void => {
  if (names === undefined) return;
  if (names.length === 0) throw new Error(`the split asks for no ${kind}`);
  if (new Set(names).size !== names.length)
    throw new Error(`the split asks for a ${kind} twice`);
};

interface SplitRequest {
  readonly tests?: Arr.NonEmptyReadonlyArray<string>;
  readonly cases?: Arr.NonEmptyReadonlyArray<string>;
  readonly suite: () => Promise<unknown>;
}

export const selectSplit = async ({
  tests,
  cases,
  suite,
}: SplitRequest): Promise<ReadonlyArray<SelectedTest>> => {
  requested("test", tests);
  requested("case", cases);
  if (current !== undefined) throw new Error("another split is loading");
  const selection: Selection = {
    tests,
    cases,
    registered: new Map(),
    offered: new Set(),
  };
  current = selection;
  try {
    await suite();
  } finally {
    current = undefined;
  }
  const { offered, registered } = selection;
  for (const name of cases ?? [])
    if (!offered.has(name)) throw new Error(`the suite has no case: ${name}`);
  return Arr.map(tests ?? [], (name) => {
    const register = registered.get(name);
    if (register === undefined)
      throw new Error(`the suite has no test: ${name}`);
    return { name, register };
  });
};

export const splitSuite = async (request: SplitRequest): Promise<void> => {
  for (const { register } of await selectSplit(request)) register();
};
