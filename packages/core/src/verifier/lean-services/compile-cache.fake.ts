import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  type Compile,
  CWD,
  FIRST,
  HOUR,
  leanServicesOps,
  storedFiles,
  type Tool,
  TOOLS,
  withLab,
} from "./fixtures.fake.ts";

const { backdate, editInPlace, touch } = leanServicesOps;

const CHANGES = {
  nothing: { reuses: true },
  source: { reuses: false, next: { source: "second" } },
  flag: { reuses: false, next: { flag: "-j2" } },
  environment: { reuses: false, next: { flavour: "other" } },
  guard: { reuses: false, next: { guard: "MemoryMax=2" } },
  variable: { reuses: false, next: { variable: "ZTWO" } },
  "search path inside the directory": {
    reuses: true,
    first: { search: `${CWD}:${CWD}/deps` },
  },
  "search path that leaves the directory": {
    reuses: false,
    first: { search: `${CWD}/../deps` },
  },
  "search path beside the directory": {
    reuses: false,
    first: { search: `${CWD}-deps` },
  },
  "empty scratch directory": {
    reuses: true,
    first: { variable: "TMPDIR", scratch: "empty" },
  },
  "filled scratch directory": {
    reuses: false,
    first: { variable: "TMPDIR", scratch: "filled" },
  },
  "empty directory under another name": {
    reuses: false,
    first: { scratch: "empty" },
  },
  "environment naming the directory": {
    reuses: false,
    first: { flavour: "." },
    next: { flavour: CWD },
  },
  "unprinted environment naming a new directory": {
    reuses: false,
    first: { scratch: "directory" },
  },
  "environment naming a new directory": {
    reuses: false,
    first: { flavour: CWD },
    next: { flavour: CWD },
  },
  "argument equal to the directory": {
    reuses: false,
    first: { flag: CWD },
    next: { flag: CWD },
  },
  "argument naming the directory": {
    reuses: false,
    first: { flag: "--note=." },
    next: { flag: `--note=${CWD}` },
  },
  inheritance: { reuses: false, next: { extendEnv: true } },
  compiler: {
    reuses: false,
    apply: (root: string, tool: Tool) => {
      touch(root, `bin/${tool}`);
    },
  },
  library: {
    reuses: false,
    apply: (root: string) => {
      touch(root, "lib/lean/libleanshared.so");
    },
  },
  "compiler bytes in place": {
    reuses: false,
    apply: (root: string, tool: Tool) => {
      editInPlace(path.join(root, "bin", tool), "echo run", "echo ran");
    },
  },
  "library bytes in place": {
    reuses: false,
    apply: (root: string) => {
      editInPlace(
        path.join(root, "lib/lean/libleanshared.so"),
        "shared",
        "sharee"
      );
    },
  },
  "stored bytes": {
    reuses: false,
    apply: (root: string) => {
      for (const file of storedFiles(path.join(root, "store")))
        fs.appendFileSync(file, "forged");
    },
  },
  "store permissions": {
    reuses: false,
    apply: (root: string) => {
      fs.chmodSync(path.join(root, "store"), 0o777);
    },
  },
  "store link": {
    reuses: false,
    apply: (root: string) => {
      const store = path.join(root, "store");
      fs.renameSync(store, `${store}.moved`);
      fs.symlinkSync(`${store}.moved`, store);
    },
  },
  age: {
    reuses: false,
    apply: (root: string) => {
      for (const file of storedFiles(path.join(root, "store")))
        backdate(file, 7 * HOUR);
    },
  },
} as const satisfies Record<
  string,
  {
    readonly reuses: boolean;
    readonly first?: Partial<Compile>;
    readonly next?: Partial<Compile>;
    readonly apply?: (root: string, tool: Tool) => void;
  }
>;
type Change = {
  readonly reuses: boolean;
  readonly first?: Partial<Compile>;
  readonly next?: Partial<Compile>;
  readonly apply?: (root: string, tool: Tool) => void;
};
const CHANGE_KEYS = [
  "nothing",
  "source",
  "flag",
  "environment",
  "guard",
  "variable",
  "search path inside the directory",
  "search path that leaves the directory",
  "search path beside the directory",
  "empty scratch directory",
  "filled scratch directory",
  "empty directory under another name",
  "environment naming the directory",
  "unprinted environment naming a new directory",
  "environment naming a new directory",
  "argument equal to the directory",
  "argument naming the directory",
  "inheritance",
  "compiler",
  "library",
  "compiler bytes in place",
  "library bytes in place",
  "stored bytes",
  "store permissions",
  "store link",
  "age",
] as const satisfies ReadonlyArray<keyof typeof CHANGES>;

export const registerCompileCacheTests = () => {
  it.live(
    "reuses a compile exactly when its tool, input, arguments, environment, and stored bytes are unchanged",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { tool: TOOLS, change: CHANGE_KEYS },
          prop: ({ tool, change }) =>
            withLab(({ root, runs, compile }) =>
              Effect.gen(function* () {
                const { reuses, first, next, apply }: Change = CHANGES[change];
                const start = { ...FIRST, ...first };
                const later = { ...start, ...next };
                const expected = ({ flavour, source }: Compile) => ({
                  code: 0,
                  output: `${flavour}\n${source}`,
                });
                assert.deepStrictEqual(
                  yield* compile(tool, start),
                  expected(start)
                );
                assert.strictEqual(runs(), 1);
                apply?.(root, tool);
                assert.deepStrictEqual(
                  yield* compile(tool, later),
                  expected(later),
                  change
                );
                assert.strictEqual(runs(), reuses ? 1 : 2, `${tool} ${change}`);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, TOOLS.length * CHANGE_KEYS.length);
      }),
    { timeout: 60_000 }
  );

  it.live(
    "never stores a failed compile and drops entries long after their last possible use",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { tool: TOOLS, hours: [1, 11, 13] as const },
          prop: ({ tool, hours }) =>
            withLab(({ store, runs, compile }) =>
              Effect.gen(function* () {
                const broken = { ...FIRST, source: "" };
                for (const attempt of [1, 2]) {
                  assert.strictEqual((yield* compile(tool, broken)).code, 1);
                  assert.strictEqual(runs(), attempt);
                }
                yield* compile(tool, FIRST);
                const [first = ""] = storedFiles(store);
                backdate(first, hours * HOUR);
                yield* compile(tool, { ...FIRST, source: "second" });
                assert.strictEqual(fs.existsSync(first), hours < 12);
                assert.lengthOf(storedFiles(store), hours < 12 ? 2 : 1);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.live(
    "compiles once for identical requests at the same time, and never waits for an abandoned claim",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { tool: TOOLS, abandoned: [false, true] },
          prop: ({ tool, abandoned }) =>
            withLab(({ store, runs, compile }) =>
              Effect.gen(function* () {
                const slow = { ...FIRST, flavour: "slow" };
                if (abandoned) {
                  yield* compile(tool, slow);
                  for (const file of storedFiles(store)) {
                    const lock = Str.replace(/-[0-9a-f]+$/u, ".lock")(file);
                    fs.rmSync(file);
                    fs.mkdirSync(lock);
                    backdate(lock, 60);
                  }
                }
                const [elapsed, results] = yield* Effect.timed(
                  Effect.all(
                    Arr.makeBy(4, () => compile(tool, slow)),
                    { concurrency: 4 }
                  )
                );
                for (const result of results)
                  assert.deepStrictEqual(result, {
                    code: 0,
                    output: "slow\nfirst",
                  });
                assert.strictEqual(runs(), abandoned ? 2 : 1);
                assert.isBelow(Duration.toSeconds(elapsed), 10);
                assert.lengthOf(storedFiles(store), 1);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );
};
