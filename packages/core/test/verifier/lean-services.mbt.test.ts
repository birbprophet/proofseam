import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.ts";
import {
  Archive,
  buildFixture,
  readVerified,
  reusingCompiles,
} from "./lean-services.ts";

const TIMEOUT = 60_000;
const COMPILER = `#!/bin/sh
echo run >> "$LOG"
for input; do :; done
[ -s "$input" ] || exit 1
[ "$FLAVOUR" = slow ] && sleep 0.3
while [ "$1" != -c ] && [ "$1" != -o ]; do shift; done
{ echo "$FLAVOUR"; cat "$input"; } > "$2"
`;

const CWD = "<cwd>";

interface Compile {
  readonly source: string;
  readonly flag: string;
  readonly flavour: string;
  readonly guard: string;
  readonly variable: string;
  readonly search: string;
  readonly extendEnv: boolean;
  readonly scratch: "none" | "empty" | "filled";
}
const FIRST: Compile = {
  source: "first",
  flag: "-j1",
  flavour: "plain",
  guard: "MemoryMax=1",
  variable: "ZONE",
  search: CWD,
  extendEnv: false,
  scratch: "none",
};

const withLab = <A, E, R>(
  use: (lab: {
    readonly root: string;
    readonly store: string;
    readonly runs: () => number;
    readonly compile: (
      tool: Tool,
      input: Compile
    ) => Effect.Effect<{ readonly code: number; readonly output: string }>;
  }) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const root = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "lean-services-"))
      );
      fs.mkdirSync(path.join(root, "bin"));
      fs.mkdirSync(path.join(root, "lib/lean"), { recursive: true });
      fs.writeFileSync(path.join(root, "lib/lean/libleanshared.so"), "shared");
      for (const tool of TOOLS)
        fs.writeFileSync(path.join(root, "bin", tool), COMPILER, {
          mode: 0o755,
        });
      for (const file of ["bin/lean", "bin/leanc", "lib/lean/libleanshared.so"])
        fs.utimesSync(path.join(root, file), WHOLE, WHOLE);
      return root;
    }),
    (root) => {
      const store = path.join(root, "store");
      const log = path.join(root, "log");
      const layer = Layer.provide(reusingCompiles(store), NodeServices.layer);
      return use({
        root,
        store,
        runs: () =>
          fs.existsSync(log)
            ? Str.split("\n")(fs.readFileSync(log, "utf8")).length - 1
            : 0,
        compile: (
          tool,
          { source, flag, flavour, guard, variable, search, extendEnv, scratch }
        ) =>
          Effect.gen(function* () {
            const cwd = path.join(
              fs.mkdtempSync(path.join(root, "work-")),
              "build"
            );
            fs.mkdirSync(cwd);
            const [flagOf, from, to] =
              tool === "lean" ? ["-c", "d.lean", "d.c"] : ["-o", "d.c", "d"];
            const [input, output] = [path.join(cwd, from), path.join(cwd, to)];
            const placed = Str.replaceAll(CWD, cwd);
            const temporary = fs.mkdtempSync(path.join(root, "scratch-"));
            if (scratch === "filled")
              fs.writeFileSync(path.join(temporary, "file"), "");
            fs.writeFileSync(input, source);
            const spawner = yield* ChildProcessSpawner.ChildProcessSpawner;
            const code = yield* Effect.scoped(
              Effect.flatMap(
                spawner.spawn(
                  ChildProcess.make(
                    "/usr/bin/env",
                    [
                      `GUARD=${guard}`,
                      path.join(root, "bin", tool),
                      placed(flag),
                      flagOf,
                      output,
                      input,
                    ],
                    {
                      cwd,
                      env: {
                        LOG: log,
                        FLAVOUR: placed(flavour),
                        PATH: "/usr/bin:/bin",
                        LEAN_PATH: placed(search),
                        [variable]: scratch === "none" ? "set" : temporary,
                      },
                      extendEnv,
                    }
                  )
                ),
                (child) => child.exitStatus
              )
            );
            return {
              code: code._tag === "Exited" ? Number(code.code) : -1,
              output: fs.existsSync(output)
                ? Str.replaceAll(cwd, CWD)(fs.readFileSync(output, "utf8"))
                : "",
            };
          }).pipe(Effect.provide(layer), Effect.orDie),
      });
    },
    (root) =>
      Effect.sync(() => {
        fs.rmSync(root, { recursive: true, force: true });
      })
  );

const TOOLS = ["lean", "leanc"] as const;
type Tool = (typeof TOOLS)[number];
const touch = (root: string, file: string) => {
  fs.appendFileSync(path.join(root, file), "\n");
};
const storedFiles = (store: string) =>
  Arr.map(fs.readdirSync(store), (name) => path.join(store, name));
const WHOLE = 1_700_000_000;
const editInPlace = (file: string, from: string, to: string) => {
  const before = fs.statSync(file, { bigint: true });
  const source = fs.readFileSync(file, "utf8");
  fs.writeFileSync(file, Str.replace(from, to)(source));
  fs.utimesSync(file, WHOLE, WHOLE);
  const after = fs.statSync(file, { bigint: true });
  assert.deepStrictEqual(
    [after.ino, after.size, after.mtimeNs],
    [before.ino, before.size, before.mtimeNs]
  );
};
const HOUR = 60 * 60;
const backdate = (file: string, seconds: number) => {
  const past = fs.statSync(file).mtimeMs / 1000 - seconds;
  fs.utimesSync(file, past, past);
};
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
  TIMEOUT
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
  TIMEOUT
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
  TIMEOUT
);

const FIXTURE_CHANGES = [
  "nothing",
  "source",
  "file name",
  "steps",
  "compiler",
  "compiler bytes in place",
  "empty directory",
  "file mode",
  "stored bytes",
  "names its directory",
] as const;

it.live(
  "reuses a fixture build exactly when its files, directories, steps, compiler, and stored bytes are unchanged",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { change: FIXTURE_CHANGES },
        prop: ({ change }) =>
          withLab(({ root, store }) =>
            Effect.gen(function* () {
              const log = path.join(root, "fixture-log");
              const lean = path.join(root, "bin", "lean");
              fs.writeFileSync(
                lean,
                `#!/bin/sh\necho run >> "${log}"\n/bin/mkdir -p out\n{ echo "$2"; /bin/cat *.txt; } > out/built\n${change === "names its directory" ? "pwd > out/place\n" : ""}`,
                { mode: 0o755 }
              );
              fs.utimesSync(lean, WHOLE, WHOLE);
              const build = (
                name: string,
                text: string,
                step: string,
                prepare: (cwd: string) => void = () => {}
              ) =>
                Effect.gen(function* () {
                  const cwd = fs.mkdtempSync(path.join(root, "fixture-"));
                  fs.writeFileSync(path.join(cwd, name), text);
                  prepare(cwd);
                  yield* buildFixture({
                    lean,
                    cwd,
                    steps: [[step]],
                    dir: store,
                  });
                  assert.strictEqual(
                    fs.readFileSync(path.join(cwd, "out", "built"), "utf8"),
                    `${step}\n${text}`,
                    change
                  );
                });
              yield* build("a.txt", "one", "s");
              if (change === "compiler") fs.appendFileSync(lean, "\n");
              if (change === "compiler bytes in place")
                editInPlace(lean, "echo run", "echo ran");
              if (change === "stored bytes")
                for (const file of storedFiles(store))
                  fs.appendFileSync(file, " ");
              yield* build(
                change === "file name" ? "b.txt" : "a.txt",
                change === "source" ? "two" : "one",
                change === "steps" ? "t" : "s",
                (cwd) => {
                  if (change === "empty directory")
                    fs.mkdirSync(path.join(cwd, "out"));
                  if (change === "file mode")
                    fs.chmodSync(path.join(cwd, "a.txt"), 0o600);
                }
              );
              assert.lengthOf(
                Str.split("\n")(Str.trim(fs.readFileSync(log, "utf8"))),
                change === "nothing" ? 1 : 2,
                change
              );
            }).pipe(Effect.orDie)
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "never stores a fixture build that fails or rewrites its own input",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: ["fails", "rewrites"] as const },
        prop: ({ fault }) =>
          withLab(({ root, store }) =>
            Effect.gen(function* () {
              const lean = path.join(root, "bin", "lean");
              fs.writeFileSync(
                lean,
                `#!/bin/sh\n${fault === "fails" ? "exit 1" : "echo more >> a.txt\necho made > built"}\n`,
                { mode: 0o755 }
              );
              const cwd = fs.mkdtempSync(path.join(root, "fixture-"));
              fs.writeFileSync(path.join(cwd, "a.txt"), "one");
              const exit = yield* Effect.exit(
                buildFixture({ lean, cwd, steps: [["s"]], dir: store })
              );
              assert.strictEqual(exit._tag, "Failure", fault);
              assert.lengthOf(storedFiles(store), 0);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const FORGERIES = {
  "another key": (entries: Entries) => ({ key: "other", entries }),
  empty: () => ({ entries: [] }),
  "parent path": (entries: Entries) => ({
    entries: [...entries, { name: "../escaped", mode: 0o644, body: "" }],
  }),
  "absolute path": (entries: Entries, root: string) => ({
    entries: [
      ...entries,
      { name: path.join(root, "escaped"), mode: 0o644, body: "" },
    ],
  }),
  "unnormalised path": (entries: Entries) => ({
    entries: [...entries, { name: "out/../extra", mode: 0o644, body: "" }],
  }),
  "replaced input": (entries: Entries) => ({
    entries: [...entries, { name: "a.txt", mode: 0o644, body: "" }],
  }),
  "repeated entry": (entries: Entries) => ({
    entries: [...entries, ...entries],
  }),
  "missing output": (entries: Entries) => ({
    entries: Arr.filter(entries, ({ body }) => body === null),
  }),
  "not an archive": () => ({ entries: "none" }),
  link: (entries: Entries) => ({ entries }),
} as const;
type Entries = typeof Archive.Type.entries;
const decodeArchive = Schema.decodeSync(Schema.fromJsonString(Archive));
const FORGERY_KEYS = [
  "another key",
  "empty",
  "parent path",
  "absolute path",
  "unnormalised path",
  "replaced input",
  "repeated entry",
  "missing output",
  "not an archive",
  "link",
] as const satisfies ReadonlyArray<keyof typeof FORGERIES>;
const REFUSALS = {
  "another key": /belongs to another build/u,
  empty: /it is empty/u,
  "parent path": /leaves the directory/u,
  "absolute path": /leaves the directory/u,
  "unnormalised path": /leaves the directory/u,
  "replaced input": /replaces an input/u,
  "repeated entry": /appears twice/u,
  "missing output": /it lacks out\/built/u,
  "not an archive": /entries/u,
  link: /ELOOP/u,
} as const satisfies Record<(typeof FORGERY_KEYS)[number], RegExp>;

it.live(
  "refuses a forged archive with a valid digest before it writes anything",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { forgery: FORGERY_KEYS },
        prop: ({ forgery }) =>
          withLab(({ root, store }) =>
            Effect.gen(function* () {
              const lean = path.join(root, "bin", "lean");
              fs.writeFileSync(
                lean,
                "#!/bin/sh\n/bin/mkdir -p out\necho built > out/built\n",
                { mode: 0o755 }
              );
              const build = Effect.gen(function* () {
                const cwd = fs.mkdtempSync(path.join(root, "fixture-"));
                fs.writeFileSync(path.join(cwd, "a.txt"), "one");
                const exit = yield* Effect.exit(
                  buildFixture({
                    lean,
                    cwd,
                    steps: [["-o", "out/built"]],
                    dir: store,
                  })
                );
                return { cwd, exit };
              });
              assert.strictEqual((yield* build).exit._tag, "Success");
              const [file = ""] = storedFiles(store);
              const honest = decodeArchive(fs.readFileSync(file, "utf8"));
              const forged = JSON.stringify({
                key: honest.key,
                ...FORGERIES[forgery](honest.entries, root),
              });
              const digest = createHash("sha256").update(forged).digest("hex");
              const planted = path.join(store, `${honest.key}-${digest}`);
              fs.rmSync(file);
              if (forgery === "link") {
                fs.writeFileSync(path.join(root, "elsewhere"), forged);
                fs.symlinkSync(path.join(root, "elsewhere"), planted);
              } else fs.writeFileSync(planted, forged);
              const { cwd, exit } = yield* build;
              assert.strictEqual(exit._tag, "Failure", forgery);
              if (exit._tag === "Failure")
                assert.match(
                  String(Cause.squash(exit.cause)),
                  REFUSALS[forgery],
                  forgery
                );
              assert.deepStrictEqual(fs.readdirSync(cwd), ["a.txt"], forgery);
              assert.strictEqual(
                fs.readFileSync(path.join(cwd, "a.txt"), "utf8"),
                "one"
              );
              assert.isFalse(fs.existsSync(path.join(root, "escaped")));
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "returns stored bytes only when the bytes it read match the name",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { length: [0, 1, 4096], forged: [false, true] },
        prop: ({ length, forged }) =>
          withLab(({ root }) =>
            Effect.sync(() => {
              const text = Str.repeat(length)("x");
              const digest = createHash("sha256").update(text).digest("hex");
              const file = path.join(root, `key-${digest}`);
              fs.writeFileSync(file, forged ? `${text}y` : text);
              if (forged)
                assert.throws(() => readVerified(file), /changed after/u);
              else
                assert.strictEqual(
                  Buffer.from(readVerified(file).bytes).toString("utf8"),
                  text
                );
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
