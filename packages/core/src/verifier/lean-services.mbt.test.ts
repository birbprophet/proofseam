import { execFileSync, spawn } from "node:child_process";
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

import { exhaustive } from "../exhaustive.fake.ts";
import {
  Archive,
  buildFixture,
  resolveCompilesDir,
  reusingCompiles,
  snapshot,
} from "./lean-services.fake.ts";

const TIMEOUT = 60_000;
const COMPILER = `#!/bin/sh
echo run >> "$LOG"
for input; do :; done
[ -s "$input" ] || exit 1
[ "$FLAVOUR" = slow ] && sleep 0.3
while [ "$1" != -c ] && [ "$1" != -o ]; do shift; done
{ echo "$FLAVOUR"; cat "$input"; } > "$2"
[ "$FLAVOUR" = empty ] && : > "$2"
[ "$FLAVOUR" = names ] && pwd >> "$2"
exit 0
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
  readonly scratch: "none" | "empty" | "filled" | "directory";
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
      input: Compile,
      prepare?: (output: string) => void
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
          {
            source,
            flag,
            flavour,
            guard,
            variable,
            search,
            extendEnv,
            scratch,
          },
          prepare = () => {}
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
            prepare(output);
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
                        [variable]: {
                          none: "set",
                          empty: temporary,
                          filled: temporary,
                          directory: cwd,
                        }[scratch],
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
  "current path": (entries: Entries) => ({
    entries: [...entries, { name: "./extra", mode: 0o644, body: "" }],
  }),
  "null in a name": (entries: Entries) => ({
    entries: [...entries, { name: "ex\0tra", mode: 0o644, body: "" }],
  }),
  "long name": (entries: Entries) => ({
    entries: [
      ...entries,
      { name: Str.repeat(256)("x"), mode: 0o644, body: "" },
    ],
  }),
  "long path": (entries: Entries) => ({
    entries: [
      ...entries,
      ...Arr.makeBy(6, (depth) => ({
        name: Arr.join(
          Arr.makeBy(depth + 1, () => Str.repeat(200)("d")),
          "/"
        ),
        mode: 0o755,
        body: null,
      })),
    ],
  }),
  "missing parent": (entries: Entries) => ({
    entries: [
      ...entries,
      { name: "missing-parent/extra", mode: 0o644, body: "" },
    ],
  }),
  "file as parent": (entries: Entries) => ({
    entries: [...entries, { name: "out/built/extra", mode: 0o644, body: "" }],
  }),
  "input as parent": (entries: Entries) => ({
    entries: [...entries, { name: "a.txt/extra", mode: 0o644, body: "" }],
  }),
  "directory for an output": (entries: Entries) => ({
    entries: Arr.map(entries, (entry) => ({ ...entry, body: null })),
  }),
  "empty output": (entries: Entries) => ({
    entries: Arr.map(entries, (entry) => ({
      ...entry,
      body: entry.body === null ? null : "",
    })),
  }),
  "not base64": (entries: Entries) => ({
    entries: [...entries, { name: "extra", mode: 0o644, body: "*" }],
  }),
  "special mode": (entries: Entries) => ({
    entries: [...entries, { name: "extra", mode: 0o4755, body: "" }],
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
  "current path",
  "null in a name",
  "long name",
  "long path",
  "missing parent",
  "file as parent",
  "input as parent",
  "directory for an output",
  "empty output",
  "not base64",
  "special mode",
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
  "current path": /leaves the directory/u,
  "null in a name": /leaves the directory/u,
  "long name": /leaves the directory/u,
  "long path": /is too long a path/u,
  "missing parent": /has no parent directory/u,
  "file as parent": /has no parent directory/u,
  "input as parent": /has no parent directory/u,
  "directory for an output": /out\/built is not a file/u,
  "empty output": /out\/built has no content/u,
  "not base64": /is not base64/u,
  "special mode": /mode/u,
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
  "copies a stored entry once, and only when it is a regular file with content",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          kind: ["file", "link", "directory"] as const,
          length: [0, 1, 4096],
        },
        prop: ({ kind, length }) =>
          withLab(({ root }) =>
            Effect.sync(() => {
              const text = Str.repeat(length)("x");
              const target = path.join(root, "target");
              const entry = kind === "file" ? target : path.join(root, "entry");
              fs.writeFileSync(target, text, { mode: 0o750 });
              if (kind === "link") fs.symlinkSync(target, entry);
              if (kind === "directory") fs.mkdirSync(entry);
              const copy = () => snapshot({ entry, scratch: root });
              if (kind === "link") assert.throws(copy, /ELOOP/u);
              else if (kind === "directory") assert.throws(copy, /not a file/u);
              else if (length === 0) assert.throws(copy, /is empty/u);
              else {
                const file = copy();
                fs.writeFileSync(target, "changed later");
                assert.strictEqual(fs.readFileSync(file, "utf8"), text);
                assert.strictEqual(fs.statSync(file).mode & 0o777, 0o750);
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "refuses a stored pipe at once instead of waiting for its writer",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { mode: [0o600, 0o644] },
        prop: ({ mode }) =>
          withLab(({ root }) =>
            Effect.acquireUseRelease(
              Effect.sync(() => {
                const entry = path.join(root, "pipe");
                execFileSync("mkfifo", ["-m", mode.toString(8), entry]);
                const woke = path.join(root, "woke");
                const writer = spawn(
                  "/bin/sh",
                  ["-c", 'sleep 3; : > "$1"; : > "$0"', entry, woke],
                  { stdio: "ignore" }
                );
                return { entry, woke, writer };
              }),
              ({ entry, woke }) =>
                Effect.sync(() => {
                  assert.throws(
                    () => snapshot({ entry, scratch: root }),
                    /not a file/u
                  );
                  assert.isFalse(fs.existsSync(woke));
                }),
              ({ writer }) =>
                Effect.sync(() => {
                  writer.kill("SIGKILL");
                })
            )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const digestOf = (text: string) =>
  createHash("sha256").update(text).digest("hex");

it.live(
  "refuses an unusable stored compile and never writes through an existing destination",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          tool: TOOLS,
          fault: [
            "empty entry",
            "linked entry",
            "linked destination",
            "existing destination",
          ] as const,
        },
        prop: ({ tool, fault }) =>
          withLab(({ root, store, runs, compile }) =>
            Effect.gen(function* () {
              yield* compile(tool, FIRST);
              const [file = ""] = storedFiles(store);
              const victim = path.join(root, "victim");
              const written = fs.readFileSync(file, "utf8");
              fs.writeFileSync(
                victim,
                fault === "linked entry" ? written : "victim",
                { mode: 0o600 }
              );
              if (fault === "empty entry") {
                fs.writeFileSync(
                  Str.replace(/[0-9a-f]{64}$/u, digestOf(""))(file),
                  ""
                );
                fs.rmSync(file);
              }
              if (fault === "linked entry") {
                fs.rmSync(file);
                fs.symlinkSync(victim, file);
              }
              const exit = yield* Effect.exit(
                compile(tool, FIRST, (output) => {
                  if (fault === "linked destination")
                    fs.symlinkSync(victim, output);
                  if (fault === "existing destination")
                    fs.linkSync(victim, output);
                })
              );
              assert.strictEqual(exit._tag, "Failure", fault);
              if (exit._tag === "Failure")
                assert.match(
                  String(Cause.squash(exit.cause)),
                  {
                    "empty entry": /stored output is empty/u,
                    "linked entry": /ELOOP/u,
                    "linked destination": /EEXIST/u,
                    "existing destination": /EEXIST/u,
                  }[fault],
                  fault
                );
              assert.strictEqual(runs(), 1, fault);
              assert.strictEqual(
                fs.readFileSync(victim, "utf8"),
                fault === "linked entry" ? written : "victim"
              );
              assert.strictEqual(fs.statSync(victim).mode & 0o777, 0o600);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "never stores a compile output that is empty or names its own directory",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { tool: TOOLS, flavour: ["plain", "empty", "names"] as const },
        prop: ({ tool, flavour }) =>
          withLab(({ store, runs, compile }) =>
            Effect.gen(function* () {
              const input = { ...FIRST, flavour };
              const outputs = {
                plain: "plain\nfirst",
                empty: "",
                names: `names\nfirst${CWD}\n`,
              };
              for (const attempt of [1, 2]) {
                assert.deepStrictEqual(yield* compile(tool, input), {
                  code: 0,
                  output: outputs[flavour],
                });
                const stores = flavour === "plain";
                assert.strictEqual(runs(), stores ? 1 : attempt, flavour);
                assert.lengthOf(storedFiles(store), stores ? 1 : 0, flavour);
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "uses PROOFSEAM_LEAN_COMPILES_DIR only when it is a canonical absolute path",
  () =>
    Effect.gen(function* () {
      const fallback = path.join(
        os.tmpdir(),
        `proofseam-lean-compiles-${String(process.getuid?.() ?? "")}`
      );
      const valid = path.join(os.tmpdir(), "proofseam-ci-compiles");
      const verdict = yield* exhaustive({
        axes: {
          value: [
            "unset",
            "empty",
            "relative",
            "unnormalized",
            "nul",
            "valid",
          ] as const,
        },
        prop: ({ value }) =>
          Effect.sync(() => {
            const raw = {
              unset: undefined,
              empty: "",
              relative: "cache/lean-compiles",
              unnormalized: `${valid}/../lean-compiles`,
              nul: `${valid}\0extra`,
              valid,
            }[value];
            if (value !== "valid" && value !== "unset") {
              assert.throws(
                () => resolveCompilesDir(raw),
                /^PROOFSEAM_LEAN_COMPILES_DIR must be a canonical absolute path$/u,
                value
              );
              return;
            }
            assert.strictEqual(
              resolveCompilesDir(raw),
              value === "valid" ? valid : fallback,
              value
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
