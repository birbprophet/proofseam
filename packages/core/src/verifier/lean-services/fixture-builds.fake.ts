import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { Archive, buildFixture } from "../lean-services.fake.ts";
import {
  leanServicesOps,
  readUtf8,
  storedFiles,
  WHOLE,
  withLab,
} from "./fixtures.fake.ts";

const { editInPlace } = leanServicesOps;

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

type Entries = typeof Archive.Type.entries;
const decodeArchive = Schema.decodeSync(Schema.fromJsonString(Archive));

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

export const registerFixtureBuildTests = () => {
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
                      readUtf8(path.join(cwd, "out", "built")),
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
                  Str.split("\n")(Str.trim(readUtf8(log))),
                  change === "nothing" ? 1 : 2,
                  change
                );
              }).pipe(Effect.orDie)
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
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
    { timeout: 60_000 }
  );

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
                const honest = decodeArchive(readUtf8(file));
                const forged = JSON.stringify({
                  key: honest.key,
                  ...FORGERIES[forgery](honest.entries, root),
                });
                const digest = createHash("sha256")
                  .update(forged)
                  .digest("hex");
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
                  readUtf8(path.join(cwd, "a.txt")),
                  "one"
                );
                assert.isFalse(fs.existsSync(path.join(root, "escaped")));
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );
};
