import { execFileSync, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { snapshot } from "../lean-services.fake.ts";
import {
  CWD,
  FIRST,
  readUtf8,
  storedFiles,
  TOOLS,
  withLab,
} from "./fixtures.fake.ts";

const digestOf = (text: string) =>
  createHash("sha256").update(text).digest("hex");

export const registerSnapshotAndOutputTests = () => {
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
                const entry =
                  kind === "file" ? target : path.join(root, "entry");
                fs.writeFileSync(target, text, { mode: 0o750 });
                if (kind === "link") fs.symlinkSync(target, entry);
                if (kind === "directory") fs.mkdirSync(entry);
                const copy = () => snapshot({ entry, scratch: root });
                if (kind === "link") assert.throws(copy, /ELOOP/u);
                else if (kind === "directory")
                  assert.throws(copy, /not a file/u);
                else if (length === 0) assert.throws(copy, /is empty/u);
                else {
                  const file = copy();
                  fs.writeFileSync(target, "changed later");
                  assert.strictEqual(readUtf8(file), text);
                  assert.strictEqual(fs.statSync(file).mode & 0o777, 0o750);
                }
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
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
    { timeout: 60_000 }
  );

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
                const written = readUtf8(file);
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
                  readUtf8(victim),
                  fault === "linked entry" ? written : "victim"
                );
                assert.strictEqual(fs.statSync(victim).mode & 0o777, 0o600);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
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
    { timeout: 60_000 }
  );
};
