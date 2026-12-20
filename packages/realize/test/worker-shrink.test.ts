import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import type * as C from "@proofseam/contract";
import * as R from "@proofseam/realize";
import * as E from "effect/Effect";
import * as F from "effect/Fiber";

const WORKER = `import fs from "node:fs";
import { createInterface } from "node:readline";
const mode = process.argv[2] ?? "ok";
if (process.argv[3] !== undefined)
  fs.writeFileSync(process.argv[3], String(process.pid));
if (mode === "spam")
  for (let i = 0; i < 10000; i += 1) console.error("x".repeat(100));
let answered = false;
createInterface({ input: process.stdin }).on("line", (line) => {
  if (answered) return;
  answered = true;
  const req = JSON.parse(line);
  console.log(
    JSON.stringify({ _tag: "ok", value: req.value ?? { _tag: "none" } })
  );
});`;
const none: C.TaggedValue = { _tag: "none" };
const iv = (n: bigint): C.TaggedValue => ({ _tag: "int", value: String(n) });
const alive = (pid: number) => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};
const pidOf = (path: string) => Number(fs.readFileSync(path, "utf8"));
const echo = { _tag: "echo", value: none } as const;

describe("worker process lifecycle and tagged value shrinker", () => {
  it.live(
    "drains stderr and kills workers on timeout, interrupt, and close",
    () =>
      E.gen(function* () {
        const livePid = yield* E.gen(function* () {
          const dir = yield* E.acquireRelease(
            E.sync(() => fs.mkdtempSync(join(tmpdir(), "proofseam-worker-"))),
            (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
          );
          const file = join(dir, "worker.mjs");
          fs.writeFileSync(file, WORKER);
          const spawnW = (mode: string, timeoutMs: number) =>
            R.acquireWorkerProcess({
              command: process.execPath,
              args: [file, mode, join(dir, `${mode}.pid`)],
              timeoutMs,
            });
          const quiet = yield* spawnW("quiet", 5_000);
          const ready = yield* quiet.send(echo);
          assert.strictEqual(ready._tag, "ok");
          const timedOut = yield* quiet.send(echo, 80);
          assert.deepStrictEqual(
            [timedOut._tag, timedOut._tag === "err" ? timedOut.code : ""],
            ["err", "protocol_error"]
          );
          const quietPid = pidOf(join(dir, "quiet.pid"));
          assert.isFalse(alive(quietPid));
          const spam = yield* spawnW("spam", 5_000);
          const echoed = yield* spam.send(echo);
          const spamPid = pidOf(join(dir, "spam.pid"));
          assert.strictEqual(echoed._tag, "ok");
          assert.isTrue(alive(spamPid));
          const fiber = yield* E.forkChild(spam.send(echo));
          yield* E.yieldNow;
          yield* F.interrupt(fiber);
          assert.isFalse(alive(spamPid));
          yield* spam.restart;
          const echoedAgain = yield* spam.send(echo);
          assert.strictEqual(echoedAgain._tag, "ok");
          return pidOf(join(dir, "spam.pid"));
        }).pipe(E.scoped);
        assert.isFalse(alive(livePid));
      })
  );
  it.effect(
    "bounds and deterministically shrinks ints and nested structs",
    () =>
      E.gen(function* () {
        const run = (
          initial: C.TaggedValue,
          keep: (v: C.TaggedValue) => boolean
        ) =>
          R.shrinkTaggedValue({
            initial,
            predicate: (v) => E.succeed(keep(v)),
            maxAttempts: 64,
          });
        const neg = yield* run(iv(-100n), (v) =>
          Boolean(v._tag === "int" && BigInt(v.value) <= -10n)
        );
        assert.deepStrictEqual(neg.value, iv(-10n));
        const nested = yield* run(
          {
            _tag: "struct",
            value: { z: iv(3n), a: { _tag: "str", value: "abc" } },
          },
          (v) => v._tag === "struct" && v.value.a?._tag === "str"
        );
        assert.deepStrictEqual(nested.value, {
          _tag: "struct",
          value: { z: none, a: { _tag: "str", value: "" } },
        });
        for (const initial of [
          { _tag: "str", value: "" },
          { _tag: "bytes", value: "" },
          { _tag: "list", value: [] },
        ] as const) {
          const out = yield* R.shrinkTaggedValue({
            initial,
            predicate: () => E.succeed(true),
            maxAttempts: 2,
          });
          assert.isTrue(out.attempts <= 2);
        }
      })
  );
});
