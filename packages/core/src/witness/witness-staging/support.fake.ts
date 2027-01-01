import * as fs from "node:fs";
import * as path from "node:path";

import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import * as Schedule from "effect/Schedule";
import * as Sem from "effect/Semaphore";

import { hostOps, ORIGINAL, withRoot } from "../../staged-harness.fake.ts";
import type { LakeInfo } from "../core.ts";
import * as W from "../runtime.ts";

const { write } = hostOps;

export const UNSANDBOXED = /OS sandbox unavailable|Lean failed/u;
export const TOOLCHAIN = "toolchains/leanprover--lean4---v4.36.0";
export const FAKE_LEANC = `#!/bin/sh
cp "\${0%/*}/driver" "$4"
chmod 755 "$4"
`;
export const LAKE: LakeInfo = { deps: [], extra: [], opts: [], query: false };

const probe = (tag: string) => `#!/bin/sh
: > ran
echo x 2>/dev/null > "\${0%/*}/new"
echo ${tag}
`;

const setup = (root: string) =>
  Effect.gen(function* () {
    const elan = path.join(root, "elan");
    const bin = path.join(elan, TOOLCHAIN, "bin");
    write(path.join(bin, "lean"), probe(ORIGINAL));
    write(path.join(bin, "lake"), probe(ORIGINAL));
    write(path.join(bin, "leanc"), FAKE_LEANC);
    write(path.join(bin, "driver"), probe(ORIGINAL));
    const env = W.mkEnv({ src: { ELAN_HOME: elan, TMPDIR: root } });
    const rt: W.Rt = {
      ...env,
      sem: yield* Sem.make(2),
      jobs: 1,
      mem: { kind: "watchdog", maxMiB: 1024 },
    };
    const stage = path.join(rt.rC, "stage");
    fs.mkdirSync(stage);
    return { bin, rt, stage };
  });

export type Setup = Effect.Success<ReturnType<typeof setup>>;

const withHome = <A, E, R>(use: (root: string) => Effect.Effect<A, E, R>) =>
  withRoot((root) =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const previous = process.env["HOME"];
        process.env["HOME"] = path.join(root, "home");
        return previous;
      }),
      () => use(root),
      (previous) =>
        Effect.sync(() => {
          if (previous === undefined) delete process.env["HOME"];
          else process.env["HOME"] = previous;
        })
    )
  );

const run = (
  { rt, stage }: Setup,
  cmd: string,
  args: ReadonlyArray<string> = []
) =>
  W.runSb({
    ctx: [rt, cmd, undefined, 20_000, LAKE],
    ca: [cmd, args],
    wD: stage,
    env0: rt.env,
    phase: "probe",
  });

const CACHE_CHURN = `const fs = require("node:fs");
const base = process.argv[1];
const isDir = process.argv[2] === "build";
const counter = process.argv[3];
const targets = Array.from({ length: 4 }, (_, n) =>
  base + (isDir ? "/b-churn-" + n : "/drv-churn-" + n + ".lock")
);
for (;;) {
  for (const t of targets) {
    if (isDir) fs.mkdirSync(t);
    else fs.writeFileSync(t, "");
  }
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 1);
  for (const t of targets) fs.rmSync(t, { recursive: true, force: true });
  fs.appendFileSync(counter, "\\n");
}`;

const churnCycles = (counter: string) =>
  fs.existsSync(counter) ? fs.statSync(counter).size : 0;

const startCacheChurn = (
  base: string,
  kind: "lock" | "build",
  counter: string
) =>
  Effect.gen(function* () {
    yield* ChildProcess.make(
      process.execPath,
      ["-e", CACHE_CHURN, base, kind, counter],
      {
        stdin: "ignore",
        stdout: "ignore",
        stderr: "ignore",
        forceKillAfter: "150 millis",
      }
    );
    return yield* Effect.sync(() => churnCycles(counter)).pipe(
      Effect.repeat({
        until: (count) => count >= 1,
        schedule: Schedule.spaced(5),
      })
    );
  });

const readUtf8 = (filePath: string) =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const stagingOps = {
  churnCycles,
  probe,
  readUtf8,
  run,
  setup,
  startCacheChurn,
  withHome,
};
