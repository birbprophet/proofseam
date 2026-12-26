import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { DRV_SRC } from "./lean-driver.ts";
import { reusingCompile } from "./lean-services.fake.ts";
import { KERNEL_PIN } from "./types.ts";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);
const CONCURRENCY = 3;

export interface DriverCase {
  readonly text: string;
  readonly audit: boolean;
  readonly forbid?: ReadonlyArray<string>;
}

export const runDriverBatch = (cases: ReadonlyArray<DriverCase>) =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "driver-batch-"))
          )
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      const sysroot = path.dirname(path.dirname(LEAN));
      const env = {
        PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
        LEAN_PATH: root,
        LEAN_SYSROOT: sysroot,
      };
      const run = (command: string, args: ReadonlyArray<string>) =>
        Effect.tryPromise({
          try: () =>
            exec(command, [...args], {
              cwd: root,
              env,
              maxBuffer: 1 << 26,
            }),
          catch: (e) =>
            typeof e === "object" && e !== null && "stderr" in e
              ? Str.trim(String(e.stderr))
              : String(e),
        });
      fs.writeFileSync(path.join(root, "Driver.lean"), DRV_SRC);
      const compile = (command: string, args: ReadonlyArray<string>) =>
        reusingCompile({
          command,
          args,
          cwd: root,
          env,
          extendEnv: false,
          run: run(command, args),
        });
      const inRoot = (name: string) => path.join(root, name);
      const driver = inRoot("driver");
      yield* compile(LEAN, ["-c", inRoot("driver.c"), inRoot("Driver.lean")]);
      yield* compile(path.join(path.dirname(LEAN), "leanc"), [
        "-O0",
        inRoot("driver.c"),
        "-o",
        driver,
        "-lleanshared",
        `-Wl,-rpath,${path.join(sysroot, "lib/lean")}`,
      ]);
      return yield* Effect.forEach(
        cases,
        ({ text, audit, forbid }, i) => {
          const mod = `Case${String(i)}`;
          fs.writeFileSync(path.join(root, `${mod}.lean`), text);
          const built = run(driver, ["build", "n", mod]);
          const args =
            forbid === undefined
              ? ["audit", "n", mod]
              : ["forbid", "n", String(forbid.length), ...forbid, mod];
          return Effect.result(
            Effect.map(
              audit || forbid !== undefined
                ? Effect.andThen(built, run(driver, args))
                : built,
              ({ stdout }) => stdout
            )
          );
        },
        { concurrency: CONCURRENCY }
      );
    })
  );
