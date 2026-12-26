import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { DRV_SRC } from "./lean-driver.ts";
import { reusingCompile } from "./lean-services.fake.ts";
import { KERNEL_PIN } from "./types.ts";

const sliceBetween = (source: string, start: string, end?: string): string => {
  const from = Str.indexOf(start)(source);
  if (Option.isNone(from)) throw new Error(`Driver anchor missing: ${start}`);
  const tail = Str.slice(from.value)(source);
  if (end === undefined) return tail;
  const to = Str.indexOf(end)(tail);
  if (Option.isNone(to)) throw new Error(`Driver anchor missing: ${end}`);
  return Str.slice(0, to.value)(tail);
};

const batchDriverSource = (cases: ReadonlyArray<DriverCase>): string => {
  const needsAudit = Arr.some(cases, (c) => c.audit);
  if (needsAudit) return DRV_SRC;
  const needsForbid = Arr.some(cases, (c) => c.forbid !== undefined);
  const head = [
    "import Lean.Elab.Frontend",
    "open Lean Elab",
    sliceBetween(DRV_SRC, "def K :=", "open Lean Elab"),
    sliceBetween(DRV_SRC, "def metaRoots", 'elab "import_state% "'),
    sliceBetween(DRV_SRC, "def isPlainName", "def isVacuityExempt"),
  ];
  const buildBranch = sliceBetween(DRV_SRC, '  | "build" :: n :: rest =>');
  if (!needsForbid) {
    return Arr.join(
      [
        ...head,
        "def main (args : List String) : IO Unit := do",
        "  initSearchPath (← findSysroot)",
        "  match args with",
        buildBranch,
      ],
      "\n"
    );
  }
  return Arr.join(
    [
      ...head,
      sliceBetween(DRV_SRC, "def axiomNode", "partial def axiomsOf"),
      sliceBetween(DRV_SRC, "def moduleConsts", '  | "audit" :: n :: mods =>'),
      buildBranch,
    ],
    "\n"
  );
};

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
      fs.writeFileSync(
        path.join(root, "Driver.lean"),
        batchDriverSource(cases)
      );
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
      yield* compile(LEAN, [
        "-j1",
        "-Dlinter.all=false",
        "-c",
        inRoot("driver.c"),
        inRoot("Driver.lean"),
      ]);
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
