import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { OLEAN_INSPECTOR } from "../../src/verifier/lean-driver.ts";
import { KERNEL_PIN } from "../../src/verifier/types.ts";
import { buildFixture } from "./lean-services.ts";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

export const inspectCases = ({
  builder,
  runner,
  files,
  names,
}: {
  readonly builder: string;
  readonly runner: string;
  readonly files: Readonly<Record<string, string>>;
  readonly names: ReadonlyArray<string>;
}) =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "case-inspector-"))
          )
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      );
      const cases = path.join(root, "cases");
      const inspector = path.join(root, "inspector");
      const write = (file: string, text: string) => {
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.writeFileSync(file, text);
      };
      for (const [name, text] of R.toEntries(files))
        write(path.join(cases, name), text);
      write(path.join(cases, "cases.txt"), `${Arr.join(names, "\n")}\n`);
      write(path.join(cases, "Builder.lean"), builder);
      write(
        path.join(inspector, "Inspector.lean"),
        Str.replace(
          "def main : IO Unit",
          "def inspectorMain : IO Unit"
        )(OLEAN_INSPECTOR)
      );
      write(path.join(inspector, "Runner.lean"), runner);
      yield* Effect.all(
        [
          buildFixture({
            lean: LEAN,
            cwd: inspector,
            steps: [["-o", "Inspector.olean", "Inspector.lean"]],
          }),
          buildFixture({ lean: LEAN, cwd: cases, steps: [["Builder.lean"]] }),
        ],
        { concurrency: 2 }
      );
      const { stdout } = yield* Effect.tryPromise(() =>
        exec(
          LEAN,
          ["-j1", "--run", path.join(inspector, "Runner.lean"), ...names],
          {
            cwd: cases,
            env: {
              PATH: path.dirname(LEAN),
              LEAN_PATH: `${cases}:${inspector}`,
            },
          }
        )
      );
      return Str.trim(stdout);
    })
  );
