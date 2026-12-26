import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { OLEAN_INSPECTOR } from "./lean-driver.ts";
import { buildFixture } from "./lean-services.fake.ts";
import { KERNEL_PIN } from "./types.ts";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const CONCURRENCY = 3;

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
      write(
        path.join(inspector, "Inspector.lean"),
        Str.replace(
          "def main : IO Unit",
          "def inspectorMain : IO Unit"
        )(OLEAN_INSPECTOR)
      );
      write(path.join(inspector, "Runner.lean"), runner);
      const workers = Num.clamp({ minimum: 1, maximum: CONCURRENCY })(
        names.length
      );
      const chunkSize = Math.ceil(names.length / workers);
      const chunks = Arr.filter(
        Arr.makeBy(workers, (i) =>
          names.slice(i * chunkSize, (i + 1) * chunkSize)
        ),
        (chunk) => chunk.length > 0
      );
      const buildJobs =
        chunks.length <= 1
          ? [
              Effect.suspend(() => {
                write(
                  path.join(cases, "cases.txt"),
                  `${Arr.join(names, "\n")}\n`
                );
                write(path.join(cases, "Builder.lean"), builder);
                return buildFixture({
                  lean: LEAN,
                  cwd: cases,
                  steps: [["Builder.lean"]],
                });
              }),
            ]
          : Arr.map(chunks, (chunk, idx) =>
              Effect.suspend(() => {
                const listName = `cases-${String(idx)}.txt`;
                const builderName = `Builder${String(idx)}.lean`;
                write(path.join(cases, listName), `${Arr.join(chunk, "\n")}\n`);
                write(
                  path.join(cases, builderName),
                  Str.replaceAll('"cases.txt"', `"${listName}"`)(builder)
                );
                return buildFixture({
                  lean: LEAN,
                  cwd: cases,
                  steps: [[builderName]],
                });
              })
            );
      yield* Effect.all(
        [
          buildFixture({
            lean: LEAN,
            cwd: inspector,
            steps: [["-o", "Inspector.olean", "Inspector.lean"]],
          }),
          ...buildJobs,
        ],
        { concurrency: CONCURRENCY + 1 }
      );
      const outputs = yield* Effect.forEach(
        chunks,
        (chunk) =>
          Effect.tryPromise(() =>
            exec(
              LEAN,
              ["-j1", "--run", path.join(inspector, "Runner.lean"), ...chunk],
              {
                cwd: cases,
                env: {
                  PATH: path.dirname(LEAN),
                  LEAN_PATH: `${cases}:${inspector}`,
                },
              }
            )
          ),
        { concurrency: CONCURRENCY }
      );
      return Arr.join(
        Arr.filter(
          Arr.map(outputs, ({ stdout }) => Str.trim(stdout)),
          (s) => s !== ""
        ),
        "\n"
      );
    })
  );
