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
import { buildFixture, reusingCompile } from "./lean-services.fake.ts";
import { KERNEL_PIN } from "./types.ts";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const CONCURRENCY = process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 3;

const belongsToChunk = (
  file: string,
  chunkSet: ReadonlySet<string>
): boolean => {
  const head = Str.split("/")(file)[0];
  if (chunkSet.has(head)) return true;
  const stem = Str.split(".")(file)[0];
  return chunkSet.has(stem) || chunkSet.has(file);
};

const copyTree = (src: string, dst: string): void => {
  for (const entry of fs.readdirSync(src, { withFileTypes: true })) {
    const from = path.join(src, entry.name);
    const to = path.join(dst, entry.name);
    if (entry.isDirectory()) {
      fs.mkdirSync(to, { recursive: true });
      copyTree(from, to);
    } else if (entry.isFile() && !fs.existsSync(to)) {
      fs.linkSync(from, to);
    }
  }
};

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
      fs.mkdirSync(cases, { recursive: true });
      const runnerBody = Str.startsWith("import Inspector\n")(runner)
        ? Str.slice("import Inspector\n".length)(runner)
        : runner;
      const combined = `${Str.replace(
        "def main : IO Unit",
        "def inspectorMain : IO Unit"
      )(OLEAN_INSPECTOR)}\n${runnerBody}`;
      write(path.join(inspector, "Runner.lean"), combined);
      const sysroot = path.dirname(path.dirname(LEAN));
      const leanc = path.join(path.dirname(LEAN), "leanc");
      const compileEnv = {
        PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
        LEAN_PATH: inspector,
        LEAN_SYSROOT: sysroot,
      };
      const runCompile = (command: string, args: ReadonlyArray<string>) =>
        reusingCompile({
          command,
          args,
          cwd: inspector,
          env: compileEnv,
          extendEnv: false,
          run: Effect.tryPromise(() =>
            exec(command, [...args], {
              cwd: inspector,
              env: compileEnv,
              maxBuffer: 1 << 26,
            })
          ),
        });
      const runnerC = path.join(inspector, "runner.c");
      const runnerBin = path.join(inspector, "runner");
      const compileRunner = Effect.andThen(
        runCompile(LEAN, [
          "-j1",
          "-Dlinter.all=false",
          "-c",
          runnerC,
          path.join(inspector, "Runner.lean"),
        ]),
        runCompile(leanc, [
          "-O0",
          runnerC,
          "-o",
          runnerBin,
          "-lleanshared",
          `-Wl,-rpath,${path.join(sysroot, "lib/lean")}`,
        ])
      );
      const entries = R.toEntries(files);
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
      const partitioned = Arr.map(chunks, (chunk, idx) => {
        const chunkSet = new Set(chunk);
        const owned = Arr.filter(entries, ([name]) =>
          belongsToChunk(name, chunkSet)
        );
        return { chunk, idx, owned };
      });
      const canIsolate =
        chunks.length > 1 &&
        Arr.reduce(partitioned, 0, (sum, p) => sum + p.owned.length) ===
          entries.length;
      const buildJobs = canIsolate
        ? Arr.map(partitioned, ({ chunk, idx, owned }) =>
            Effect.suspend(() => {
              const dir = path.join(root, `chunk-${String(idx)}`);
              for (const [name, text] of owned)
                write(path.join(dir, name), text);
              write(path.join(dir, "cases.txt"), `${Arr.join(chunk, "\n")}\n`);
              write(path.join(dir, "Builder.lean"), builder);
              return Effect.andThen(
                buildFixture({
                  lean: LEAN,
                  cwd: dir,
                  steps: [["Builder.lean"]],
                }),
                Effect.sync(() => {
                  copyTree(dir, cases);
                })
              );
            })
          )
        : [
            Effect.suspend(() => {
              for (const [name, text] of entries)
                write(path.join(cases, name), text);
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
          ];
      yield* Effect.all([compileRunner, ...buildJobs], {
        concurrency: CONCURRENCY + 1,
      });
      const { stdout } = yield* Effect.tryPromise(() =>
        exec(runnerBin, [...names], {
          cwd: cases,
          env: {
            PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
            LEAN_PATH: cases,
            LEAN_SYSROOT: sysroot,
          },
          maxBuffer: 1 << 26,
        })
      );
      return Str.trim(stdout);
    })
  );
