import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Str from "effect/String";

import { reusingCompiles } from "../lean-services.fake.ts";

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

export const CWD = "<cwd>";
export const TOOLS = ["lean", "leanc"] as const;
export type Tool = (typeof TOOLS)[number];
export const WHOLE = 1_700_000_000;
export const HOUR = 60 * 60;

export interface Compile {
  readonly source: string;
  readonly flag: string;
  readonly flavour: string;
  readonly guard: string;
  readonly variable: string;
  readonly search: string;
  readonly extendEnv: boolean;
  readonly scratch: "none" | "empty" | "filled" | "directory";
}

export const FIRST: Compile = {
  source: "first",
  flag: "-j1",
  flavour: "plain",
  guard: "MemoryMax=1",
  variable: "ZONE",
  search: CWD,
  extendEnv: false,
  scratch: "none",
};

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

export const withLab = <A, E, R>(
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
          fs.existsSync(log) ? Str.split("\n")(readUtf8(log)).length - 1 : 0,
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
                ? Str.replaceAll(cwd, CWD)(readUtf8(output))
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

const touch = (root: string, file: string) => {
  fs.appendFileSync(path.join(root, file), "\n");
};

export const storedFiles = (store: string) =>
  Arr.map(fs.readdirSync(store), (name) => path.join(store, name));

const editInPlace = (file: string, from: string, to: string) => {
  const before = fs.statSync(file, { bigint: true });
  const source = readUtf8(file);
  fs.writeFileSync(file, Str.replace(from, to)(source));
  fs.utimesSync(file, WHOLE, WHOLE);
  const after = fs.statSync(file, { bigint: true });
  assert.deepStrictEqual(
    [after.ino, after.size, after.mtimeNs],
    [before.ino, before.size, before.mtimeNs]
  );
};

const backdate = (file: string, seconds: number) => {
  const past = fs.statSync(file).mtimeMs / 1000 - seconds;
  fs.utimesSync(file, past, past);
};

export const leanServicesOps = { touch, editInPlace, backdate };
