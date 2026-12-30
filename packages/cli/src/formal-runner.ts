import { existsSync } from "node:fs";
import * as path from "node:path";
import { parseArgs } from "node:util";

import type { formal, runFormalCli } from "@milkenjoyer/formal/cli";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Config from "effect/Config";
import * as E from "effect/Effect";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as R from "effect/Result";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

const DIST_PROVER = path.join("dist", "prover.ts");

export const resolveProverEntry = (entry: string): string => {
  if (!T.endsWith(`${path.sep}${DIST_PROVER}`)(entry) || existsSync(entry))
    return entry;
  const source = path.join(
    path.dirname(path.dirname(entry)),
    "src",
    "formal",
    "prover.ts"
  );
  return existsSync(source) ? source : entry;
};

export const withProver = <X, Err, Env>(effect: E.Effect<X, Err, Env>) =>
  E.flatMap(ChildProcessSpawner.ChildProcessSpawner, (spawner) =>
    E.provideService(
      effect,
      ChildProcessSpawner.ChildProcessSpawner,
      ChildProcessSpawner.make((command) =>
        spawner.spawn(
          command._tag === "StandardCommand" && command.command === "bun"
            ? ChildProcess.make(
                command.command,
                A.map(command.args, (arg) =>
                  typeof arg === "string" ? resolveProverEntry(arg) : arg
                ),
                command.options
              )
            : command
        )
      )
    )
  );

const loadFormal = E.tryPromise({
  try: () => import("@milkenjoyer/formal/cli"),
  catch: (cause) =>
    Sh.fail({
      code: "io",
      message: `@milkenjoyer/formal 0.22.0 unavailable (npm install @milkenjoyer/formal@0.22.0): ${Sh.causeMsg(cause)}`,
    }),
});

export const formalWithProver = (...args: Parameters<typeof formal>) =>
  E.flatMap(loadFormal, (runtime) => withProver(runtime.formal(...args)));

const GPU_MODES = new Map<string, true | "auto" | undefined>([
  ["", undefined],
  ["0", undefined],
  ["false", undefined],
  ["1", true],
  ["true", true],
  ["auto", "auto"],
]);

const delegateFormalCli = (
  run: typeof runFormalCli,
  argv: ReadonlyArray<string>
) =>
  E.acquireUseRelease(
    E.sync(() => {
      const code = process.exitCode;
      process.exitCode = 0;
      return code;
    }),
    () =>
      E.map(
        E.promise(() => run(argv)),
        () => Number(process.exitCode)
      ),
    (code) =>
      E.sync(() => {
        process.exitCode = code;
      })
  );

const refuse = (message: string) => Sh.fail({ code: "usage", message });

export const isFormalHelp = (argv: ReadonlyArray<string>): boolean => {
  if (argv[0] === "doctor")
    return A.some(argv, (arg) => arg === "-h" || arg === "--help");
  const parsed = R.try(() =>
    parseArgs({
      args: [...argv],
      options: {
        help: { type: "boolean", short: "h" },
        gpu: { type: "boolean" },
        mutate: { type: "boolean" },
        spec: { type: "string", multiple: true },
        changed: { type: "string", multiple: true },
        since: { type: "string" },
        shard: { type: "string", multiple: true },
      },
      strict: true,
      allowPositionals: false,
    })
  );
  return R.isSuccess(parsed) && parsed.success.values.help === true;
};

export const runFormalCommand = ({
  argv,
  cwd,
}: {
  readonly argv: ReadonlyArray<string>;
  readonly cwd: string;
}): E.Effect<number, never, Sh.CliServices> =>
  E.gen(function* () {
    if (isFormalHelp(argv)) {
      process.stdout.write(
        "usage: formal [doctor] [-h] [--gpu] [--mutate] [--spec <p>] [--changed <p>] [--since <ref>] [--shard <i/n>]\n"
      );
      return 0;
    }
    const runtime = yield* loadFormal;
    const parsed = runtime.parseCliArgs(argv);
    if (parsed._tag !== "Ok")
      return yield* delegateFormalCli(runtime.runFormalCli, argv);
    const configured = yield* Config.String("FORMAL_SPOCK_GPU").pipe(
      Config.withDefault("")
    );
    if (parsed.gpu === undefined && !GPU_MODES.has(configured))
      return yield* refuse(
        `invalid FORMAL_SPOCK_GPU "${configured}"; expected true, false, 1, 0, or auto`
      );
    const gpu = parsed.gpu ?? GPU_MODES.get(configured);
    const targeted = parsed.specs.length + parsed.changed.length > 0;
    const fallback = yield* Config.String("FORMAL_SINCE").pipe(
      Config.withDefault("")
    );
    const since =
      parsed.since ?? (targeted || fallback === "" ? undefined : fallback);
    const git = yield* ChildProcess.make(
      "git",
      ["rev-parse", "--show-toplevel"],
      { cwd }
    );
    const [root, status] = yield* E.all(
      [git.stdout.pipe(Stream.decodeText, Stream.mkString), git.exitCode],
      { concurrency: "unbounded" }
    );
    if (status !== 0)
      return yield* refuse("run formal inside a git repository");
    return yield* withProver(
      runtime.formal(T.trim(root), {
        ...(gpu === undefined ? {} : { gpu }),
        ...(parsed.mutate === true ? { mutate: true } : {}),
        ...(since === undefined ? {} : { since }),
        ...(parsed.shard === undefined ? {} : { shard: parsed.shard }),
        specs: parsed.specs,
        changed: parsed.changed,
      })
    );
  }).pipe(
    E.scoped,
    E.catchCause((cause) =>
      E.sync(() => {
        const message = T.replace(
          /\s+/gu,
          " "
        )(Sh.causeMsg(Cause.squash(cause)));
        process.stderr.write(`formal: ${T.trim(message)}\n`);
        return 1;
      })
    )
  );
