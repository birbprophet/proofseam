import { existsSync } from "node:fs";
import * as path from "node:path";
import { parseArgs } from "node:util";

import type {
  formal,
  parseCliArgs,
  runFormalCli,
} from "@milkenjoyer/formal/cli";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Config from "effect/Config";
import * as E from "effect/Effect";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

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

const decodeFormalCli = S.decodeUnknownSync(
  S.declare(
    (
      value
    ): value is {
      readonly formal: typeof formal;
      readonly parseCliArgs: typeof parseCliArgs;
      readonly runFormalCli: typeof runFormalCli;
    } => Runtime.functions(value)(["formal", "parseCliArgs", "runFormalCli"])
  )
);

const loadFormal = (fromDir?: string) =>
  E.tryPromise({
    try: async () => {
      const { file } = Runtime.resolveRuntime("@milkenjoyer/formal")(
        "@milkenjoyer/formal/cli",
        fromDir
      );
      Runtime.checkFormalSolver(file);
      Runtime.checkFormalSpock({ entry: file });
      const runtime = await Runtime.importResolved({
        file,
        loadNative: () => import("@milkenjoyer/formal/cli"),
      });
      if (
        !Runtime.functions(runtime)(["formal", "parseCliArgs", "runFormalCli"])
      )
        throw Runtime.failure("@milkenjoyer/formal")("invalid cli exports");
      return decodeFormalCli(runtime);
    },
    catch: (cause) => Runtime.failure("@milkenjoyer/formal")(cause),
  });

export const formalWithProver = (...args: Parameters<typeof formal>) =>
  E.flatMap(loadFormal(args[0]), (runtime) =>
    withProver(runtime.formal(...args))
  );

const GPU_MODES = new Map<string, true | "auto" | undefined>([
  ["", undefined],
  ["0", undefined],
  ["false", undefined],
  ["1", true],
  ["true", true],
  ["auto", "auto"],
]);

const USAGE =
  "usage: formal [doctor|plan] [--gpu] [--mutate] [--spec <path> ...] [--changed <path>[,<path>...] ...] [--since <ref>] [--shard <i/n>] [--max-shards <n>]\n";
export const HELP = `${USAGE}
options:
  -h, --help                 show this help and exit
  doctor                     read-only readiness check: load manifests and specs, run no checks
  plan                       compute the formal shard plan without running checks
  --gpu                      try GPU acceleration for Spock checks
  --mutate                   run Spock invariant mutation checks
  --spec <path>              run only the specified tracked .spock spec
  --changed <path>[,...]     scope checks to targets affected by changed paths
  --since <ref>              run every check, but only break suites affected since <ref>
  --shard <i/n>              run shard i of n
  --max-shards <n>           maximum shard count for formal plan
  FORMAL_SINCE=<ref>         same as --since when no --spec or --changed is given
`;

const delegateLock = Semaphore.makeUnsafe(1);

export const delegateFormalCli =
  (run: typeof runFormalCli) => (argv: ReadonlyArray<string>) =>
    delegateLock.withPermit(
      E.uninterruptible(
        E.acquireUseRelease(
          E.sync(() => {
            const code = process.exitCode;
            process.exitCode = undefined;
            return code;
          }),
          () =>
            E.flatMap(
              E.promise(() => run(argv)),
              () => {
                const status = process.exitCode;
                return status === 0 || status === 1 || status === 2
                  ? E.succeed(status)
                  : E.fail(
                      Runtime.failure("@milkenjoyer/formal")(
                        "unknown delegate exit status"
                      )
                    );
              }
            ),
          (code) =>
            E.sync(() => {
              process.exitCode = code;
            })
        )
      )
    );

const refuse = (message: string) => Sh.fail({ code: "usage", message });

export const formalOptions = {
  help: { type: "boolean", short: "h" },
  gpu: { type: "boolean" },
  mutate: { type: "boolean" },
  spec: { type: "string", multiple: true },
  changed: { type: "string", multiple: true },
  since: { type: "string" },
  shard: { type: "string", multiple: true },
  "max-shards": { type: "string" },
} as const;

export const isFormalHelp = (argv: ReadonlyArray<string>): boolean => {
  if (argv[0] === "doctor")
    return A.some(argv, (arg) => arg === "-h" || arg === "--help");
  const parsed = R.try(() =>
    parseArgs({
      args: argv[0] === "plan" ? argv.slice(1) : [...argv],
      options: formalOptions,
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
      process.stdout.write(HELP);
      return 0;
    }
    const runtime = yield* loadFormal(cwd);
    const parsed = runtime.parseCliArgs(argv);
    if (parsed._tag === "Usage") {
      process.stderr.write(USAGE);
      return 2;
    }
    if (parsed._tag === "Doctor")
      return yield* delegateFormalCli(runtime.runFormalCli)(argv);
    if (parsed._tag !== "Ok")
      return yield* Runtime.failure("@milkenjoyer/formal")(
        "unexpected parser result"
      );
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
