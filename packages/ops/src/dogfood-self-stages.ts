import { spawnSync } from "node:child_process";
import {
  copyFileSync,
  cpSync,
  readdirSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import {
  mintAntiTheaterReceipt,
  readArtifactDigest,
} from "@proofseam/core/verifier/anti-theater-mint";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Option from "effect/Option";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { DRIVER_CACHE } from "../../cli/src/cli-shared.ts";
import { attributeMint, MINT_BINDINGS } from "../../cli/src/mint-binding.ts";
import * as Lake from "./dogfood-lake.ts";
import * as Statements from "./dogfood-statements.ts";

export const ROOT = realpathSync(
  fileURLToPath(new URL("../../../", import.meta.url))
);

const PROFILE_ROOTS = [
  "packages/core/src",
  "packages/cli/src",
  "rust/proofseam-core/src",
  "rust/proofseam-kcheck/src",
  "rust/proofseam-kcheck-core/src",
] as const;

export const KERNEL_CLEAN = [
  "proofseam.anchor",
  "proofseam.antitheater",
  "proofseam.arith",
  "proofseam.binding",
  "proofseam.bindingcomp",
  "proofseam.cegis",
  "proofseam.cligate",
  "proofseam.compare",
  "proofseam.controlmatrix",
  "proofseam.ir",
  "proofseam.kcheck.arena",
  "proofseam.kcheck.arena.codec",
  "proofseam.kcheck.arena.dualarena",
  "proofseam.kcheck.arena.exportdag",
  "proofseam.kcheck.arena.limbarith",
  "proofseam.kcheck.arena.limbs",
  "proofseam.kcheck.arena.soundness",
  "proofseam.kcheck.arena.trace",
  "proofseam.kcheck.conformance",
  "proofseam.kcheck.conformance.rules",
  "proofseam.kcheck.conformance.vectors",
  "proofseam.kcheck.defeq",
  "proofseam.kcheck.inductive",
  "proofseam.kcheck.jsoncodec",
  "proofseam.kcheck.jsoncodec.row",
  "proofseam.kcheck.jsoncodec.string",
  "proofseam.kcheck.jsoncodec.tokens",
  "proofseam.kcheck.level",
  "proofseam.kcheck.policy",
  "proofseam.kcheck.session",
  "proofseam.kcheck.session.codec",
  "proofseam.kcheck.session.defeq",
  "proofseam.kcheck.session.events",
  "proofseam.kcheck.session.invariant",
  "proofseam.kcheck.session.sharedcache",
  "proofseam.kcheck.session.soundness",
  "proofseam.kcheck.session.typing",
  "proofseam.kcheck.session.whnf",
  "proofseam.kcheck.subst",
  "proofseam.kcheck.whnf",
  "proofseam.kcheck.whnfconformance",
  "proofseam.kcheck.whnfconformance.cases",
  "proofseam.kcheck.whnfconformance.codec",
  "proofseam.kcheck.whnfconformance.model",
  "proofseam.kcheck.whnfconformance.soundness",
  "proofseam.merkle",
  "proofseam.morphism",
  "proofseam.quorum",
  "proofseam.quorumkcheck",
  "proofseam.replay",
  "proofseam.rustemit",
  "proofseam.scope",
  "proofseam.sdf",
  "proofseam.specaudit",
  "proofseam.strengthening",
  "proofseam.transcript",
  "proofseam.tsconformance",
  "proofseam.vacuitygate",
  "proofseam.verdictlattice",
  "proofseam.witnesssound",
  "proofseam.zygotepool",
] as const;

export const KERNEL_SLOWEST: ReadonlyArray<string> = [
  "proofseam.tsconformance",
  "proofseam.kcheck.conformance",
  "proofseam.kcheck.session",
  "proofseam.kcheck.whnfconformance",
  "proofseam.kcheck.arena",
  "proofseam.kcheck.jsoncodec",
] satisfies ReadonlyArray<(typeof KERNEL_CLEAN)[number]>;

export const KERNEL_GAPS: ReadonlyMap<string, string> = new Map();
const LEAN_MODULE_NAME = /^proofseam(?:\.[a-z0-9_]+)+$/u;

export interface DogfoodArgs {
  readonly modules: ReadonlyArray<string> | undefined;
  readonly skipExtras: boolean;
}

export class DogfoodOptions extends Context.Service<
  DogfoodOptions,
  DogfoodArgs
>()("@proofseam/ops/dogfood-self-stages/DogfoodOptions") {}

export const parseDogfoodArgs = (
  args: ReadonlyArray<string>
): Result.Result<DogfoodArgs, string> => {
  let modules: ReadonlyArray<string> | undefined;
  let skipExtras = false;
  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--skip-extras") {
      skipExtras = true;
      continue;
    }
    if (arg === "--modules") {
      if (modules !== undefined) return Result.fail("duplicate --modules flag");
      const raw = args[i + 1];
      i += 1;
      if (raw === undefined || raw === "")
        return Result.fail("--modules requires a non-empty comma list");
      const list = Str.split(",")(raw);
      if (
        new Set(list).size !== list.length ||
        Arr.some(list, (m) => !LEAN_MODULE_NAME.test(m))
      )
        return Result.fail(`invalid --modules value: ${raw}`);
      modules = list;
      continue;
    }
    return Result.fail(`unknown dogfood flag: ${arg}`);
  }
  return Result.succeed({ modules, skipExtras });
};

export class DogfoodError extends Schema.TaggedError<
  DogfoodError,
  { readonly brand: unique symbol }
>()("DogfoodError", {
  message: Schema.String,
  cause: Schema.optionalKey(Schema.Unknown),
}) {}

const decodeUtf8 = (bytes: Uint8Array): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);
const readUtf8 = (filePath: string): string =>
  decodeUtf8(readFileSync(filePath));

const fail = (message: string) => Effect.fail(DogfoodError.make({ message }));
const ensure = (ok: boolean, message: string) =>
  ok ? Effect.void : fail(message);

export const tempDir = Effect.flatMap(FileSystem.FileSystem, (fs) =>
  Effect.map(
    fs.makeTempDirectoryScoped({ prefix: "proofseam-dogfood-" }),
    (dir) => realpathSync(dir)
  )
);

const leanModules = (dir: string): Array<string> =>
  Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) return leanModules(full);
    if (!entry.isFile() || !Str.endsWith(".lean")(entry.name)) return [];
    return [
      Str.replaceAll(
        "/",
        "."
      )(Str.slice(0, -5)(relative(join(ROOT, "lean"), full))),
    ];
  });

const closureBytes = (moduleName: string): number => {
  const seen = new Set<string>();
  const visit = (name: string): number => {
    if (seen.has(name)) return 0;
    seen.add(name);
    const source = readUtf8(
      join(ROOT, "lean", `${Str.replaceAll(".", "/")(name)}.lean`)
    );
    return Arr.reduce(
      Arr.fromIterable(Str.matchAll(source, /^import (proofseam\.\S+)$/gmu)),
      source.length,
      (total, match) => total + visit(match[1] ?? "")
    );
  };
  return visit(moduleName);
};

const leanBinaryDigest = () => {
  const r = spawnSync("lean", ["--print-prefix"], {
    cwd: join(ROOT, "lean"),
  });
  if (r.status !== 0) return undefined;
  return C.sha256Digest(
    readFileSync(join(Str.trim(decodeUtf8(r.stdout)), "bin", "lean"))
  );
};

const ProfileScan = Schema.Struct({
  diagnostics: Schema.Array(C.OutsideProfileDiagnostic),
});
export const Receipts = Schema.Array(C.VerificationReceipt);
const encodeReceipt = Schema.encodeEffect(
  Schema.fromJsonString(C.VerificationReceipt)
);

const cli = (args: ReadonlyArray<string>) =>
  runCli(args).pipe(
    Effect.mapError((e) =>
      DogfoodError.make({
        message: `proofseam ${Arr.join(args, " ")}: ${e.message}`,
        cause: e,
      })
    )
  );

const orFail = <A>(result: Result.Result<A, string>) =>
  Result.isFailure(result)
    ? fail(result.failure)
    : Effect.succeed(result.success);

export const profileStage = Effect.gen(function* () {
  const scans = yield* Effect.forEach(
    PROFILE_ROOTS,
    (target) =>
      Effect.gen(function* () {
        const r = yield* cli(["profile", join(ROOT, target), "--json"]);
        yield* ensure(
          r.exitCode === 0,
          `profile ${target} exited ${r.exitCode}`
        );
        const scan = yield* Schema.decodeEffect(
          Schema.fromJsonString(ProfileScan)
        )(r.output);
        return scan.diagnostics;
      }),
    { concurrency: 4 }
  );
  const all = Arr.flatten(scans);
  const unparsed = Arr.filter(all, (d) =>
    Str.endsWith(".syntax")(d.profileRow)
  );
  yield* ensure(
    unparsed.length === 0,
    `profile parse failures: ${Arr.join(
      Arr.map(unparsed, (d) => `${d.file}:${d.line}`),
      ", "
    )}`
  );
  return Arr.map(all, (d) => ({ ...d, file: relative(ROOT, d.file) }));
});

const runCommand = ({
  command,
  args,
  cwd,
}: {
  readonly command: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
}) =>
  Effect.gen(function* () {
    const spawner = yield* ChildProcessSpawner.ChildProcessSpawner;
    const child = yield* spawner.spawn(
      ChildProcess.make(command, [...args], {
        cwd,
        extendEnv: true,
        stdin: "ignore",
        stderr: "inherit",
      })
    );
    const [stdout, exitCode] = yield* Effect.all(
      [child.stdout.pipe(Stream.decodeText, Stream.mkString), child.exitCode],
      { concurrency: 2 }
    );
    return { stdout, exitCode: Number(exitCode) };
  }).pipe(
    Effect.scoped,
    Effect.catchTag("PlatformError", (cause) =>
      Effect.fail(DogfoodError.make({ message: cause.message, cause }))
    )
  );

const measureMints = (receipt: C.VerificationReceipt) =>
  Effect.forEach(
    Arr.filter(MINT_BINDINGS, (b) => b.moduleName === receipt.moduleName),
    (binding) =>
      Effect.gen(function* () {
        const { moduleName } = binding;
        const specHash = yield* Schema.decodeEffect(C.Sha256Digest)(
          receipt.specHash
        );
        const [elapsed, result] = yield* mintAntiTheaterReceipt({
          ...binding,
          projectDir: join(ROOT, "lean"),
          specHash,
          artifactPath: join(ROOT, binding.artifactPath),
          timeoutMs: 300_000,
          driverCache: DRIVER_CACHE,
        }).pipe(
          Effect.mapError((e) =>
            DogfoodError.make({
              message: `${moduleName}: ${e.message}`,
              cause: e,
            })
          ),
          Effect.timed
        );
        process.stderr.write(
          `dogfood: minted ${moduleName} in ${Duration.toSeconds(elapsed).toFixed(1)}s\n`
        );
        return { binding, result };
      }),
    { concurrency: 2 }
  );

type MeasuredMint = Effect.Success<ReturnType<typeof measureMints>>[number];

export const statementStage = Effect.gen(function* () {
  const before = yield* Config.option(Config.String("BASE"));
  return yield* Statements.checkLeanStatementImmutability({
    root: ROOT,
    before: Option.getOrUndefined(Option.filter(before, Str.isNonEmpty)),
  }).pipe(Effect.mapError((message) => DogfoodError.make({ message })));
});

const prepareLakeFiles = (root: string) =>
  Effect.gen(function* () {
    yield* orFail(
      Lake.requirePatterns(
        readUtf8(join(ROOT, Lake.LAKE_FIXTURE, Lake.PATTERNS_FILE))
      )
    );
    for (const variant of Lake.LAKE_VARIANT_NAMES) {
      const dir = join(root, variant);
      cpSync(join(ROOT, Lake.LAKE_FIXTURE), dir, { recursive: true });
      for (const part of ["app", "upstream"])
        copyFileSync(
          join(ROOT, "lean/lean-toolchain"),
          join(dir, part, "lean-toolchain")
        );
      const edits: ReadonlyArray<Lake.LakeEdit> = Lake.LAKE_VARIANTS[variant];
      for (const edit of edits) {
        const file = join(dir, edit.file);
        const edited = yield* orFail(
          Lake.applyLakeEdit({ ...edit, source: readUtf8(file) })
        );
        yield* writeFileAtomic(file, edited);
      }
    }
  });

const buildLakeVariants = (root: string) =>
  Effect.forEach(
    ["exact", "swapped"],
    (variant) =>
      Effect.flatMap(
        runCommand({
          command: "lake",
          args: ["build", "--wfail"],
          cwd: join(root, variant, "app"),
        }),
        ({ exitCode, stdout }) =>
          ensure(
            exitCode === 0,
            `Lake fixture ${variant} did not build:\n${stdout}`
          )
      ),
    { concurrency: 2, discard: true }
  );

export const lakeStage = Effect.gen(function* () {
  const opts = yield* DogfoodOptions;
  if (opts.skipExtras) return;
  const root = yield* tempDir;
  yield* prepareLakeFiles(root);
  const verify = (
    variant: string,
    moduleName: string,
    flags: ReadonlyArray<string>
  ) =>
    cli([
      "verify",
      moduleName,
      "--cwd",
      join(root, variant),
      "--project",
      "app",
      "--json",
      ...flags,
    ]);
  const external = (variant: string, dep: string) =>
    verify(variant, "fixture", [
      "--lean-path",
      Lake.UPSTREAM_LIB,
      "--lean-dep",
      dep,
    ]);
  const pin = `upstream=${Lake.UPSTREAM_PIN}`;
  const baseline = (moduleName: string) =>
    Effect.gen(function* () {
      const files = {
        receipt: join(root, `${moduleName}.receipt.json`),
        statements: join(root, `${moduleName}.statements.json`),
      };
      const [receipt, statements] = yield* Effect.all(
        [
          verify("exact", moduleName, []),
          verify("exact", moduleName, ["--show"]),
        ],
        { concurrency: 2 }
      );
      yield* ensure(
        receipt.exitCode === 0 && statements.exitCode === 0,
        `Lake fixture base ${moduleName}: ${receipt.output}${statements.output}`
      );
      const [base] = yield* Schema.decodeEffect(
        Schema.fromJsonString(Receipts)
      )(receipt.output);
      if (base === undefined)
        return yield* fail(`Lake fixture base ${moduleName}: empty receipts`);
      const baseJson = yield* encodeReceipt(base);
      yield* writeFileAtomic(files.receipt, baseJson);
      yield* writeFileAtomic(files.statements, statements.output);
      return (variant: string) =>
        verify(variant, moduleName, [
          "--base-receipt",
          files.receipt,
          "--base-statements",
          files.statements,
        ]);
    });
  const judge = <R>(
    name: Lake.LakeCase,
    run: Effect.Effect<Lake.LakeOutcome, DogfoodError, R>
  ) =>
    Effect.flatMap(run, (outcome) =>
      orFail(Lake.judgeLakeCase({ ...outcome, name }))
    );
  const externalCases = Effect.andThen(
    buildLakeVariants(root),
    Effect.all(
      [
        judge("pinned", external("exact", pin)),
        judge("unpinned", external("exact", "upstream")),
        judge("swapped", external("swapped", pin)),
      ],
      { concurrency: 3, discard: true }
    )
  );
  const modelCases = Effect.flatMap(baseline("fixture.model"), (model) =>
    Effect.all(
      [
        judge("drifted", model("drifted")),
        judge("extended", model("extended")),
      ],
      {
        concurrency: 2,
        discard: true,
      }
    )
  );
  const patternCases = Effect.flatMap(
    baseline("fixture.patterns"),
    (patterns) =>
      Effect.all(
        [
          judge("weakened", patterns("weakened")),
          judge("dropped", patterns("dropped")),
          judge("unbounded", patterns("unbounded")),
        ],
        { concurrency: 3, discard: true }
      )
  );
  yield* Effect.all([externalCases, modelCases, patternCases], {
    concurrency: 3,
    discard: true,
  });
}).pipe(Effect.scoped);

const attributeMints =
  (measured: ReadonlyArray<MeasuredMint>) =>
  (kernel: ReadonlyArray<C.VerificationReceipt>) =>
    Effect.gen(function* () {
      const verified = new Set(Arr.map(kernel, (r) => r.moduleName));
      const bindings = Arr.filter(MINT_BINDINGS, (b) =>
        verified.has(b.moduleName)
      );
      return yield* Effect.forEach(
        bindings,
        (binding) =>
          Effect.gen(function* () {
            const { moduleName } = binding;
            const minted = Arr.findFirst(
              measured,
              (m) => m.binding === binding
            );
            if (Option.isNone(minted))
              return yield* fail(
                `${moduleName}: no kernel receipt to mint against`
              );
            const { result } = minted.value;
            yield* ensure(
              result.verdict.accepted,
              `${moduleName}: anti-theater refused ${Arr.join(
                Arr.map(
                  result.verdict.refusals,
                  (r) => `${r.check} (${r.reason})`
                ),
                ", "
              )}`
            );
            const attributed = attributeMint({
              binding,
              artifactDigest: readArtifactDigest(
                join(ROOT, binding.artifactPath)
              ),
              kernel,
              minted: result.minted,
            });
            if (Result.isFailure(attributed))
              return yield* fail(attributed.failure);
            return {
              minted: attributed.success,
              ungated: Arr.filter(result.emitters, (e) => e !== binding.target),
            };
          }),
        { concurrency: 1 }
      );
    });

export const dogfoodStageOps = {
  attributeMints,
  cli,
  closureBytes,
  ensure,
  fail,
  leanBinaryDigest,
  leanModules,
  measureMints,
  runCommand,
};
