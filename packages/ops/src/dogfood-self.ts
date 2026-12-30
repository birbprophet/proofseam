import { spawnSync } from "node:child_process";
import {
  appendFileSync,
  copyFileSync,
  cpSync,
  lstatSync,
  readdirSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import { mintAntiTheaterReceipt } from "@proofseam/core/verifier/anti-theater-mint";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as FileSystem from "effect/FileSystem";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { loadConfig } from "../../cli/src/cli-check.ts";
import { DRIVER_CACHE, VerifyStepLimit } from "../../cli/src/cli-shared.ts";
import { attributeMint, MINT_BINDINGS } from "../../cli/src/mint-binding.ts";
import { parseSourceSync } from "../../core/src/witness/js-parse.ts";
import { nondeterminismOffsets } from "../../core/src/witness/nondeterminism.ts";
import * as Lake from "./dogfood-lake.ts";
import { attributeReceipt, axiomsOf } from "./dogfood-receipt.ts";
import * as Seal from "./dogfood-seal.ts";
import * as Statements from "./dogfood-statements.ts";
import { baseFile, git } from "./merge-base.ts";
import { enforceLock } from "./workflow-lock.ts";
import { LOCK_PATH } from "./workflow-observer.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));
const PROFILE_ROOTS = [
  "packages/core/src",
  "packages/cli/src",
  "rust/proofseam-core/src",
  "rust/proofseam-kcheck/src",
  "rust/proofseam-kcheck-core/src",
] as const;
const KERNEL_CLEAN = [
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
  "proofseam.kcheck.conformance",
  "proofseam.kcheck.defeq",
  "proofseam.kcheck.inductive",
  "proofseam.kcheck.jsoncodec",
  "proofseam.kcheck.level",
  "proofseam.kcheck.policy",
  "proofseam.kcheck.session",
  "proofseam.kcheck.subst",
  "proofseam.kcheck.whnf",
  "proofseam.kcheck.whnfconformance",
  "proofseam.merkle",
  "proofseam.morphism",
  "proofseam.quorum",
  "proofseam.quorumkcheck",
  "proofseam.ratchet",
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
const KERNEL_SLOWEST: ReadonlyArray<string> = [
  "proofseam.tsconformance",
  "proofseam.kcheck.conformance",
  "proofseam.kcheck.session",
  "proofseam.kcheck.whnfconformance",
  "proofseam.kcheck.arena",
  "proofseam.kcheck.jsoncodec",
] satisfies ReadonlyArray<(typeof KERNEL_CLEAN)[number]>;
const KERNEL_STEP_LIMIT_MS = 180_000;
const KERNEL_GAPS: ReadonlyMap<string, string> = new Map();
const LEAN_MODULE_NAME = /^proofseam(?:\.[a-z0-9_]+)+$/u;

export interface DogfoodArgs {
  readonly modules: ReadonlyArray<string> | undefined;
  readonly skipExtras: boolean;
  readonly updateStatements: boolean;
}

class DogfoodOptions extends Context.Service<DogfoodOptions, DogfoodArgs>()(
  "@proofseam/ops/dogfood-self/DogfoodOptions"
) {}

export const parseDogfoodArgs = (
  args: ReadonlyArray<string>
): Result.Result<DogfoodArgs, string> => {
  let modules: ReadonlyArray<string> | undefined;
  let skipExtras = false;
  let updateStatements = false;
  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--update-statements") {
      updateStatements = true;
      continue;
    }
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
  if (updateStatements && (modules !== undefined || skipExtras))
    return Result.fail(
      "--update-statements cannot be combined with scoping flags"
    );
  return Result.succeed({ modules, skipExtras, updateStatements });
};

class DogfoodError extends Schema.TaggedError<
  DogfoodError,
  { readonly brand: unique symbol }
>()("DogfoodError", {
  message: Schema.String,
  cause: Schema.optionalKey(Schema.Unknown),
}) {}

const fail = (message: string) => Effect.fail(DogfoodError.make({ message }));
const ensure = (ok: boolean, message: string) =>
  ok ? Effect.void : fail(message);

const tempDir = Effect.flatMap(FileSystem.FileSystem, (fs) =>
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
    const source = readFileSync(
      join(ROOT, "lean", `${Str.replaceAll(".", "/")(name)}.lean`),
      "utf8"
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
    encoding: "utf8",
  });
  if (r.status !== 0) return undefined;
  return C.sha256Digest(readFileSync(join(Str.trim(r.stdout), "bin", "lean")));
};

const ProfileScan = Schema.Struct({
  diagnostics: Schema.Array(C.OutsideProfileDiagnostic),
});
const Receipts = Schema.Array(C.VerificationReceipt);
const encodeJson = Schema.encodeEffect(Schema.fromJsonString(Schema.Unknown));
const encodeBaseline = Schema.encodeEffect(
  Schema.fromJsonString(Statements.StatementBaseline, { space: 2 })
);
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

const profileStage = Effect.gen(function* () {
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

const seamScan = (root: string, args: ReadonlyArray<string>) =>
  runCommand({
    command: "bun",
    args: [
      join(ROOT, "packages/cli/src/witness-cli.ts"),
      "analyze",
      "--cwd",
      root,
      ...args,
    ],
    cwd: root,
  });

const seamControl = (root: string, risky: string) =>
  Effect.gen(function* () {
    const source = readFileSync(join(root, risky), "utf8");
    const parsed = parseSourceSync({ filename: risky, source });
    const offsets = nondeterminismOffsets(parsed.program);
    yield* ensure(
      parsed.errors.length === 0 &&
        offsets.length === 1 &&
        Str.startsWith(source, "Date.now()", offsets[0]),
      "quickstart must contain exactly one Date.now() source"
    );
    const control = yield* seamScan(root, ["--include", risky, "--json"]);
    const { scannedFiles, findings } = yield* Schema.decodeEffect(
      Schema.fromJsonString(W.AnalysisReport)
    )(control.stdout);
    yield* ensure(
      control.exitCode === 2 &&
        scannedFiles === 1 &&
        findings.length === 1 &&
        findings[0]?.file === risky &&
        findings[0].code === "PROOFSEAM_NONDETERMINISM",
      `quickstart seam control failed:\n${control.stdout}`
    );
  });

export const seamStage = (root: string) =>
  Effect.gen(function* () {
    const loaded = yield* loadConfig(root, undefined).pipe(
      Effect.mapError((e) =>
        DogfoodError.make({ message: e.message, cause: e })
      )
    );
    if (loaded === undefined) return yield* fail("proofseam.json missing");
    const baseline = "proofseam-baseline.json";
    const witness = loaded.config.witness;
    yield* ensure(
      witness?.baseline === undefined &&
        lstatSync(join(root, baseline), { throwIfNoEntry: false }) ===
          undefined &&
        !Arr.some(
          readdirSync(root),
          (name) => Str.toLowerCase(name) === baseline
        ),
      "repository seam scan must remain baseline-free"
    );
    const risky = "examples/quickstart/src/risky.ts";
    const exclude = witness?.exclude;
    if (
      witness?.include !== undefined ||
      exclude?.length !== 1 ||
      exclude[0] !== risky
    )
      return yield* fail(`repository seam scan must exclude only ${risky}`);
    yield* seamControl(root, risky);
    const { exitCode, stdout } = yield* seamScan(root, [
      "--exclude",
      exclude[0],
    ]);
    const output = Str.trimEnd(stdout);
    yield* ensure(exitCode === 0, `seam scan regressed:\n${output}`);
    yield* ensure(output !== "", "seam scan reported nothing");
    return { mode: loaded.config.mode, output };
  });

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

const kernelStage = (
  gitSha: C.GitSha,
  gitDirty: boolean,
  lean: C.Sha256Digest | undefined,
  secret: string
) =>
  Effect.gen(function* () {
    const opts = yield* DogfoodOptions;
    const found = Arr.sort(
      leanModules(join(ROOT, "lean", "proofseam")),
      Order.String
    );
    const classified = [...KERNEL_CLEAN, ...KERNEL_GAPS.keys()];
    const drift = [
      ...Arr.filter(found, (m) => !Arr.contains(classified, m)),
      ...Arr.filter(classified, (m) => !Arr.contains(found, m)),
    ];
    yield* ensure(
      drift.length === 0,
      `Lean modules not matching the kernel classification: ${Arr.join(drift, ", ")}`
    );
    const unknown =
      opts.modules === undefined
        ? []
        : Arr.filter(opts.modules, (m) => !Arr.contains(KERNEL_CLEAN, m));
    yield* ensure(
      unknown.length === 0,
      `Unknown Lean modules requested: ${Arr.join(unknown, ", ")}`
    );
    const targets =
      opts.modules === undefined
        ? [...KERNEL_CLEAN]
        : Arr.filter(KERNEL_CLEAN, (m) => Arr.contains(opts.modules ?? [], m));
    const verified = yield* Effect.forEach(
      Arr.sort(
        targets,
        Order.combine(
          Order.mapInput(Order.flip(Order.Boolean), (name: string) =>
            KERNEL_SLOWEST.includes(name)
          ),
          Order.mapInput(Order.flip(Order.Number), closureBytes)
        )
      ),
      (moduleName) =>
        Effect.gen(function* () {
          const cliFlags = ["verify", moduleName, "--json"];
          const [elapsed, r] = yield* cli(cliFlags).pipe(
            Effect.provideService(VerifyStepLimit, KERNEL_STEP_LIMIT_MS),
            Effect.timed
          );
          process.stderr.write(
            `dogfood: verified ${moduleName} in ${Duration.toSeconds(elapsed).toFixed(1)}s with exit ${String(r.exitCode)}\n`
          );
          yield* ensure(r.exitCode === 0, `${moduleName}: ${r.output}`);
          const decoded = yield* Schema.decodeEffect(
            Schema.fromJsonString(Receipts)
          )(r.output);
          const attributed = attributeReceipt({
            moduleName,
            receipts: decoded,
          });
          if (Result.isFailure(attributed))
            return yield* fail(attributed.failure);
          const receipt = attributed.success;
          const unitDigest = yield* Schema.decodeEffect(C.Sha256Digest)(
            receipt.specHash
          );
          const derived = Seal.sealDerived({
            receipt,
            secret,
            patch: {
              provenance: {
                gitSha,
                gitDirty,
                cliFlags,
                unitDigest,
                toolBinaryDigests: lean === undefined ? {} : { lean },
              },
            },
          });
          if (Result.isFailure(derived))
            return yield* fail(`${moduleName}: ${derived.failure}`);
          return {
            receipt: derived.success,
            mints: yield* measureMints(derived.success),
          };
        }),
      { concurrency: 4 }
    );
    const dir = yield* tempDir;
    const receipts = yield* Seal.roundTripReceipts({
      receipts: Arr.sortWith(
        Arr.map(verified, ({ receipt }) => receipt),
        (r) => r.moduleName,
        Order.String
      ),
      secret,
      dir,
    }).pipe(
      Effect.mapError((message) =>
        DogfoodError.make({ message, cause: message })
      )
    );
    return { receipts, measured: Arr.flatMap(verified, ({ mints }) => mints) };
  }).pipe(Effect.scoped);

const measureStatements = (modules: ReadonlyArray<string>) =>
  Effect.forEach(
    modules,
    (moduleName) =>
      Effect.gen(function* () {
        const r = yield* cli(["verify", moduleName, "--show", "--json"]);
        yield* ensure(r.exitCode === 0, `${moduleName}: ${r.output}`);
        return yield* Schema.decodeEffect(
          Schema.fromJsonString(V.StatementInspectReport)
        )(r.output);
      }),
    { concurrency: 4 }
  );

const trustedBaseline = Effect.gen(function* () {
  const baseResult = yield* baseFile({
    root: ROOT,
    file: Statements.STATEMENT_BASELINE_PATH,
  });
  const raw = yield* orFail(baseResult);
  return raw === undefined
    ? undefined
    : yield* orFail(Statements.decodeStatementBaseline(raw));
});

const subsetBaseline = (
  baseline: Statements.StatementBaseline,
  allowed: ReadonlySet<string>
): Statements.StatementBaseline | undefined => {
  const modules: Record<
    string,
    Statements.StatementBaseline["modules"][string]
  > = {};
  for (const [name, entry] of Rec.toEntries(baseline.modules))
    if (allowed.has(name)) modules[name] = entry;
  return Rec.keys(modules).length === 0 ? undefined : { ...baseline, modules };
};

const externalTheoremNames = (
  baseline: Statements.StatementBaseline,
  allowed: ReadonlySet<string>
): ReadonlySet<string> => {
  const names = new Set<string>();
  for (const [moduleName, entry] of Rec.toEntries(baseline.modules)) {
    if (allowed.has(moduleName)) continue;
    for (const theorem of Rec.keys(entry.theorems)) names.add(theorem);
  }
  return names;
};

const scopeHeadReceipts = (
  head: ReadonlyArray<C.VerificationReceipt>,
  external: ReadonlySet<string>,
  secret: string
) =>
  Effect.forEach(
    head,
    (receipt) =>
      Effect.gen(function* () {
        const claims = Arr.filter(receipt.claims, (c) => !external.has(c.name));
        if (claims.length === receipt.claims.length) return receipt;
        const derived = C.deriveReceipt({
          parent: receipt,
          patch: { claims, theoremCount: claims.length },
          secret,
        });
        if (Result.isFailure(derived))
          return yield* fail(`${receipt.moduleName}: ${derived.failure}`);
        return derived.success;
      }),
    { concurrency: 1 }
  );

const statementStage = (
  head: ReadonlyArray<C.VerificationReceipt>,
  secret: string
) =>
  Effect.gen(function* () {
    const opts = yield* DogfoodOptions;
    const rawBaseline = yield* orFail(
      Statements.decodeStatementBaseline(
        readFileSync(join(ROOT, Statements.STATEMENT_BASELINE_PATH), "utf8")
      )
    );
    const rawTrusted = yield* trustedBaseline;
    if (rawTrusted !== undefined) {
      const regressions = Statements.statementRegressions({
        baseline: rawBaseline,
        trusted: rawTrusted,
      });
      yield* ensure(
        regressions.length === 0,
        `${Statements.STATEMENT_BASELINE_PATH} weakens the merge base: ${Arr.join(regressions, "; ")}. Restore these statements.`
      );
    }
    const allowed = new Set(Arr.map(head, (r) => r.moduleName));
    const baseline =
      opts.modules === undefined
        ? rawBaseline
        : (subsetBaseline(rawBaseline, allowed) ?? rawBaseline);
    const trusted =
      rawTrusted === undefined || opts.modules === undefined
        ? rawTrusted
        : subsetBaseline(rawTrusted, allowed);
    const scopedHead =
      opts.modules === undefined
        ? head
        : yield* scopeHeadReceipts(
            head,
            externalTheoremNames(rawBaseline, allowed),
            secret
          );
    const toolchain = Str.trim(
      readFileSync(join(ROOT, "lean/lean-toolchain"), "utf8")
    );
    const sources = { baseline, trusted, head: scopedHead, toolchain };
    const measured = Statements.modulesToMeasure(sources);
    const reports = yield* measureStatements(measured);
    const pair = yield* orFail(
      Statements.statementPair({ ...sources, reports, secret })
    );
    const dir = yield* tempDir;
    const file = join(dir, "statements.json");
    const pairJson = yield* encodeJson(pair);
    yield* writeFileAtomic(file, pairJson);
    const gate = yield* cli(["gate", "immutability", file, "--json"]);
    const verdict = yield* Schema.decodeUnknownEffect(
      V.StatementImmutabilityVerdict
    )(gate.gate?.verdict);
    const theorems = yield* orFail(
      Statements.judgeStatements({ verdict, head: pair.headReceipt })
    );
    yield* ensure(gate.exitCode === 0, "statement gate refused the Lean tree");
    return {
      theorems,
      measured: measured.length,
      based: trusted !== undefined,
    };
  }).pipe(Effect.scoped);

const updateStatements = Effect.gen(function* () {
  const reports = yield* measureStatements(KERNEL_CLEAN);
  const baseline = yield* orFail(
    Statements.nextBaseline({ reports, trusted: yield* trustedBaseline })
  );
  const baselineJson = yield* encodeBaseline(baseline);
  yield* writeFileAtomic(
    join(ROOT, Statements.STATEMENT_BASELINE_PATH),
    `${baselineJson}\n`
  );
});

const prepareLakeFiles = (root: string) =>
  Effect.gen(function* () {
    yield* orFail(
      Lake.requirePatterns(
        readFileSync(join(ROOT, Lake.LAKE_FIXTURE, Lake.PATTERNS_FILE), "utf8")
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
          Lake.applyLakeEdit({ ...edit, source: readFileSync(file, "utf8") })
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

const lakeStage = Effect.gen(function* () {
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
      { concurrency: 2, discard: true }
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
              artifactDigest: C.sha256Digest(
                readFileSync(join(ROOT, binding.artifactPath))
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

const program = Effect.gen(function* () {
  const opts = yield* DogfoodOptions;
  const gitSha = Schema.decodeUnknownOption(C.GitSha)(
    git({ root: ROOT, args: ["rev-parse", "HEAD"] })
  );
  if (Option.isNone(gitSha)) return yield* fail("git HEAD unavailable");
  const gitDirty =
    (git({ root: ROOT, args: ["status", "--porcelain"] }) ?? "") !== "";
  const baseLockResult = yield* baseFile({ root: ROOT, file: LOCK_PATH });
  const lockBase = yield* orFail(baseLockResult);
  const lock = yield* enforceLock({
    root: ROOT,
    base: lockBase,
  });
  const lean = leanBinaryDigest();
  const secret = Seal.newReceiptKey();
  const [outside, { receipts, measured }, seam] = yield* Effect.all(
    [
      opts.skipExtras ? Effect.succeed([]) : profileStage,
      kernelStage(gitSha.value, gitDirty, lean, secret),
      opts.skipExtras
        ? Effect.succeed({
            mode: "scoped",
            output: "skipped (scoped shard).",
          })
        : seamStage(ROOT),
    ],
    { concurrency: 3 }
  );
  const statementsFiber = yield* Effect.forkChild(
    statementStage(receipts, secret)
  );
  const mintStage = attributeMints(measured);
  const mints = yield* Lake.mintThenLake({
    mint: mintStage(receipts),
    lake: lakeStage,
  });
  const statements = yield* Fiber.join(statementsFiber);
  const expectedMints =
    opts.modules === undefined
      ? MINT_BINDINGS.length
      : Arr.filter(MINT_BINDINGS, (b) =>
          Arr.contains(opts.modules ?? [], b.moduleName)
        ).length;
  yield* ensure(
    mints.length === expectedMints &&
      (opts.modules !== undefined || mints.length > 0),
    "anti-theater mint coverage is incomplete"
  );
  const theorems = Arr.reduce(receipts, 0, (n, r) => n + r.theoremCount);
  const ledger = W.buildAssuranceLedger({
    status: "assumed",
    obligations: Arr.map(receipts, (r) => {
      const axioms = Arr.dedupe(
        Arr.flatMap(r.claims, (c) => axiomsOf(c.evidence))
      );
      return {
        name: `${r.moduleName} (${String(r.theoremCount)} theorems, receipt ${Str.slice(7, 19)(C.receiptDigest(r))})`,
        provenance: "kernel-certified" as const,
        verdict: Arr.isArrayNonEmpty(axioms)
          ? { kind: "proven-modulo" as const, assumptions: axioms }
          : { kind: "proven-certified" as const },
      };
    }),
    notApplicable: Arr.map(
      outside,
      (d) => `${d.construct} at ${d.file}:${String(d.line)} [${d.profileRow}]`
    ),
  });
  const markdown = Arr.join(
    [
      "### Proofseam Self-Check",
      `Commit: \`${Str.slice(0, 12)(gitSha.value)}\`${gitDirty ? " (dirty)" : ""} | Mode: \`${seam.mode}\` | Lean: \`${lean === undefined ? "unpinned" : Str.slice(0, 19)(lean)}\` | Kernel: ${String(receipts.length)}/${String(receipts.length + KERNEL_GAPS.size)} modules, ${String(theorems)} theorems, axioms within ${Arr.join(C.STANDARD_KERNEL_AXIOMS, ", ")}`,
      `Seam scan: ${seam.output}`,
      `Anti-theater receipts: ${Arr.join(
        Arr.map(
          mints,
          ({ minted: m, ungated }) =>
            `\`${m.target}\` pinned by \`${m.theorem}\` and live in \`${m.entry} ${String(m.seed)}\` (${String(m.receipt.ratio.mutantsKilled)}/${String(m.receipt.ratio.mutantsTotal)} mutants killed, ${String(ungated.length)} other emitters in the module ungated)`
        ),
        "; "
      )}. The remaining ${String(receipts.length - mints.length)} modules have kernel receipts only.`,
      `Statement immutability: ${String(statements.theorems)} theorems match \`${Statements.STATEMENT_BASELINE_PATH}\` (${String(statements.measured)} modules re-elaborated). ${statements.based ? "No statement at the merge base is altered or dropped" : "The merge base has no baseline"}. Workflow lock: ${String(lock.checkedInvariants.length)} invariants hold.`,
      `Receipts: ${String(receipts.length)} signed with a per-run HMAC key, stored, and read back through \`proofseam cache\`; a foreign key was refused for each. Lake fixture: ${opts.skipExtras ? "skipped (scoped shard)." : `${Arr.join(Lake.LAKE_CASES, ", ")} cases behaved as required.`}`,
      `Kernel gaps (unverified): ${
        KERNEL_GAPS.size === 0
          ? "none"
          : Arr.join(
              Arr.map([...KERNEL_GAPS], ([m, why]) => `\`${m}\` ${why}`),
              "; "
            )
      }`,
      W.renderAssuranceLedger(ledger),
      "",
    ],
    "\n\n"
  );
  process.stdout.write(markdown);
  const summary = yield* Config.option(Config.String("GITHUB_STEP_SUMMARY"));
  if (Option.isSome(summary) && summary.value !== "")
    appendFileSync(summary.value, markdown, "utf8");
});

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return realpathSync(argv1) === realpathSync(fileURLToPath(import.meta.url));
  } catch {
    return false;
  }
};

if (isMain()) {
  const parsed = parseDogfoodArgs(process.argv.slice(2));
  if (Result.isFailure(parsed)) {
    process.stderr.write(`${parsed.failure}\n`);
    process.exit(1);
  }
  const opts = parsed.success;
  await Effect.runPromise(
    (opts.updateStatements ? updateStatements : program).pipe(
      Effect.provideService(DogfoodOptions, opts),
      Effect.provide(NodeServices.layer)
    )
  );
}
