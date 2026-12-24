import { spawnSync } from "node:child_process";
import {
  existsSync,
  lstatSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  symlinkSync,
} from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Record from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";
import { parseSync } from "oxc-parser";

const ROOT = fileURLToPath(new URL("../../../", import.meta.url));
const CLI_DIR = join(ROOT, "packages/cli");

class PackSmokeError extends Schema.TaggedError<
  PackSmokeError,
  { readonly brand: unique symbol }
>()("PackSmokeError", {
  message: Schema.String,
}) {}

const ManifestSchema = Schema.Struct({
  name: Schema.String,
  version: Schema.String,
  bin: Schema.optionalKey(Schema.Record(Schema.String, Schema.String)),
  dependencies: Schema.optionalKey(Schema.Record(Schema.String, Schema.String)),
});

const DriftSchema = Schema.Struct({
  gate: Schema.Literal("stateful-drift"),
  ok: Schema.Boolean,
  verdict: Schema.Struct({ verdict: Schema.String }),
  error: Schema.Null,
});

const isCoreSpecifier = (specifier: string): boolean =>
  specifier === "@proofseam/core" ||
  Str.startsWith("@proofseam/core/")(specifier);

const findCoreImports = (dir: string): Array<string> => {
  const hits: Array<string> = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) {
      hits.push(...findCoreImports(full));
      continue;
    }
    if (!entry.isFile() || !/\.(?:mjs|d\.mts)$/u.test(entry.name)) continue;
    const parsed = parseSync(full, readFileSync(full, "utf8"));
    for (const imp of parsed.module.staticImports) {
      if (isCoreSpecifier(imp.moduleRequest.value)) {
        hits.push(`${entry.name}: ${imp.moduleRequest.value}`);
      }
    }
  }
  return hits;
};

const ensure = (cond: boolean, message: string) =>
  cond ? Effect.void : Effect.fail(PackSmokeError.make({ message }));

const linkDep = (
  dep: string,
  roots: ReadonlyArray<string>,
  nodeModules: string
) =>
  Effect.gen(function* () {
    const dst = join(nodeModules, dep);
    if (existsSync(dst)) return;
    if (lstatSync(dst, { throwIfNoEntry: false })?.isSymbolicLink() === true) {
      return;
    }
    for (const base of roots) {
      const candidate = join(base, "node_modules", dep);
      if (!existsSync(candidate)) continue;
      mkdirSync(dirname(dst), { recursive: true });
      symlinkSync(realpathSync(candidate), dst, "dir");
      return;
    }
    return yield* PackSmokeError.make({
      message: `Missing external dependency: ${dep}`,
    });
  });

const ACTION_FILE = ".github/actions/setup/action.yml";
const LOCKED_REPO = {
  ".github/workflows/ci.yml":
    "on: pull_request\npermissions: { contents: read }\njobs:\n  test:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: ./.github/actions/setup\n      - run: npm test\n",
  [ACTION_FILE]:
    "name: setup\nruns:\n  using: composite\n  steps:\n    - run: npm ci\n      shell: bash\n",
};
const CONSUMER = `import { lockWorkflow, makeContractLockManifest } from "@proofseam/cli";
import * as Result from "effect/Result";
const yaml = "on: push\\npermissions: {}\\njobs: { a: { runs-on: x, steps: [{ run: npm test }] } }\\n";
const rule = lockWorkflow({ id: "ci", path: "ci.yml", yaml });
if (Result.isFailure(rule)) throw new Error(rule.failure);
const manifest = makeContractLockManifest({ workflows: [rule.success] });
if (Result.isFailure(manifest)) throw manifest.failure;
const ids: ReadonlyArray<string> = manifest.success.workflows.map((w) => w.id);
console.log(ids.join());
`;

const program = Effect.gen(function* () {
  const fs = yield* FS.FileSystem;
  const work = yield* fs.makeTempDirectoryScoped({
    prefix: "proofseam-cli-smoke-",
  });
  yield* Effect.addFinalizer(() =>
    Effect.sync(() => {
      rmSync(join(CLI_DIR, "dist"), { recursive: true, force: true });
    })
  );
  const tarDir = join(work, "tar");
  mkdirSync(tarDir, { recursive: true });
  const packed = spawnSync(
    "bun",
    ["pm", "pack", "--cwd", CLI_DIR, "--destination", tarDir, "--quiet"],
    { cwd: ROOT, encoding: "utf8", timeout: 120_000 }
  );
  yield* ensure(
    packed.status === 0,
    `bun pm pack failed: ${packed.stderr}${packed.stdout}`
  );
  const tgz = Arr.findFirst(readdirSync(tarDir), Str.endsWith(".tgz"));
  if (tgz._tag === "None") {
    return yield* PackSmokeError.make({ message: "No tarball produced" });
  }
  const consumerDir = join(work, "consumer");
  const nodeModules = join(consumerDir, "node_modules");
  const unpacked = join(nodeModules, "@proofseam/cli");
  mkdirSync(unpacked, { recursive: true });
  const untar = spawnSync(
    "tar",
    ["-xzf", join(tarDir, tgz.value), "-C", unpacked, "--strip-components=1"],
    { encoding: "utf8", timeout: 60_000 }
  );
  yield* ensure(untar.status === 0, `tar extract failed: ${untar.stderr}`);
  const manifest = yield* Schema.decodeEffect(
    Schema.fromJsonString(ManifestSchema)
  )(readFileSync(join(unpacked, "package.json"), "utf8"));
  yield* ensure(manifest.name === "@proofseam/cli", "Unexpected package name");
  yield* ensure(
    manifest.dependencies?.["@proofseam/core"] === undefined,
    "Packed CLI must bundle @proofseam/core"
  );
  for (const [dep, spec] of Record.toEntries(manifest.dependencies ?? {})) {
    yield* ensure(
      !Str.startsWith("workspace:")(spec) && !Str.startsWith("catalog:")(spec),
      `Unresolved protocol: ${dep}@${spec}`
    );
    yield* linkDep(dep, [CLI_DIR, ROOT], nodeModules);
  }
  yield* ensure(
    existsSync(join(unpacked, "dist/driver.lean")),
    "Missing dist/driver.lean"
  );
  const leakedCore = findCoreImports(join(unpacked, "dist"));
  yield* ensure(
    leakedCore.length === 0,
    `Leaked @proofseam/core imports: ${Arr.join(leakedCore, ", ")}`
  );
  const cliBin = join(unpacked, manifest.bin?.proofseam ?? "");
  yield* ensure(existsSync(cliBin), "Missing proofseam bin");
  yield* ensure(
    (statSync(cliBin).mode & 0o111) !== 0,
    "proofseam bin not executable"
  );
  const help = spawnSync("node", [cliBin, "--help"], {
    cwd: consumerDir,
    encoding: "utf8",
    timeout: 60_000,
  });
  yield* ensure(help.status === 0, `help failed: ${help.stderr}`);
  const driftBad = spawnSync(
    "node",
    [cliBin, "gate", "stateful-drift", "--json"],
    {
      cwd: consumerDir,
      encoding: "utf8",
      timeout: 60_000,
      input: JSON.stringify({
        kind: "migration",
        seamId: "record",
        base: { count: { min: 0, max: 100 }, kind: ["a", "b"] },
        head: { count: { min: 0, max: 100 }, kind: ["a", "b"] },
        offset: { count: 1 },
      }),
    }
  );
  yield* ensure(
    driftBad.status === 2,
    `Expected fail-closed exit code 2, got ${String(driftBad.status)}: ${driftBad.stderr}`
  );
  const parsed = yield* Schema.decodeEffect(Schema.fromJsonString(DriftSchema))(
    driftBad.stdout
  );
  yield* ensure(
    !parsed.ok && parsed.verdict.verdict === "IMPL_VIOLATION",
    `Unexpected drift output: ${driftBad.stdout}`
  );
  const repo = join(work, "repo");
  for (const [file, text] of Record.toEntries(LOCKED_REPO)) {
    mkdirSync(dirname(join(repo, file)), { recursive: true });
    yield* fs.writeFileString(join(repo, file), text);
  }
  const lockFile = join(repo, ".github/contract-lock.json");
  const lockRuns: ReadonlyArray<readonly [ReadonlyArray<string>, number]> = [
    [["lock", "--cwd", repo], 0],
    [["lock", "--check", "--cwd", repo], 0],
    [["gate", "contract-lock", "--manifest", lockFile, "--cwd", repo], 0],
  ];
  const expectExit = (args: ReadonlyArray<string>, status: number) => {
    const ran = spawnSync("node", [cliBin, ...args], {
      cwd: consumerDir,
      encoding: "utf8",
      timeout: 60_000,
    });
    return ensure(
      ran.status === status,
      `Expected exit ${String(status)} from ${Arr.join(args, " ")}, got ${String(ran.status)}: ${ran.stdout}${ran.stderr}`
    );
  };
  for (const [args, status] of lockRuns) yield* expectExit(args, status);
  yield* fs.writeFileString(join(repo, ACTION_FILE), "name: setup\nruns: {}\n");
  for (const [args] of Arr.drop(lockRuns, 1)) yield* expectExit(args, 2);
  yield* fs.writeFileString(join(consumerDir, "consumer.mts"), CONSUMER);
  const typed = spawnSync(
    join(ROOT, "node_modules/.bin/tsc"),
    [
      "--noEmit",
      "--strict",
      "--skipLibCheck",
      "--target",
      "esnext",
      "--module",
      "nodenext",
      "--types",
      "",
      "consumer.mts",
    ],
    { cwd: consumerDir, encoding: "utf8", timeout: 60_000 }
  );
  yield* ensure(typed.status === 0, `Consumer types failed: ${typed.stdout}`);
  const imported = spawnSync("node", ["consumer.mts"], {
    cwd: consumerDir,
    encoding: "utf8",
    timeout: 60_000,
  });
  yield* ensure(
    imported.status === 0 && Str.trim(imported.stdout) === "ci",
    `Consumer import failed: ${imported.stdout}${imported.stderr}`
  );
  process.stdout.write(
    "smoke-pack-cli: ok (packed bin fails closed, writes and checks a lock, and exports its helpers)\n"
  );
}).pipe(Effect.scoped, Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
