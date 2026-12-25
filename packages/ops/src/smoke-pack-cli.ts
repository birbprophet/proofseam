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
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import * as Contract from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Order from "effect/Order";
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

const PlantedFaultSchema = Schema.Struct({
  gate: Schema.Literal("planted-fault"),
  ok: Schema.Boolean,
  verdict: Schema.Struct({ accepted: Schema.Boolean }),
  error: Schema.Null,
});

const WASM_HELPERS = [
  "checkWasmAbi",
  "formatWasmAbiFindings",
  "inspectWasmInterface",
];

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
    const requested = [
      ...Arr.map(parsed.module.staticImports, (i) => i.moduleRequest.value),
      ...Arr.flatMap(parsed.module.staticExports, ({ entries }) =>
        Arr.flatMap(entries, ({ moduleRequest }) =>
          moduleRequest === null ? [] : [moduleRequest.value]
        )
      ),
      ...Arr.map(
        [
          ...readFileSync(full, "utf8").matchAll(
            /\bimport\(\s*["']([^"']+)["']\s*\)/gu
          ),
        ],
        ([, specifier = ""]) => specifier
      ),
    ];
    for (const specifier of requested)
      if (isCoreSpecifier(specifier)) hits.push(`${entry.name}: ${specifier}`);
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
const LOCK_CONSUMER = `import { lockWorkflow, makeContractLockManifest } from "@proofseam/cli";
import * as Result from "effect/Result";
const yaml = "on: push\\npermissions: {}\\njobs: { a: { runs-on: x, steps: [{ run: npm test }] } }\\n";
const rule = lockWorkflow({ id: "ci", path: "ci.yml", yaml });
if (Result.isFailure(rule)) throw new Error(rule.failure);
const manifest = makeContractLockManifest({ workflows: [rule.success] });
if (Result.isFailure(manifest)) throw manifest.failure;
const ids: ReadonlyArray<string> = manifest.success.workflows.map((w) => w.id);
console.log(ids.join());
`;

const PURE_IMPORT = `import { createHook } from "node:async_hooks";
import { writeSync } from "node:fs";
const state = () => JSON.stringify([
  Reflect.ownKeys(globalThis).map(String),
  process.eventNames().map((name) => [String(name), process.listenerCount(name)]),
  Object.entries(process.env),
  process.exitCode ?? null,
  process.cwd(),
]);
const { Effect } = await import("effect");
Effect.runSync(Effect.sync(() => undefined));
const before = state();
const started = [];
const hook = createHook({ init: (_id, type) => { started.push(type); } }).enable();
const contract = await import("@proofseam/cli/contract");
hook.disable();
const effects = started.filter((type) => !/^(?:PROMISE|FSREQPROMISE|FILEHANDLE|FILEHANDLECLOSEREQ|FSREQCALLBACK|TickObject|Immediate)$/u.test(type));
writeSync(1, JSON.stringify({ names: Object.keys(contract).sort(), effects, pure: before === state() }));
`;
const PureImport = Schema.Struct({
  names: Schema.Array(Schema.String),
  effects: Schema.Array(Schema.String),
  pure: Schema.Boolean,
});
const CONTRACT_CONSUMER = `import { type AdversarialSeam, checkWasmAbi, evaluateNonInterferenceSeamJson, evaluateTotalitySeamJson, formatWasmAbiFindings, inspectWasmInterface, runAdversarialSeam, WASM_ABI_SCHEMA_VERSION, type WasmAbiVerdict, type WasmInterface } from "@proofseam/cli/contract";
type IsAny<T> = 0 extends 1 & T ? true : false;
const typed: [IsAny<AdversarialSeam>, IsAny<WasmAbiVerdict>, IsAny<WasmInterface>, IsAny<typeof runAdversarialSeam>, IsAny<typeof checkWasmAbi>] = [false, false, false, false, false];
const empty = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0);
const abi = { schemaVersion: WASM_ABI_SCHEMA_VERSION, imports: [], exports: [] } as const;
const open: WasmAbiVerdict = checkWasmAbi({ bytes: empty, abi });
const broken: WasmAbiVerdict = checkWasmAbi({ bytes: empty.slice(1), abi });
console.log(JSON.stringify([open.accepted, broken.accepted, formatWasmAbiFindings(broken).length > 0, evaluateTotalitySeamJson("{").accepted, evaluateNonInterferenceSeamJson("{").accepted, typeof inspectWasmInterface, typed.length]));
`;
const FAULT = {
  file: "src/double.ts",
  find: "amount <= cap",
  replace: "amount < cap",
};
const plantedFault = (breaks: ReadonlyArray<typeof FAULT>) =>
  JSON.stringify({
    schemaVersion: "fault-strength-diff/1",
    baseSpecs: { mbt: { "src/double.mbt.test.ts": { breaks: [FAULT] } } },
    headSpecs: { mbt: { "src/double.mbt.test.ts": { breaks } } },
  });

const CONSUMER_FILES = {
  ".gitignore": "node_modules\nlean\n.lake\nxdg\n",
  "proofseam.json": JSON.stringify({
    version: 1,
    mode: "gate",
    verifier: { leanRoots: ["formal/lean"] },
  }),
  "formal/lean/lakefile.toml": 'name = "demo"\n\n[[lean_lib]]\nname = "Demo"\n',
  "formal/lean/Demo.lean":
    "def emit (x : Nat) : Nat := x + 3\n\ntheorem emit_spec (x : Nat) : emit x = x + 3 := rfl\n",
  "src/double.ts":
    'import * as S from "effect/Schema";\nexport const Small = S.Int.check(S.isBetween({ minimum: 0, maximum: 9 }));\nexport const double = (n: number) => n + n;\n',
  "src/double.proof.ts":
    'import { every } from "@milkenjoyer/formal/arithmetic";\nimport { double, Small } from "./double.ts";\nexport default every({ inputs: { n: Small }, holds: ({ n }) => double(n) === 2 * n });\n',
  "specs.json": JSON.stringify({
    proofs: {
      "src/double.proof.ts": {
        kind: "every",
        covers: ["src/double.ts"],
        timeoutSeconds: 20,
        breaks: [{ file: "src/double.ts", find: "n + n", replace: "n + 1" }],
      },
    },
  }),
  "lean/.lake/packages/assay/.lake/build/lib/lean/Assay.olean": "forged",
  "lean/.lake/packages/plausible/.lake/build/lib/lean/Plausible.olean":
    "forged",
};

const smokeConsumer = (consumerDir: string, cliBin: string) =>
  Effect.gen(function* () {
    for (const [file, text] of Record.toEntries(CONSUMER_FILES)) {
      mkdirSync(dirname(join(consumerDir, file)), { recursive: true });
      yield* writeFileAtomic(join(consumerDir, file), text);
    }
    for (const args of [
      ["init", "-q"],
      ["add", "-A"],
    ])
      yield* ensure(
        spawnSync("git", args, { cwd: consumerDir }).status === 0,
        `git ${Arr.join(args, " ")} failed`
      );
    const verify = ["verify", "--project", "formal/lean", "--json"];
    const cases = [
      { args: ["formal"], exit: 0, says: "break 1 Counterexample" },
      {
        args: ["check", "--json"],
        exit: 0,
        says: '"ran":["formal","verifier"]',
      },
      { args: [...verify, "Nope"], exit: 2, says: '"code":"refused"' },
      {
        args: [...verify, "Demo", "--check-emitters", "--assay-samples", "40"],
        exit: 0,
        says: '"verdict":"sound"',
      },
    ];
    yield* Effect.forEach(
      cases,
      ({ args, exit, says }) =>
        Effect.gen(function* () {
          const ran = spawnSync("node", [cliBin, ...args], {
            cwd: consumerDir,
            encoding: "utf8",
            timeout: 600_000,
            env: { ...process.env, XDG_CACHE_HOME: join(consumerDir, "xdg") },
          });
          yield* ensure(
            ran.status === exit && Str.includes(says)(ran.stdout),
            `${Arr.join(args, " ")}: exit ${String(ran.status)}: ${ran.stdout}${ran.stderr}`
          );
        }),
      { concurrency: 1, discard: true }
    );
  });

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
  for (const file of ["lakefile.toml", "lake-manifest.json", "lean-toolchain"])
    yield* ensure(
      readFileSync(join(unpacked, "dist/assay", file), "utf8") ===
        readFileSync(join(ROOT, "lean", file), "utf8"),
      `Packed Assay project differs from lean/${file}`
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
  yield* ensure(
    readFileSync(join(unpacked, "dist/skills/proofseam/SKILL.md"), "utf8") ===
      readFileSync(join(ROOT, "skills/proofseam/SKILL.md"), "utf8"),
    "Packed SKILL.md differs from skills/proofseam/SKILL.md"
  );
  const runGate = (name: string, raw: string, status: number) =>
    Effect.gen(function* () {
      const input = join(consumerDir, `${name}.json`);
      yield* fs.writeFileString(input, raw);
      const ran = spawnSync(
        "node",
        [cliBin, "gate", "planted-fault", input, "--json"],
        { cwd: consumerDir, encoding: "utf8", timeout: 60_000 }
      );
      const report = yield* Schema.decodeEffect(
        Schema.fromJsonString(PlantedFaultSchema)
      )(ran.stdout);
      yield* ensure(
        ran.status === status &&
          report.ok === (status === 0) &&
          report.verdict.accepted === report.ok,
        `planted-fault ${name}: exit ${String(ran.status)}: ${ran.stdout}${ran.stderr}`
      );
    });
  yield* runGate("kept", plantedFault([FAULT]), 0);
  yield* runGate("dropped", plantedFault([]), 2);
  yield* runGate("malformed", "{", 2);
  yield* fs.writeFileString(join(consumerDir, "pure.mjs"), PURE_IMPORT);
  const pureRun = spawnSync("node", ["pure.mjs"], {
    cwd: consumerDir,
    encoding: "utf8",
    timeout: 60_000,
  });
  yield* ensure(
    pureRun.status === 0 && pureRun.stderr === "",
    `Contract import failed: ${pureRun.stdout}${pureRun.stderr}`
  );
  const imports = yield* Schema.decodeEffect(Schema.fromJsonString(PureImport))(
    pureRun.stdout
  );
  yield* ensure(
    imports.pure && imports.effects.length === 0,
    `Contract import has side effects: state kept ${String(imports.pure)}, started ${Arr.join(imports.effects, ", ")}`
  );
  const wanted = Arr.sort(
    [...Record.keys(Contract), ...WASM_HELPERS],
    Order.String
  );
  yield* ensure(
    Arr.join(Arr.sort(imports.names, Order.String), ",") ===
      Arr.join(wanted, ","),
    "Packed contract exports differ from core contract exports"
  );
  yield* ensure(
    !existsSync(join(nodeModules, "@proofseam/core")),
    "Consumer must not need @proofseam/core"
  );
  yield* fs.writeFileString(
    join(consumerDir, "contract.mts"),
    CONTRACT_CONSUMER
  );
  yield* fs.writeFileString(join(consumerDir, "consumer.mts"), LOCK_CONSUMER);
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
      "contract.mts",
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
  const contracted = spawnSync("node", ["contract.mts"], {
    cwd: consumerDir,
    encoding: "utf8",
    timeout: 60_000,
  });
  yield* ensure(
    contracted.status === 0 &&
      Str.trim(contracted.stdout) ===
        '[true,false,true,false,false,"function",5]',
    `Contract consumer failed: ${contracted.stdout}${contracted.stderr}`
  );
  yield* smokeConsumer(consumerDir, cliBin);
  process.stdout.write(
    "smoke-pack-cli: ok (fail-closed exit 2, Node formal, Lean roots, JSON refusal, Assay, contract lock, planted fault, contract subpath)\n"
  );
}).pipe(Effect.scoped, Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
