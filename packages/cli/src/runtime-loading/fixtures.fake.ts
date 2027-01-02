import { execFileSync, spawn } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import type * as Semaphore from "effect/Semaphore";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile } from "../consumer-harness.fake.ts";

const decodeUtf8 = (bytes: Uint8Array) =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

const readUtf8 = (filePath: string) => decodeUtf8(fs.readFileSync(filePath));

const decodePin = S.decodeSync(
  S.fromJsonString(S.Struct({ version: S.String }))
);

export const cli = fileURLToPath(new URL("../../", import.meta.url));

export const SUBPROCESS_CONCURRENCY = Num.clamp(os.availableParallelism(), {
  minimum: 2,
  maximum: 4,
});

interface ProcessResult {
  readonly status: number | null;
  readonly stdout: string;
  readonly stderr: string;
  readonly error: Error | undefined;
}

const decodeManifest = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      name: S.NonEmptyString,
      version: S.NonEmptyString,
      bin: S.Struct({
        proofseam: S.NonEmptyString,
        "proofseam-witness": S.NonEmptyString,
      }),
      files: S.NonEmptyArray(S.NonEmptyString),
      type: S.Literal("module"),
      exports: S.Record(S.String, S.Json),
      dependencies: S.Record(S.String, S.NonEmptyString),
      peerDependencies: S.Record(S.String, S.NonEmptyString),
      peerDependenciesMeta: S.Record(
        S.String,
        S.Struct({ optional: S.Boolean })
      ),
    })
  )
);

const OPTIONAL_PEERS = [
  "@effect/ui-opentui",
  "@milkenjoyer/formal",
  "spock-cli",
  "z3-solver",
] as const;

export const omitted = new Set<string>(OPTIONAL_PEERS);

export const options = (cwd: string) => ({
  cwd,
  encoding: "utf8" as const,
  timeout: 30_000,
});

export const readInstalledPin = (pkg: string) =>
  decodePin(readUtf8(path.join(cli, "node_modules", pkg, "package.json")))
    .version;

export const runProcess = (input: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly timeoutMs?: number | undefined;
  readonly limit?: Semaphore.Semaphore | undefined;
  readonly permits?: number | undefined;
}): Effect.Effect<ProcessResult> => {
  const raw = Effect.callback<ProcessResult>((resume) => {
    const child = spawn(input.cmd, [...input.args], {
      cwd: input.cwd,
      stdio: ["ignore", "pipe", "pipe"],
    });
    const out: Array<Buffer> = [];
    const err: Array<Buffer> = [];
    let settled = false;
    const finish = (result: ProcessResult) => {
      if (settled) return;
      settled = true;
      resume(Effect.succeed(result));
    };
    child.stdout.on("data", (chunk: Buffer) => {
      out.push(chunk);
    });
    child.stderr.on("data", (chunk: Buffer) => {
      err.push(chunk);
    });
    child.on("error", (error) => {
      finish({
        status: null,
        stdout: decodeUtf8(Buffer.concat(out)),
        stderr: decodeUtf8(Buffer.concat(err)),
        error,
      });
    });
    child.on("close", (code) => {
      finish({
        status: code,
        stdout: decodeUtf8(Buffer.concat(out)),
        stderr: decodeUtf8(Buffer.concat(err)),
        error: undefined,
      });
    });
    return Effect.sync(() => {
      child.kill("SIGKILL");
    });
  });
  const timeoutMs = input.timeoutMs ?? 30_000;
  const exec = Effect.timeoutOrElse(raw, {
    duration: Duration.millis(timeoutMs),
    orElse: () =>
      Effect.succeed<ProcessResult>({
        status: null,
        stdout: "",
        stderr: "",
        error: new Error(`${input.cmd} timed out after ${String(timeoutMs)}ms`),
      }),
  });
  return input.limit === undefined
    ? exec
    : input.limit.withPermits(input.permits ?? 1)(exec);
};

export const runCheckedProcess = (input: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly timeoutMs?: number | undefined;
  readonly limit?: Semaphore.Semaphore | undefined;
  readonly permits?: number | undefined;
}): Effect.Effect<ProcessResult> =>
  Effect.flatMap(runProcess(input), (result) => {
    if (result.error !== undefined) return Effect.die(result.error);
    if (result.status !== 0)
      return Effect.die(
        new Error(
          `${input.cmd} ${input.args.join(" ")} exited ${String(result.status)}: ${result.stderr || result.stdout}`
        )
      );
    return Effect.succeed(result);
  });

const validateManifest = () => {
  const rawManifest = readUtf8(path.join(cli, "package.json"));
  const manifest = decodeManifest(rawManifest);
  for (const peer of OPTIONAL_PEERS) {
    assert.isFalse(
      Rec.has(manifest.dependencies, peer),
      `${peer} must not be a hard dependency of ${manifest.name}`
    );
    assert.isTrue(
      Rec.has(manifest.peerDependencies, peer),
      `${peer} must be declared in peerDependencies of ${manifest.name}`
    );
    assert.strictEqual(
      manifest.peerDependenciesMeta[peer]?.optional,
      true,
      `${peer} must be marked optional in peerDependenciesMeta`
    );
  }
  return { rawManifest, manifest };
};

const prepareStage = (
  dir: string,
  manifest: ReturnType<typeof decodeManifest>
) => {
  const stage = path.join(dir, "stage");
  const consumer = path.join(dir, "consumer");
  fs.mkdirSync(consumer);
  const dependencies: Record<string, string> = {};
  for (const name of Rec.keys(manifest.dependencies)) {
    dependencies[name] =
      `file:${fs.realpathSync(path.join(cli, "node_modules", name))}`;
  }
  const peerDependencies: Record<string, string> = {};
  for (const peer of Rec.keys(manifest.peerDependencies)) {
    peerDependencies[peer] = readInstalledPin(peer);
  }
  const { name, version, bin, files, type, exports, peerDependenciesMeta } =
    manifest;
  putFile(stage)(
    "package.json",
    JSON.stringify({
      name,
      version,
      bin,
      files,
      type,
      exports,
      dependencies,
      peerDependencies,
      peerDependenciesMeta,
    })
  );
  return { stage, consumer, name, version, bin };
};

const linkPeers = (consumer: string, includePeers: ReadonlySet<string>) => {
  for (const peer of includePeers) {
    const dest = path.join(consumer, "node_modules", peer);
    fs.mkdirSync(path.dirname(dest), { recursive: true });
    fs.symlinkSync(
      fs.realpathSync(path.join(cli, "node_modules", peer)),
      dest,
      "dir"
    );
  }
};

const installPacked = (dir: string, includePeers: ReadonlySet<string>) => {
  const { manifest } = validateManifest();
  const { stage, consumer, name, version, bin } = prepareStage(dir, manifest);
  execFileSync(
    "vp",
    ["pack", "--no-dts", "--out-dir", path.join(stage, "dist")],
    options(cli)
  );
  execFileSync("bun", ["pm", "pack", "--filename", "cli.tgz"], options(stage));
  execFileSync(
    "npm",
    [
      "install",
      "--offline",
      "--ignore-scripts",
      "--no-audit",
      "--no-fund",
      path.join(stage, "cli.tgz"),
    ],
    options(consumer)
  );
  linkPeers(consumer, includePeers);
  return { consumer, name, version, bin };
};

export const createPackedInstaller = () => {
  let cached:
    | {
        readonly baseDir: string;
        readonly consumer: string;
        readonly rawManifest: string;
        readonly name: string;
        readonly version: string;
        readonly bin: {
          readonly proofseam: string;
          readonly "proofseam-witness": string;
        };
      }
    | undefined;
  const dispose = () => {
    if (cached !== undefined) {
      fs.rmSync(cached.baseDir, { recursive: true, force: true });
      cached = undefined;
    }
  };
  const install = (input: {
    readonly dir: string;
    readonly includePeers: ReadonlySet<string>;
    readonly limit?: Semaphore.Semaphore | undefined;
  }) =>
    Effect.gen(function* () {
      const { rawManifest, manifest } = validateManifest();
      if (cached === undefined || cached.rawManifest !== rawManifest) {
        dispose();
        const baseDir = fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "ps-packed-base-"))
        );
        const prepared = prepareStage(baseDir, manifest);
        yield* Effect.onError(
          Effect.gen(function* () {
            yield* runCheckedProcess({
              cmd: "vp",
              args: [
                "pack",
                "--no-dts",
                "--out-dir",
                path.join(prepared.stage, "dist"),
              ],
              cwd: cli,
              limit: input.limit,
            });
            yield* runCheckedProcess({
              cmd: "bun",
              args: ["pm", "pack", "--filename", "cli.tgz"],
              cwd: prepared.stage,
              limit: input.limit,
            });
            yield* runCheckedProcess({
              cmd: "npm",
              args: [
                "install",
                "--offline",
                "--ignore-scripts",
                "--no-audit",
                "--no-fund",
                path.join(prepared.stage, "cli.tgz"),
              ],
              cwd: prepared.consumer,
              limit: input.limit,
            });
          }),
          () =>
            Effect.sync(() => {
              fs.rmSync(baseDir, { recursive: true, force: true });
            })
        );
        cached = {
          baseDir,
          consumer: prepared.consumer,
          rawManifest,
          name: prepared.name,
          version: prepared.version,
          bin: prepared.bin,
        };
      }
      const consumer = path.join(input.dir, "consumer");
      fs.cpSync(cached.consumer, consumer, {
        recursive: true,
        verbatimSymlinks: true,
      });
      linkPeers(consumer, input.includePeers);
      return {
        consumer,
        name: cached.name,
        version: cached.version,
        bin: cached.bin,
      };
    });
  return { install, dispose };
};

export const probeLibrary = ({
  consumer,
  name,
  includeTui,
  limit,
}: {
  readonly consumer: string;
  readonly name: string;
  readonly includeTui: boolean;
  readonly limit?: Semaphore.Semaphore | undefined;
}) =>
  Effect.gen(function* () {
    const body = includeTui
      ? "JSON.stringify({ packageName: cli.packageName, tuiElements: cli.ProofseamWatchTui.elements?.name })"
      : `JSON.stringify({ packageName: cli.packageName, tuiMissing: (() => { try { return String(cli.ProofseamWatchTui.elements?.name); } catch (e) { return String(e); } })().includes("npm install @effect/ui-opentui@") })`;
    const expected = includeTui
      ? JSON.stringify({ packageName: name, tuiElements: "opentui" })
      : JSON.stringify({ packageName: name, tuiMissing: true });
    const probes = [
      {
        file: "probe.cjs",
        code: `const cli = require(${JSON.stringify(name)});\nprocess.stdout.write(${body});\n`,
      },
      {
        file: "probe.mjs",
        code: `import * as cli from ${JSON.stringify(name)};\nprocess.stdout.write(${body});\n`,
      },
    ] as const;
    for (const probe of probes) putFile(consumer)(probe.file, probe.code);
    const results = new Map(
      yield* Effect.forEach(
        probes,
        (probe) =>
          Effect.map(
            runProcess({
              cmd: process.execPath,
              args: [probe.file],
              cwd: consumer,
              limit,
            }),
            (result) => [probe.file, result] as const
          ),
        { concurrency: probes.length }
      )
    );
    const outputs: Array<string> = [];
    const verdict = yield* exhaustive({
      axes: { probe: probes },
      prop: ({ probe }) =>
        Effect.sync(() => {
          const result = results.get(probe.file);
          assert.isDefined(result);
          assert.isUndefined(result.error);
          assert.strictEqual(result.status, 0, result.stderr);
          assert.strictEqual(result.stdout, expected, result.stderr);
          outputs.push(result.stdout);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(outputs.length, 2);
    assert.strictEqual(outputs[0], outputs[1]);
  });

export const FORMAL_HELP_PREFIXES = [
  [],
  ["doctor"],
  ["--gpu", "--mutate"],
  ["--spec", "a"],
  ["--since", "main"],
  ["--changed", "a"],
  ["--shard", "1/2"],
  ["--invalid"],
  ["--spec"],
  ["--"],
] as const;

export const FORMAL_HELP_SUFFIXES = [
  [],
  ["--help"],
  ["-h"],
  ["--help=true"],
  ["--gpu"],
] as const;

export const OPENTUI_PARTS = [
  "OpenTuiCommand",
  "OpenTuiSubscription",
  "OpenTui",
  "OpenTuiHost",
] as const;

export const packedScenarios = (input: {
  readonly version: string;
  readonly help: string;
}) =>
  [
    { args: ["--help"], code: 0, match: "proofseam <command>" },
    { args: ["--version"], code: 0, match: input.version },
    { args: ["formal", "--help"], code: 0, match: "usage: formal" },
    { args: ["formal", "doctor", "--help"], code: 0, match: input.help },
    {
      args: ["analyze", "--include", "value.ts", "--json"],
      code: 0,
      match: '"scannedFiles":1',
    },
    {
      args: ["gate", "stateful-drift", "keyed.json", "--json"],
      code: 0,
      match: '"verdict":"PASS_SEALED"',
    },
    {
      args: ["check", "--json"],
      code: 2,
      match: "npm install @milkenjoyer/formal@",
    },
    {
      args: ["gate", "stateful-drift", "migration.json", "--json"],
      code: 1,
      match: "npm install z3-solver@",
    },
    { args: ["formal"], code: 1, match: "npm install @milkenjoyer/formal@" },
  ] as const;

export const nativeCommands = (version: string) =>
  [
    { args: ["--version"], match: version },
    { args: ["formal", "doctor"], match: "0 manifest problems" },
    {
      args: ["check", "--json"],
      match: '"tier":"formal","ok":true,"exitCode":0',
    },
    {
      args: ["gate", "stateful-drift", "m.json", "--json"],
      match: '"verdict":"PASS_SEALED"',
    },
  ] as const;

export const runtimeLoadingOps = { installPacked };
