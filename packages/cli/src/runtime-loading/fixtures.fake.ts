import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile } from "../consumer-harness.fake.ts";

const readUtf8 = (filePath: string) =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

const decodePin = S.decodeSync(
  S.fromJsonString(S.Struct({ version: S.String }))
);

export const cli = fileURLToPath(new URL("../../", import.meta.url));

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

const installPacked = (dir: string, includePeers: ReadonlySet<string>) => {
  const manifest = decodeManifest(readUtf8(path.join(cli, "package.json")));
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
  for (const peer of includePeers) {
    const dest = path.join(consumer, "node_modules", peer);
    fs.mkdirSync(path.dirname(dest), { recursive: true });
    fs.symlinkSync(
      fs.realpathSync(path.join(cli, "node_modules", peer)),
      dest,
      "dir"
    );
  }
  return { consumer, name, version, bin };
};

export const probeLibrary = ({
  consumer,
  name,
  includeTui,
}: {
  readonly consumer: string;
  readonly name: string;
  readonly includeTui: boolean;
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
    const outputs: Array<string> = [];
    const verdict = yield* exhaustive({
      axes: { probe: probes },
      prop: ({ probe }) =>
        Effect.sync(() => {
          putFile(consumer)(probe.file, probe.code);
          const result = spawnSync(
            process.execPath,
            [probe.file],
            options(consumer)
          );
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
