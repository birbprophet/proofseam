import { spawnSync } from "node:child_process";
import {
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Record from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";
import { parseSync } from "oxc-parser";

const ROOT = fileURLToPath(new URL("../../../", import.meta.url));
const CLI_DIR = join(ROOT, "packages/cli");

const ManifestSchema = Schema.Struct({
  name: Schema.String,
  version: Schema.String,
  bin: Schema.optionalKey(Schema.Record(Schema.String, Schema.String)),
  exports: Schema.optionalKey(Schema.Record(Schema.String, Schema.Unknown)),
  dependencies: Schema.optionalKey(Schema.Record(Schema.String, Schema.String)),
  devDependencies: Schema.optionalKey(
    Schema.Record(Schema.String, Schema.String)
  ),
  peerDependencies: Schema.optionalKey(
    Schema.Record(Schema.String, Schema.String)
  ),
  optionalDependencies: Schema.optionalKey(
    Schema.Record(Schema.String, Schema.String)
  ),
});

const readManifest = (path: string) =>
  Schema.decodeSync(Schema.fromJsonString(ManifestSchema))(
    readFileSync(path, "utf8")
  );

const findUnresolvedProtocols = (
  manifest: typeof ManifestSchema.Type
): Array<string> => {
  const sections = [
    manifest.dependencies,
    manifest.devDependencies,
    manifest.peerDependencies,
    manifest.optionalDependencies,
  ];
  const bad: Array<string> = [];
  for (const section of sections) {
    if (section === undefined) continue;
    for (const [dep, spec] of Record.toEntries(section)) {
      if (
        Str.startsWith("workspace:")(spec) ||
        Str.startsWith("catalog:")(spec)
      ) {
        bad.push(`${dep}@${spec}`);
      }
    }
  }
  return bad;
};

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
    const source = readFileSync(full, "utf8");
    const parsed = parseSync(full, source);
    for (const imp of parsed.module.staticImports) {
      if (isCoreSpecifier(imp.moduleRequest.value)) {
        hits.push(`${entry.name}: import ${imp.moduleRequest.value}`);
      }
    }
    for (const exp of parsed.module.staticExports) {
      for (const item of exp.entries) {
        if (
          item.moduleRequest !== null &&
          isCoreSpecifier(item.moduleRequest.value)
        ) {
          hits.push(`${entry.name}: export ${item.moduleRequest.value}`);
        }
      }
    }
    for (const dyn of parsed.module.dynamicImports) {
      const slice = Str.slice(
        dyn.moduleRequest.start,
        dyn.moduleRequest.end
      )(source);
      if (Str.includes("@proofseam/core")(slice)) {
        hits.push(`${entry.name}: dynamic import ${slice}`);
      }
    }
  }
  return hits;
};

const packPackage = (cwd: string, destination: string): string => {
  mkdirSync(destination, { recursive: true });
  const packed = spawnSync(
    "bun",
    ["pm", "pack", "--cwd", cwd, "--destination", destination, "--quiet"],
    { cwd: ROOT, encoding: "utf8", timeout: 120_000 }
  );
  if (packed.status !== 0) {
    throw new Error(
      `bun pm pack failed in ${cwd}: ${packed.stderr}${packed.stdout}`
    );
  }
  const tgz = Arr.findFirst(readdirSync(destination), (f) =>
    Str.endsWith(".tgz")(f)
  );
  if (tgz._tag === "None") {
    throw new Error(`No .tgz produced in ${destination}`);
  }
  return join(destination, tgz.value);
};

const unpackTarball = (tgz: string, target: string) => {
  mkdirSync(target, { recursive: true });
  const extracted = spawnSync(
    "tar",
    ["-xzf", tgz, "-C", target, "--strip-components=1"],
    { encoding: "utf8", timeout: 60_000 }
  );
  if (extracted.status !== 0) {
    throw new Error(`tar extract failed for ${tgz}: ${extracted.stderr}`);
  }
};

const linkExternalDep = (
  dep: string,
  searchRoots: ReadonlyArray<string>,
  consumerNodeModules: string
) => {
  const dst = join(consumerNodeModules, dep);
  if (existsSync(dst)) return;
  try {
    if (lstatSync(dst).isSymbolicLink()) return;
  } catch {
    void 0;
  }
  for (const base of searchRoots) {
    const candidate = join(base, "node_modules", dep);
    if (!existsSync(candidate)) continue;
    mkdirSync(dirname(dst), { recursive: true });
    symlinkSync(realpathSync(candidate), dst, "dir");
    return;
  }
  throw new Error(`Unable to locate external dependency ${dep} for smoke test`);
};

const runNode = (args: ReadonlyArray<string>, cwd: string) =>
  spawnSync("node", args, {
    cwd,
    encoding: "utf8",
    timeout: 60_000,
  });

const runBin = (
  bin: string,
  args: ReadonlyArray<string>,
  cwd: string,
  input?: string
) => {
  const res = spawnSync(bin, args, {
    cwd,
    encoding: "utf8",
    timeout: 60_000,
    ...(input === undefined ? {} : { input }),
  });
  expect(
    Str.includes("ERR_FEATURE_REMOVED")(`${res.stdout}${res.stderr}`),
    res.stderr
  ).toBe(false);
  return res;
};

const AnalyzeSmokeSchema = Schema.Struct({
  ok: Schema.Boolean,
  scannedFiles: Schema.Int,
});

const RealizeSmokeSchema = Schema.Struct({
  ok: Schema.Boolean,
  crates: Schema.Array(
    Schema.Struct({
      crate: Schema.String,
      verdict: Schema.String,
      functions: Schema.Array(Schema.String),
    })
  ),
});

const DriftSmokeSchema = Schema.Struct({
  gate: Schema.Literal("stateful-drift"),
  ok: Schema.Boolean,
  verdict: Schema.Struct({
    verdict: Schema.String,
  }),
  error: Schema.Null,
});

describe("packed tarball consumer smoke test", () => {
  it("packs standalone @proofseam/cli with working node bins and bundled driver.lean", () => {
    const work = mkdtempSync(join(tmpdir(), "proofseam-smoke-"));
    try {
      const cliTgz = packPackage(CLI_DIR, join(work, "tar-cli"));

      const consumerDir = join(work, "consumer");
      const consumerNodeModules = join(consumerDir, "node_modules");
      const cliUnpacked = join(consumerNodeModules, "@proofseam/cli");
      unpackTarball(cliTgz, cliUnpacked);

      const cliManifest = readManifest(join(cliUnpacked, "package.json"));

      expect(cliManifest.name).toBe("@proofseam/cli");
      expect(cliManifest.version).toBe("1.0.3");
      expect(findUnresolvedProtocols(cliManifest)).toStrictEqual([]);
      expect(cliManifest.dependencies?.["@proofseam/core"]).toBeUndefined();
      expect(existsSync(join(consumerNodeModules, "@proofseam/core"))).toBe(
        false
      );

      expect(cliManifest.bin).toStrictEqual({
        proofseam: "./dist/cli.mjs",
        "proofseam-witness": "./dist/witness-cli.mjs",
      });
      expect(cliManifest.exports?.["./witness-cli"]).toStrictEqual({
        types: "./dist/witness-cli.d.mts",
        default: "./dist/witness-cli.mjs",
      });

      for (const file of [
        "LICENSE",
        "dist/driver.lean",
        "dist/index.mjs",
        "dist/index.d.mts",
        "dist/cli.mjs",
        "dist/cli.d.mts",
        "dist/witness-cli.mjs",
        "dist/witness-cli.d.mts",
      ]) {
        expect(existsSync(join(cliUnpacked, file)), `cli:${file}`).toBe(true);
      }
      expect(existsSync(join(cliUnpacked, "src"))).toBe(false);
      expect(findCoreImports(join(cliUnpacked, "dist"))).toStrictEqual([]);

      for (const [binName, relPath] of Record.toEntries(
        cliManifest.bin ?? {}
      )) {
        const binPath = join(cliUnpacked, relPath);
        expect(existsSync(binPath), binName).toBe(true);
        const mode = statSync(binPath).mode;
        expect((mode & 0o111) !== 0, `${binName} executable`).toBe(true);
        const firstLine = Str.split("\n")(readFileSync(binPath, "utf8"))[0];
        expect(firstLine, `${binName} shebang`).toBe("#!/usr/bin/env node");
      }

      const searchRoots = [CLI_DIR, ROOT];
      for (const dep of Record.keys(cliManifest.dependencies ?? {})) {
        linkExternalDep(dep, searchRoots, consumerNodeModules);
      }
      expect(existsSync(join(consumerNodeModules, "@proofseam/core"))).toBe(
        false
      );

      const cliBin = join(cliUnpacked, cliManifest.bin?.proofseam ?? "");
      const witnessBin = join(
        cliUnpacked,
        cliManifest.bin?.["proofseam-witness"] ?? ""
      );

      const cliHelp = runNode([cliBin, "--help"], consumerDir);
      expect(cliHelp.status, cliHelp.stderr).toBe(0);
      expect(Str.startsWith("proofseam <command>")(cliHelp.stdout)).toBe(true);

      const cliVersion = runNode([cliBin, "--version"], consumerDir);
      expect(cliVersion.status, cliVersion.stderr).toBe(0);
      expect(Str.trim(cliVersion.stdout)).toBe("1.0.3");

      const witnessHelp = runNode([witnessBin, "--help"], consumerDir);
      expect(witnessHelp.status, witnessHelp.stderr).toBe(0);
      expect(
        Str.startsWith("proofseam-witness BASE HEAD")(witnessHelp.stdout)
      ).toBe(true);

      const witnessVersion = runNode([witnessBin, "--version"], consumerDir);
      expect(witnessVersion.status, witnessVersion.stderr).toBe(0);
      expect(Str.trim(witnessVersion.stdout)).toBe("1.0.3");
    } finally {
      rmSync(work, { recursive: true, force: true });
      rmSync(join(CLI_DIR, "dist"), { recursive: true, force: true });
    }
  });

  it("compiles a relocatable native binary via bun build --compile --trim", () => {
    const work = mkdtempSync(join(tmpdir(), "proofseam-native-smoke-"));
    try {
      const bin = join(work, "proofseam");
      const compiled = spawnSync(
        "bun",
        ["run", "compile:native", "--", "--outfile", bin],
        { cwd: CLI_DIR, encoding: "utf8", timeout: 120_000 }
      );
      expect(compiled.status, `${compiled.stdout}${compiled.stderr}`).toBe(0);
      expect(existsSync(bin)).toBe(true);
      expect((statSync(bin).mode & 0o111) !== 0).toBe(true);
      expect(existsSync(join(work, "node_modules"))).toBe(false);

      const help = runBin(bin, ["--help"], work);
      expect(help.status, help.stderr).toBe(0);
      expect(Str.startsWith("proofseam <command>")(help.stdout)).toBe(true);

      const version = runBin(bin, ["--version"], work);
      expect(version.status, version.stderr).toBe(0);
      expect(Str.trim(version.stdout)).toBe("1.0.3");

      const witnessHelp = runBin(bin, ["witness", "--help"], work);
      expect(witnessHelp.status, witnessHelp.stderr).toBe(0);
      expect(
        Str.startsWith("proofseam-witness BASE HEAD")(witnessHelp.stdout)
      ).toBe(true);

      const tsDir = join(work, "ts-fixture");
      mkdirSync(join(tsDir, "src"), { recursive: true });
      writeFileSync(
        join(tsDir, "src", "clean.ts"),
        "export const add = (a: number, b: number) => a + b;\n"
      );
      const analyzed = runBin(bin, ["analyze", "--cwd", tsDir, "--json"], work);
      expect(analyzed.status, analyzed.stderr).toBe(0);
      expect(
        Schema.decodeSync(Schema.fromJsonString(AnalyzeSmokeSchema))(
          analyzed.stdout
        )
      ).toMatchObject({ ok: true, scannedFiles: 1 });

      const rustDir = join(work, "rust-fixture");
      mkdirSync(join(rustDir, "c", "src"), { recursive: true });
      writeFileSync(
        join(rustDir, "c", "Cargo.toml"),
        '[package]\nname = "fixture_ok"\nversion = "0.1.0"\nedition = "2024"\n'
      );
      writeFileSync(
        join(rustDir, "c", "src", "lib.rs"),
        "#![no_std]\n#![forbid(unsafe_code)]\npub fn add(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n"
      );
      const realized = runBin(
        bin,
        ["realize", "audit", "c", "--cwd", rustDir, "--json"],
        work
      );
      expect(realized.status, realized.stderr).toBe(0);
      expect(
        Schema.decodeSync(Schema.fromJsonString(RealizeSmokeSchema))(
          realized.stdout
        )
      ).toMatchObject({
        ok: true,
        crates: [{ crate: "c", verdict: "pass", functions: ["add"] }],
      });

      const base = { count: { min: 0, max: 1_000_000 }, kind: ["a", "b"] };
      const driftOk = runBin(
        bin,
        ["gate", "stateful-drift", "--json"],
        work,
        JSON.stringify({
          kind: "migration",
          seamId: "record",
          base,
          head: { ...base, kind: ["b", "a"] },
          negativeControl: { offset: { count: 1 } },
        })
      );
      expect(driftOk.status, driftOk.stderr).toBe(0);
      expect(
        Schema.decodeSync(Schema.fromJsonString(DriftSmokeSchema))(
          driftOk.stdout
        )
      ).toMatchObject({
        gate: "stateful-drift",
        ok: true,
        verdict: { verdict: "PASS_SEALED" },
        error: null,
      });

      const driftBad = runBin(
        bin,
        ["gate", "stateful-drift", "--json"],
        work,
        JSON.stringify({
          kind: "migration",
          seamId: "record",
          base,
          head: base,
          offset: { count: 1 },
        })
      );
      expect(driftBad.status, driftBad.stderr).toBe(2);
      expect(
        Schema.decodeSync(Schema.fromJsonString(DriftSmokeSchema))(
          driftBad.stdout
        )
      ).toMatchObject({
        gate: "stateful-drift",
        ok: false,
        verdict: { verdict: "IMPL_VIOLATION" },
        error: null,
      });
    } finally {
      rmSync(work, { recursive: true, force: true });
    }
  });
});
