import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, realpathSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  bunPackageEntry,
  bunSolverEntry,
  resolveRuntime,
} from "../../cli/src/runtime.ts";

const cliDir = resolve(dirname(fileURLToPath(import.meta.url)), "../../cli");
const entry = join(cliDir, "src", "cli.ts");

const resolveAsset = (pkg: string, rel: string): string => {
  for (let cur = cliDir; ;) {
    const candidate = join(cur, "node_modules", pkg, rel);
    if (existsSync(candidate)) return realpathSync(candidate);
    const parent = dirname(cur);
    if (parent === cur) throw new Error(`Missing compile asset ${pkg}/${rel}`);
    cur = parent;
  }
};

const parseOutfile = (argv: ReadonlyArray<string>): string => {
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i] ?? "";
    if (arg === "--outfile") {
      const next = argv[i + 1];
      if (next === undefined || next === "")
        throw new Error("Missing value for --outfile");
      return resolve(next);
    }
    if (Str.startsWith("--outfile=")(arg)) {
      const next = Str.slice("--outfile=".length)(arg);
      if (next === "") throw new Error("Missing value for --outfile");
      return resolve(next);
    }
  }
  return join(cliDir, "dist", "proofseam");
};

const outfile = parseOutfile(process.argv.slice(2));
mkdirSync(dirname(outfile), { recursive: true });

const formal = resolveRuntime("@milkenjoyer/formal")("@milkenjoyer/formal/cli");
const solver = resolveRuntime("z3-solver")("z3-solver");
const spock = resolveRuntime("spock-cli")("spock-cli/package.json");
const terminal = resolveRuntime("@effect/ui-opentui")(
  "@effect/ui-opentui/OpenTui"
);
if (realpathSync(bunSolverEntry(formal.file)) !== realpathSync(solver.file))
  throw new Error("Native formal and CLI must bundle the same z3-solver");
if (
  realpathSync(bunPackageEntry("spock-cli/package.json")(formal.file)) !==
  realpathSync(spock.file)
)
  throw new Error("Native formal and CLI must resolve the same spock-cli");
const wasm = join(dirname(solver.file), "z3-built.wasm");
if (!WebAssembly.validate(readFileSync(wasm)))
  throw new Error("Invalid z3-solver z3-built.wasm");
const encodeVersions = S.encodeSync(
  S.fromJsonString(S.Record(S.String, S.NonEmptyString))
);
const versions = {
  "@milkenjoyer/formal": formal.version,
  "spock-cli": spock.version,
  "z3-solver": solver.version,
  "@effect/ui-opentui": terminal.version,
};

const witnessDir = resolve(cliDir, "..", "core", "src", "witness");
const witnessDriverParts = [
  "prelude.lean",
  "tactics.lean",
  "compare.lean",
  "analyzea.lean",
  "analyzeb.lean",
  "gate.lean",
] as const;

const assets = [
  resolveAsset("web-tree-sitter", "web-tree-sitter.wasm"),
  resolveAsset("tree-sitter-rust", "tree-sitter-rust.wasm"),
  wasm,
  realpathSync(join(witnessDir, "driver.lean")),
  ...Arr.map(witnessDriverParts, (part) =>
    realpathSync(join(witnessDir, "driver", part))
  ),
];

const args = [
  "build",
  "--compile",
  "--trim",
  "--minify",
  `--define=PROOFSEAM_NATIVE_VERSIONS=${encodeVersions(versions)}`,
  "--external=@effect/ui-opentui/OpenTuiHost",
  ...Arr.map(assets, (asset) => `--asset=${asset}`),
  "--outfile",
  outfile,
  entry,
];

const res = spawnSync("bun", args, {
  cwd: cliDir,
  stdio: "inherit",
});

if (res.error) throw res.error;
if (res.status !== 0) process.exit(res.status ?? 1);
