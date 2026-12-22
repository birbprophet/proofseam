import { spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  mkdirSync,
  readFileSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../src/contract/index.ts";
import * as Q from "../src/verifier/nanoda-quorum.ts";

class SelfCheckError extends Schema.TaggedError<
  SelfCheckError,
  { readonly brand: unique symbol }
>()("SelfCheckError", {
  message: Schema.String,
}) {}

const fail = (message: string) => Effect.fail(SelfCheckError.make({ message }));
const exe = process.platform === "win32" ? ".exe" : "";
const root = join(import.meta.dirname, "../../..");
const moduleName = "proofseam.kcheck.level";
const sourceFile = "proofseam/kcheck/level.lean";
const declarations = [
  "Proofseam.KCheck.Level.leq_refl",
  "Proofseam.KCheck.Level.leq_trans",
  "Proofseam.KCheck.Level.leq_zero_left",
  "Proofseam.KCheck.Level.leq_max_left",
  "Proofseam.KCheck.Level.leq_max_right",
] as const;
const allowedAxioms = ["propext", "Classical.choice", "Quot.sound"] as const;
const allowed = new Set<string>(allowedAxioms);
const okSummary =
  /^ok format=3\.[12]\.0 lean=4\.\d+\.\d+ names=\d+ levels=\d+ exprs=\d+ decls=(\d+) axioms=(\d+) defs=\d+ thms=\d+ opaques=\d+ quots=\d+ inductives=\d+ ctors=\d+ recs=\d+$/u;

const isExecutable = (path: string): boolean => {
  if (statSync(path, { throwIfNoEntry: false })?.isFile() !== true)
    return false;
  try {
    accessSync(path, constants.X_OK);
    return true;
  } catch {
    return false;
  }
};

const program = Effect.gen(function* () {
  const elanHome = yield* Config.String("ELAN_HOME").pipe(
    Config.withDefault(join(homedir(), ".elan"))
  );
  const pathEnv = yield* Config.String("PATH").pipe(Config.withDefault(""));
  const toolchain = Str.trim(
    readFileSync(join(root, "lean", "lean-toolchain"), "utf8")
  );
  const toolchainDir = Str.replace(
    ":",
    "---"
  )(Str.replace("/", "--")(toolchain));
  const tcBin = join(elanHome, "toolchains", toolchainDir, "bin");
  const lean = join(tcBin, `lean${exe}`);
  const leanExport = join(tcBin, `leanexport${exe}`);
  if (!isExecutable(lean)) return yield* fail(`Missing Lean binary: ${lean}`);
  if (!isExecutable(leanExport))
    return yield* fail(`Missing leanexport binary: ${leanExport}`);
  const build = spawnSync(
    "cargo",
    [
      "build",
      "--locked",
      "--manifest-path",
      join(root, "rust", "Cargo.toml"),
      "-p",
      "proofseam-kcheck",
    ],
    { cwd: root, encoding: "utf8", maxBuffer: 16 * 1024 * 1024 }
  );
  if (build.error !== undefined)
    return yield* fail(`cargo build failed to start: ${String(build.error)}`);
  if (build.status !== 0)
    return yield* fail(
      `cargo build of proofseam-kcheck failed: ${build.stdout}${build.stderr}`
    );
  const kcheck = join(
    root,
    "rust",
    "target",
    "debug",
    `proofseam-kcheck${exe}`
  );
  if (!isExecutable(kcheck))
    return yield* fail(`Missing proofseam-kcheck binary: ${kcheck}`);
  const fs = yield* FS.FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-kcheck-self-" });
  mkdirSync(join(dir, "proofseam", "kcheck"), { recursive: true });
  const env = {
    ...process.env,
    ELAN_HOME: elanHome,
    PATH: `${tcBin}${delimiter}${pathEnv}`,
    LEAN_NUM_THREADS: "1",
    LEAN_PATH: dir,
  };
  const olean = join(dir, "proofseam", "kcheck", "level.olean");
  const compiled = spawnSync(lean, ["-o", olean, sourceFile], {
    cwd: join(root, "lean"),
    env,
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (compiled.error !== undefined)
    return yield* fail(`lean failed to start: ${String(compiled.error)}`);
  if (compiled.status !== 0 || Str.trim(compiled.stderr) !== "")
    return yield* fail(
      `lean failed (${String(compiled.status)}): ${compiled.stdout}${compiled.stderr}`
    );
  const exported = spawnSync(leanExport, [moduleName, "--", ...declarations], {
    cwd: dir,
    env,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  if (exported.error !== undefined)
    return yield* fail(`leanexport failed to start: ${String(exported.error)}`);
  if (exported.status !== 0 || Str.trim(exported.stderr) !== "")
    return yield* fail(
      `leanexport failed (${String(exported.status)}): ${exported.stderr}`
    );
  const artifact: Q.LeanExportArtifact = {
    payload: exported.stdout,
    expectedDigest: C.sha256Digest(exported.stdout),
  };
  const index = Q.parseLeanExportArtifact({
    artifact,
    collectIndex: false,
  });
  if (index === undefined) return yield* fail("Invalid leanexport artifact");
  const unexpected = Arr.sort(
    Arr.filter(Arr.fromIterable(index.axioms), (a) => !allowed.has(a)),
    Order.String
  );
  if (unexpected.length > 0)
    return yield* fail(`Unexpected axioms: ${Arr.join(unexpected, ", ")}`);
  const exportPath = join(dir, "export.ndjson");
  writeFileSync(exportPath, artifact.payload);
  const checked = spawnSync(
    kcheck,
    [
      "--strict-axioms",
      ...allowedAxioms.flatMap((a) => ["--allow-axiom", a]),
      exportPath,
    ],
    { cwd: dir, encoding: "utf8", maxBuffer: 16 * 1024 * 1024 }
  );
  if (checked.error !== undefined)
    return yield* fail(
      `proofseam-kcheck failed to start: ${String(checked.error)}`
    );
  if (checked.status !== 0)
    return yield* fail(
      `proofseam-kcheck rejected the export (${String(checked.status)}${checked.status === 3 ? " unexpected-axiom" : ""}): ${checked.stdout}${checked.stderr}`
    );
  if (Str.trim(checked.stderr) !== "")
    return yield* fail(`proofseam-kcheck wrote stderr: ${checked.stderr}`);
  const summary = Str.trim(checked.stdout);
  const match = okSummary.exec(summary);
  if (match === null)
    return yield* fail(`Unexpected proofseam-kcheck output: ${summary}`);
  const decls = Number(match[1]);
  const axiomCount = Number(match[2]);
  if (!Number.isSafeInteger(decls) || decls === 0)
    return yield* fail("proofseam-kcheck checked decls=0");
  if (!Number.isSafeInteger(axiomCount) || axiomCount !== index.axioms.size)
    return yield* fail(
      `Axiom count mismatch: summary=${String(axiomCount)} export=${String(index.axioms.size)}`
    );
  const axioms = Arr.sort(Arr.fromIterable(index.axioms), Order.String);
  process.stdout.write(
    `${summary}\nkcheck-self-check: ok module=${moduleName} targets=${String(declarations.length)} decls=${String(decls)} axioms=${axioms.length === 0 ? "none" : Arr.join(axioms, ",")}\n`
  );
}).pipe(Effect.scoped, Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
