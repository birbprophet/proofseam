import { spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  mkdirSync,
  readdirSync,
  readFileSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { delimiter, join, resolve } from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as K from "@proofseam/core/verifier/independent-kernel";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

class SmokeError extends Schema.TaggedError<
  SmokeError,
  { readonly brand: unique symbol }
>()("SmokeError", {
  message: Schema.String,
}) {}

const fail = (message: string) => Effect.fail(SmokeError.make({ message }));
const exe = process.platform === "win32" ? ".exe" : "";

const findBinary = (
  name: string,
  dirs: ReadonlyArray<string>
): string | undefined => {
  for (const dir of dirs) {
    if (dir === "") continue;
    const p = join(dir, name);
    if (statSync(p, { throwIfNoEntry: false })?.isFile() !== true) continue;
    try {
      accessSync(p, constants.X_OK);
      return p;
    } catch {
      continue;
    }
  }
  return undefined;
};

const repoRoot = join(import.meta.dirname, "../../..");
const releaseDir = join(repoRoot, "rust", "target", "release");

const rustSourceFiles = (dir: string): Array<string> =>
  readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) return rustSourceFiles(full);
    if (entry.isFile() && Str.endsWith(".rs")(entry.name)) return [full];
    return [];
  });

const productionRustLoc = (dir: string): number =>
  rustSourceFiles(dir).reduce((sum, file) => {
    const lines = Str.split("\n")(readFileSync(file, "utf8"));
    if (lines.at(-1) === "") lines.pop();
    const testAt = lines.findIndex((line) =>
      /^\s*#\[cfg\(test\)\]/u.test(line)
    );
    return sum + (testAt === -1 ? lines.length : testAt);
  }, 0);

const kcheckProductionLoc = () =>
  productionRustLoc(join(repoRoot, "rust", "proofseam-kcheck-core", "src")) +
  productionRustLoc(join(repoRoot, "rust", "proofseam-kcheck", "src"));

const locateKcheck = (pathDirs: ReadonlyArray<string>) =>
  Effect.gen(function* () {
    const dirs = [...pathDirs, releaseDir];
    const found = findBinary(`proofseam-kcheck${exe}`, dirs);
    if (found !== undefined) return resolve(found);
    const build = spawnSync(
      "cargo",
      [
        "build",
        "--release",
        "--locked",
        "--manifest-path",
        join(repoRoot, "rust", "Cargo.toml"),
        "--target-dir",
        join(repoRoot, "rust", "target"),
        "-p",
        "proofseam-kcheck",
      ],
      { cwd: repoRoot, stdio: "inherit" }
    );
    const built = findBinary(`proofseam-kcheck${exe}`, [releaseDir]);
    if (build.status !== 0 || built === undefined) {
      return yield* fail("cargo build of proofseam-kcheck failed");
    }
    return built;
  });

const program = Effect.gen(function* () {
  const elanHome = yield* Config.String("ELAN_HOME").pipe(
    Config.withDefault(join(homedir(), ".elan"))
  );
  const pathEnv = yield* Config.String("PATH").pipe(Config.withDefault(""));
  const ciEnv = yield* Config.String("CI").pipe(Config.withDefault(""));
  const elanBin = join(elanHome, "bin");
  const tcBin = join(elanHome, V.KERNEL_PIN.elanBinDir);
  const dirs = [tcBin, elanBin, ...Str.split(delimiter)(pathEnv)];
  const nanodaBin = findBinary("nanoda_bin", dirs);
  const conLecheBin = findBinary("con-leche", dirs);
  const conRonBin = findBinary("con-ron", dirs);
  let peer:
    | { readonly kind: "con-leche" | "con-ron"; readonly command: string }
    | undefined;
  if (conLecheBin !== undefined) {
    peer = { kind: "con-leche", command: conLecheBin };
  } else if (conRonBin !== undefined) {
    peer = { kind: "con-ron", command: conRonBin };
  }
  if (peer === undefined) {
    return yield* fail(
      "Missing external kernel binary: need con-leche or con-ron on PATH"
    );
  }
  const kcheckBin = yield* locateKcheck(Str.split(delimiter)(pathEnv));
  const fs = yield* FS.FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-ik-smoke-" });
  const cache = yield* Effect.acquireRelease(
    Effect.sync(() => V.makeLeanDriverCache()),
    (c) => Effect.sync(() => c.dispose())
  );
  mkdirSync(join(dir, "ps"), { recursive: true });
  const env = {
    ELAN_HOME: elanHome,
    PATH: `${tcBin}${delimiter}${elanBin}${delimiter}${pathEnv}`,
    LEAN_PATH: dir,
  };
  const exportModule = (name: string, source: string) =>
    Effect.gen(function* () {
      const leanFile = join(dir, "ps", `${name}.lean`);
      const oleanFile = join(dir, "ps", `${name}.olean`);
      writeFileSync(leanFile, source);
      const comp = spawnSync(
        join(tcBin, `lean${exe}`),
        ["-o", oleanFile, leanFile],
        { cwd: dir, env, encoding: "utf8" }
      );
      if (comp.status !== 0) {
        return yield* fail(`lean failed: ${comp.stdout}${comp.stderr}`);
      }
      const exp = spawnSync(
        join(tcBin, `leanexport${exe}`),
        [`ps.${name}`, "--", "t"],
        { cwd: dir, env, encoding: "utf8" }
      );
      if (exp.status !== 0) {
        return yield* fail(`leanexport failed: ${exp.stderr}`);
      }
      const artifact: Q.LeanExportArtifact = {
        payload: exp.stdout,
        expectedDigest: C.sha256Digest(exp.stdout),
      };
      return artifact;
    });
  const good = yield* exportModule("ok", "theorem t : True := trivial\n");
  if (!Q.validateLeanExportArtifact(good)) {
    return yield* fail("Invalid leanexport artifact");
  }
  const forged = yield* exportModule(
    "bad",
    "axiom boom : False\ntheorem t : False := boom\n"
  );
  const kcheckNominalLoc = kcheckProductionLoc();
  const kcheck: K.IndependentKernelBinaryChecker = {
    kind: "proofseam-kcheck",
    kernelId: "proofseam-kcheck-1",
    kernelFamily: "proofseam-kcheck",
    command: kcheckBin,
    nominalLoc: kcheckNominalLoc,
    jobs: 4,
  };
  const checkers: ReadonlyArray<V.IndependentKernelChecker> = [
    kcheck,
    {
      kind: peer.kind,
      kernelId: `${peer.kind}-1`,
      kernelFamily: peer.kind,
      command: peer.command,
      jobs: 4,
    },
    ...(nanodaBin === undefined
      ? []
      : [
          {
            kind: "nanoda" as const,
            kernelId: "nanoda-1",
            kernelFamily: "nanoda",
            command: nanodaBin,
            jobs: 4,
          },
        ]),
  ];
  const sandboxMode: V.SandboxMode =
    process.platform === "darwin" || ciEnv === "true" ? "strict" : "auto";
  const verify = (name: string, compareArtifact?: Q.LeanExportArtifact) =>
    Effect.flatMap(V.VerifierBackend, (backend) =>
      backend.verifyModule({
        moduleName: `ps.${name}`,
        specHash: "unpinned",
        sourcePath: `ps/${name}.lean`,
      })
    ).pipe(
      Effect.provide(
        V.makeIndependentKernelVerifierLayer({
          projectDir: dir,
          workspaceDir: dir,
          sandboxMode,
          driverCache: cache,
          checkers,
          compareArtifact,
          requireCompare: compareArtifact !== undefined,
        }).pipe(Layer.provide(NodeServices.layer))
      )
    );
  const receipt = yield* verify("ok", good);
  const firstClaim = receipt.claims[0];
  if (
    receipt.backend !== "independent-kernel" ||
    receipt.deBruijnBudgetLoc !== C.DEFAULT_DE_BRUIJN_BUDGET_LOC ||
    receipt.tcbLoc > receipt.deBruijnBudgetLoc ||
    firstClaim === undefined ||
    firstClaim.status !== "proven" ||
    !firstClaim.evidence.includes(
      `checkerNominalLoc=proofseam-kcheck-1:${String(kcheckNominalLoc)}`
    )
  ) {
    return yield* fail(`Unexpected receipt: ${JSON.stringify(receipt)}`);
  }
  const rejected = yield* Effect.result(verify("bad"));
  if (
    rejected._tag === "Success" ||
    rejected.failure.code !== "unexpected-axiom" ||
    !rejected.failure.message.includes("boom")
  ) {
    return yield* fail(
      `Forged axiom not rejected: ${JSON.stringify(rejected)}`
    );
  }
  const forgedPath = join(dir, "forged.ndjson");
  writeFileSync(forgedPath, forged.payload);
  const direct = spawnSync(
    kcheck.command,
    K.checkerArgs({
      ch: kcheck,
      dir,
      index: 0,
      exportPath: forgedPath,
      threads: V.LEAN_THREADS,
    }),
    { cwd: dir, encoding: "utf8" }
  );
  const vote = K.parseOut({
    kind: kcheck.kind,
    code: direct.status ?? -1,
    raw: direct.stdout,
    stderr: direct.stderr,
    dig: forged.expectedDigest,
    axioms: ["boom"],
  });
  if (direct.status !== 3 || vote.detail !== "unexpected-axiom") {
    return yield* fail(
      `proofseam-kcheck did not reject the forged axiom: exit ${String(direct.status)} ${direct.stderr}`
    );
  }
  const names = checkers.map((c) => c.kind).join(" + ");
  process.stdout.write(
    `smoke-kernel-quorum: ok (${names}, ${firstClaim.evidence})\nsmoke-kernel-quorum: forged axiom rejected (backend ${rejected.failure.code}; kcheck exit ${String(direct.status)}: ${direct.stderr.trim()})\n`
  );
}).pipe(Effect.scoped, Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
