import { spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  mkdirSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../src/contract/index.ts";
import * as V from "../src/verifier/index.ts";
import * as Q from "../src/verifier/nanoda-quorum.ts";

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
  if (nanodaBin === undefined || peer === undefined) {
    return yield* fail(
      "Missing external kernel binaries: need nanoda_bin and con-leche (or con-ron) on PATH"
    );
  }
  const fs = yield* FS.FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-ik-smoke-" });
  const cache = yield* Effect.acquireRelease(
    Effect.sync(() => V.makeLeanDriverCache()),
    (c) => Effect.sync(() => c.dispose())
  );
  mkdirSync(join(dir, "ps"), { recursive: true });
  const leanFile = join(dir, "ps", "ok.lean");
  const oleanFile = join(dir, "ps", "ok.olean");
  writeFileSync(leanFile, "theorem t : True := trivial\n");
  const env = {
    ELAN_HOME: elanHome,
    PATH: `${tcBin}${delimiter}${elanBin}${delimiter}${pathEnv}`,
    LEAN_PATH: dir,
  };
  const comp = spawnSync(
    join(tcBin, `lean${exe}`),
    ["-o", oleanFile, leanFile],
    { cwd: dir, env, encoding: "utf8" }
  );
  if (comp.status !== 0) return yield* fail(`lean failed: ${comp.stderr}`);
  const exp = spawnSync(join(tcBin, `leanexport${exe}`), ["ps.ok", "--", "t"], {
    cwd: dir,
    env,
    encoding: "utf8",
  });
  if (exp.status !== 0) return yield* fail(`leanexport failed: ${exp.stderr}`);
  const compareArtifact: Q.LeanExportArtifact = {
    payload: exp.stdout,
    expectedDigest: C.sha256Digest(exp.stdout),
  };
  if (!Q.validateLeanExportArtifact(compareArtifact)) {
    return yield* fail("Invalid leanexport artifact");
  }
  const checkers: ReadonlyArray<V.IndependentKernelChecker> = [
    {
      kind: "nanoda",
      kernelId: "nanoda-1",
      kernelFamily: "nanoda",
      command: nanodaBin,
      tcbLoc: 900,
      jobs: 4,
    },
    {
      kind: peer.kind,
      kernelId: `${peer.kind}-1`,
      kernelFamily: peer.kind,
      command: peer.command,
      tcbLoc: 1200,
      jobs: 4,
    },
  ];
  const sandboxMode: V.SandboxMode =
    process.platform === "darwin" || ciEnv === "true" ? "strict" : "auto";
  const receipt = yield* Effect.flatMap(V.VerifierBackend, (backend) =>
    backend.verifyModule({
      moduleName: "ps.ok",
      specHash: "unpinned",
      sourcePath: "ps/ok.lean",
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
        requireCompare: true,
      }).pipe(Layer.provide(NodeServices.layer))
    )
  );
  const firstClaim = receipt.claims[0];
  if (
    receipt.backend !== "independent-kernel" ||
    firstClaim === undefined ||
    firstClaim.status !== "proven"
  ) {
    return yield* fail(`Unexpected receipt: ${JSON.stringify(receipt)}`);
  }
  process.stdout.write(
    `smoke-kernel-quorum: ok (nanoda + ${peer.kind}, ${firstClaim.evidence})\n`
  );
}).pipe(Effect.scoped, Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
