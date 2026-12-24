import {
  copyFileSync,
  existsSync,
  mkdirSync,
  realpathSync,
  renameSync,
} from "node:fs";
import { homedir } from "node:os";
import { dirname, isAbsolute, join } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import { ChildProcessSpawner as CPS } from "effect/process";
import * as Result from "effect/Result";
import type * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  assayPins,
  HOST_PLATFORM,
  type LibraryFile,
  linkedComponent,
  linkedLibraryDirectory,
  linkRefusal,
  readAssayLibraries,
  readAssayLibrariesFor,
  readRegularFile,
  unpinnedPlatform,
  verifierLeanDirs,
} from "./assay-libs.ts";
import { execRaw, pickEnv, resolveExecutableIdentity } from "./sandbox.ts";
import {
  type EnvMap,
  fail,
  KERNEL_PIN,
  toErr,
  VerifierError,
} from "./types.ts";

const ASSAY_BUNDLE_DIR = fileURLToPath(new URL("./assay", import.meta.url));
export const ASSAY_BUNDLE_FILES = [
  "lakefile.toml",
  "lake-manifest.json",
  "lean-toolchain",
] as const;
const BUILD_TIMEOUT = "15 minutes";
const BUILD_ENV = [
  "HTTP_PROXY",
  "HTTPS_PROXY",
  "NO_PROXY",
  "http_proxy",
  "https_proxy",
  "no_proxy",
  "SSL_CERT_FILE",
  "SSL_CERT_DIR",
] as const;

const RUNS_FROM_SOURCE = Str.endsWith("/src/verifier/assay-provision.ts")(
  import.meta.url
);

const CACHE_PARTS = ["proofseam", "assay"] as const;

export const assayCacheHome = (env: NodeJS.ProcessEnv): string => {
  const xdg = env.XDG_CACHE_HOME ?? "";
  return isAbsolute(xdg) ? xdg : join(homedir(), ".cache");
};

export const buildEnv = (
  source: NodeJS.ProcessEnv
): readonly [EnvMap, string] => {
  const [picked, elanHome] = pickEnv(source);
  const env: EnvMap = { ...picked, HOME: homedir() };
  for (const key of BUILD_ENV) {
    const value = source[key];
    if (value !== undefined) env[key] = value;
  }
  return [env, elanHome];
};

const lakeBinary = (elanHome: string, searchPath: string | undefined) => {
  const hits = Arr.map(
    [
      { command: join(elanHome, KERNEL_PIN.elanBinDir, "lake") },
      { command: join(elanHome, "bin", "lake") },
      { command: "lake", searchPath },
    ],
    resolveExecutableIdentity
  );
  const hit = Arr.findFirst(hits, Result.isSuccess);
  return hit._tag === "Some"
    ? hit.value.success.path
    : fail({
        msg: `Cannot build Assay: install ${KERNEL_PIN.toolchain} with elan`,
      });
};

const lakeBuildAssay = Effect.fn("lakeBuildAssay")(function* (dir: string) {
  const spawner = yield* CPS.ChildProcessSpawner;
  const [env, elanHome] = buildEnv(process.env);
  const lake = yield* Effect.try({
    try: () => lakeBinary(elanHome, env.PATH),
    catch: toErr(""),
  });
  const { out, err, status } = yield* execRaw({
    s: spawner,
    c0: lake,
    a0: ["build", "--wfail", "Assay"],
    o: { cwd: dir, env },
  }).pipe(Effect.timeout(BUILD_TIMEOUT));
  if (status._tag !== "Exited" || Number(status.code) !== 0)
    return yield* VerifierError.make({
      backend: "lean4",
      moduleName: "",
      code: "process-failed",
      message: `Assay library build failed: ${Str.slice(-2000)(Str.trim(`${out}\n${err}`))}`,
    });
});

export const provisionAssayLibraries = Effect.fn("provisionAssayLibraries")(
  function* <E, R>(input: {
    readonly bundleDir: string;
    readonly cacheHome: string;
    readonly platform: string;
    readonly build: (dir: string) => Effect.Effect<void, E, R>;
  }): Effect.fn.Return<
    ReadonlyArray<LibraryFile>,
    VerifierError,
    R | FS.FileSystem
  > {
    const read = readAssayLibrariesFor(input.platform);
    const pins = assayPins(input.platform);
    if (pins === undefined)
      return yield* toErr("")(unpinnedPlatform(input.platform));
    const attempt = <A>(run: () => A) =>
      Effect.try({ try: run, catch: toErr("") });
    const bundle = yield* attempt(() =>
      Arr.map(ASSAY_BUNDLE_FILES, (name) => [
        name,
        C.sha256Digest(readRegularFile(join(input.bundleDir, name))),
      ])
    );
    const key = Str.replace(
      ":",
      "-"
    )(C.sha256Digest(C.canonicalJson([input.platform, pins, bundle])));
    const cacheRoot = join(input.cacheHome, ...CACHE_PARTS);
    const entry = join(cacheRoot, key);
    const linked = yield* attempt(
      () =>
        linkedComponent({
          base: join(input.cacheHome, CACHE_PARTS[0]),
          parts: [CACHE_PARTS[1], key],
        }) ?? linkedLibraryDirectory(entry)
    );
    if (linked !== undefined) return yield* toErr("")(linkRefusal(linked));
    const cached = read([entry]);
    if (Result.isSuccess(cached)) return cached.success;
    const fs = yield* FS.FileSystem;
    return yield* Effect.scoped(
      Effect.gen(function* () {
        yield* attempt(() =>
          mkdirSync(cacheRoot, { recursive: true, mode: 0o700 })
        );
        const work = yield* fs.makeTempDirectoryScoped({
          directory: cacheRoot,
          prefix: "build-",
        });
        const project = join(work, "project");
        yield* attempt(() => {
          mkdirSync(project);
          for (const name of ASSAY_BUNDLE_FILES)
            copyFileSync(join(input.bundleDir, name), join(project, name));
        });
        yield* input.build(project);
        const built = yield* Effect.fromResult(read([project]));
        yield* attempt(() => {
          if (existsSync(entry)) renameSync(entry, join(work, "stale"));
          renameSync(project, entry);
        }).pipe(
          Effect.catch((e) =>
            Result.isSuccess(read([entry])) ? Effect.void : Effect.fail(e)
          )
        );
        return built;
      })
    ).pipe(Effect.mapError(toErr("")));
  }
);

const loadAssayLibraries = RUNS_FROM_SOURCE
  ? Effect.suspend(() =>
      Effect.fromResult(readAssayLibraries(verifierLeanDirs()))
    )
  : Effect.suspend(() =>
      provisionAssayLibraries({
        bundleDir: ASSAY_BUNDLE_DIR,
        cacheHome: assayCacheHome(process.env),
        platform: HOST_PLATFORM,
        build: lakeBuildAssay,
      })
    );

export const stageAssayLibraries = Effect.fn("stageAssayLibraries")(function* (
  moduleName: string
): Effect.fn.Return<
  string,
  VerifierError,
  CPS.ChildProcessSpawner | FS.FileSystem | Scope.Scope
> {
  const files = yield* loadAssayLibraries.pipe(
    Effect.mapError(toErr(moduleName))
  );
  const fs = yield* FS.FileSystem;
  return yield* Effect.gen(function* () {
    const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-assay-lib-" });
    yield* Effect.forEach(
      files,
      ([path, bytes]) => {
        const dest = join(dir, path);
        return Effect.andThen(
          fs.makeDirectory(dirname(dest), { recursive: true }),
          fs.writeFile(dest, bytes, { flag: "wx", mode: 0o444 })
        );
      },
      { concurrency: 1, discard: true }
    );
    return realpathSync(dir);
  }).pipe(Effect.mapError(toErr(moduleName)));
});
