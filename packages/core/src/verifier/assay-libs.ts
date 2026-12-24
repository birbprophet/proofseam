import {
  closeSync,
  constants,
  existsSync,
  fstatSync,
  lstatSync,
  openSync,
  readdirSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { dirname, join, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { errStr, fail } from "./types.ts";

const ASSAY_LIBRARIES = [
  { name: "assay", root: "Assay" },
  { name: "plausible", root: "Plausible" },
] as const;

type AssayLibrary = (typeof ASSAY_LIBRARIES)[number];

const PLATFORM_PINS: ReadonlyMap<
  string,
  Readonly<Record<AssayLibrary["name"], C.Sha256Digest>>
> = new Map([
  [
    "linux-x64",
    {
      assay:
        "sha256:91bbeb7ba5ac16a0c33c38db136853393057da5d4b445a72a6eb828f16135b9c",
      plausible:
        "sha256:fb8b7a4d8472de744bc3aa36346359bacd79fd1ba6741032677340f079dde375",
    },
  ],
  [
    "darwin-arm64",
    {
      assay:
        "sha256:91bbeb7ba5ac16a0c33c38db136853393057da5d4b445a72a6eb828f16135b9c",
      plausible:
        "sha256:fb8b7a4d8472de744bc3aa36346359bacd79fd1ba6741032677340f079dde375",
    },
  ],
]);

export type LibraryFile = readonly [path: string, bytes: Uint8Array];

const RUNTIME_FILE_RE = /\.(?:olean(?:\.server|\.private)?|ir(?:\.sig)?)$/u;
const READ_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

export const DEFAULT_LEAN_DIR = fileURLToPath(
  new URL("../../../../lean", import.meta.url)
);

const linkedRepoLeanDir = (): ReadonlyArray<string> => {
  const nm = join(dirname(DEFAULT_LEAN_DIR), "node_modules");
  return existsSync(nm) ? [join(dirname(realpathSync(nm)), "lean")] : [];
};

export const verifierLeanDirs = (): ReadonlyArray<string> => [
  DEFAULT_LEAN_DIR,
  ...linkedRepoLeanDir(),
];

const libraryDir = (leanDir: string, { name }: AssayLibrary): string =>
  join(leanDir, ".lake", "packages", name, ".lake", "build", "lib", "lean");

export const linkedComponent = ({
  base,
  parts,
}: {
  readonly base: string;
  readonly parts: ReadonlyArray<string>;
}): string | undefined =>
  Arr.findFirst(
    Arr.map(
      Arr.makeBy(parts.length + 1, (n) => Arr.take(parts, n)),
      (head) => join(base, ...head)
    ),
    (path) =>
      lstatSync(path, { throwIfNoEntry: false })?.isSymbolicLink() === true
  ).pipe(Option.getOrUndefined);

export const linkedLibraryDirectory = (leanDir: string): string | undefined => {
  for (const lib of ASSAY_LIBRARIES) {
    const dir = libraryDir(leanDir, lib);
    const outer = linkedComponent({
      base: leanDir,
      parts: Str.split(sep)(relative(leanDir, dir)),
    });
    if (outer !== undefined) return outer;
    if (!existsSync(dir)) continue;
    for (const entry of readdirSync(dir, {
      recursive: true,
      withFileTypes: true,
    }))
      if (entry.isSymbolicLink() && !RUNTIME_FILE_RE.test(entry.name))
        return join(entry.parentPath, entry.name);
  }
  return undefined;
};

export const linkRefusal = (path: string): string =>
  `Assay library path must not contain a symlink: ${path}`;

const hasLibraries = (leanDir: string): boolean =>
  Arr.every(ASSAY_LIBRARIES, (lib) =>
    existsSync(join(libraryDir(leanDir, lib), `${lib.root}.olean`))
  );

export const readRegularFile = (path: string): Uint8Array => {
  const fd = openSync(path, READ_FLAGS);
  const read = Result.try(() => {
    if (!fstatSync(fd).isFile())
      fail({ msg: `Not a regular library file: ${path}` });
    return readFileSync(fd);
  });
  closeSync(fd);
  return Result.match(read, {
    onFailure: (e) => fail({ msg: errStr(e) }),
    onSuccess: (bytes) => bytes,
  });
};

const readLibrary = (dir: string): ReadonlyArray<LibraryFile> =>
  Arr.map(
    Arr.sort(
      Arr.filter(readdirSync(dir, { recursive: true, encoding: "utf8" }), (f) =>
        RUNTIME_FILE_RE.test(f)
      ),
      Order.String
    ),
    (file) => [Str.replaceAll(sep, "/")(file), readRegularFile(join(dir, file))]
  );

const libraryDigest = (files: ReadonlyArray<LibraryFile>): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson(
      Arr.map(files, ([path, bytes]) => [path, C.sha256Digest(bytes)])
    )
  );

export const assayPins = (platform: string) => PLATFORM_PINS.get(platform);

export const unpinnedPlatform = (platform: string): string =>
  `No pinned Assay and Plausible libraries for platform ${platform}`;

export const readAssayLibrariesFor =
  (platform: string) =>
  (
    leanDirs: ReadonlyArray<string>
  ): Result.Result<ReadonlyArray<LibraryFile>, string> => {
    const pins = PLATFORM_PINS.get(platform);
    if (pins === undefined) return Result.fail(unpinnedPlatform(platform));
    const leanDir = Arr.findFirst(leanDirs, hasLibraries);
    if (leanDir._tag === "None")
      return Result.fail(
        "Assay not built; run lake build --wfail Assay in the verifier's lean/"
      );
    return Result.try({
      try: () => {
        const linked = linkedLibraryDirectory(leanDir.value);
        if (linked !== undefined) fail({ msg: linkRefusal(linked) });
        return Arr.flatMap(ASSAY_LIBRARIES, (library) => {
          const lib = { ...library, digest: pins[library.name] };
          const files = readLibrary(libraryDir(leanDir.value, lib));
          const measured = libraryDigest(files);
          if (measured !== lib.digest)
            fail({
              msg: `Unauthenticated ${lib.root} library: ${measured} != pinned ${lib.digest}`,
            });
          return files;
        });
      },
      catch: errStr,
    });
  };

export const HOST_PLATFORM = `${process.platform}-${process.arch}`;

export const readAssayLibraries = readAssayLibrariesFor(HOST_PLATFORM);

export const shadowsAssayLibrary = (moduleName: string): boolean => {
  const root = Str.toLowerCase(Str.split(".")(moduleName)[0]);
  return Arr.some(ASSAY_LIBRARIES, (lib) => lib.name === root);
};
