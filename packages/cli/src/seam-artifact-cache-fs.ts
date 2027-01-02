import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { ancErr, lstat, tryFs } from "./cache-fs.ts";
import * as Sh from "./cli-shared.ts";

export interface ArtifactCacheError {
  readonly code: "unsafe-path" | "corrupted" | "invalid-artifact" | "io";
  readonly reason?: C.ArtifactCacheInvalidReason | undefined;
  readonly message: string;
}

const errOf = (
  code: ArtifactCacheError["code"],
  message: string,
  reason?: C.ArtifactCacheInvalidReason
): ArtifactCacheError => ({
  code,
  message,
  ...(reason === undefined ? {} : { reason }),
});

const errno = (e: unknown): string | undefined =>
  Sh.isRec(e) && typeof e["code"] === "string" ? e["code"] : undefined;

const closeFd = (fd: number) => {
  tryFs(() => fs.closeSync(fd));
};

const validateCacheDir = (
  dir: string
): R.Result<string, ArtifactCacheError> => {
  if (!S.is(C.WellFormedString)(dir) || T.includes("\0")(dir))
    return R.fail(
      errOf("unsafe-path", `Invalid cache directory: ${dir}`, "unsafe-path")
    );
  if (A.some(T.split(/[\\/]/u)(dir), (seg) => seg === ".."))
    return R.fail(
      errOf(
        "unsafe-path",
        `Cache directory must not contain '..': ${dir}`,
        "unsafe-path"
      )
    );
  const abs = path.isAbsolute(dir)
    ? path.resolve(dir)
    : path.resolve(
        R.getOrElse(
          tryFs(() => fs.realpathSync(".")),
          () => path.resolve(".")
        ),
        dir
      );
  const anc = ancErr(abs);
  if (anc !== undefined)
    return R.fail(errOf("unsafe-path", anc, "unsafe-path"));
  return R.succeed(abs);
};

const readBytesNoFollow = (
  filePath: string
): R.Result<
  | { readonly _tag: "Ok"; readonly bytes: Uint8Array }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string },
  ArtifactCacheError
> => {
  let fd: number | undefined;
  const res = tryFs(() => {
    fd = fs.openSync(filePath, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
    const st = fs.fstatSync(fd);
    if (!st.isFile()) {
      return {
        _tag: "Unsafe" as const,
        message: `Path is not a regular file: ${filePath}`,
      };
    }
    return { _tag: "Ok" as const, bytes: new Uint8Array(fs.readFileSync(fd)) };
  });
  if (fd !== undefined) closeFd(fd);
  if (R.isSuccess(res)) return R.succeed(res.success);
  const code = errno(res.failure);
  if (code === "ENOENT") return R.succeed({ _tag: "Missing" });
  if (code === "ELOOP" || code === "EISDIR") {
    return R.succeed({
      _tag: "Unsafe",
      message: `Path ${code === "ELOOP" ? "must not be a symlink" : "is not a regular file"}: ${filePath}`,
    });
  }
  return R.fail(
    errOf("io", `Failed to read ${filePath}: ${Sh.causeMsg(res.failure)}`)
  );
};

const ensureCleanDir = (dir: string): R.Result<void, ArtifactCacheError> => {
  const anc1 = ancErr(dir);
  if (anc1 !== undefined)
    return R.fail(errOf("unsafe-path", anc1, "unsafe-path"));
  if (lstat(dir) === undefined) {
    const mk = tryFs(() => fs.mkdirSync(dir, { recursive: true }));
    if (R.isFailure(mk))
      return R.fail(
        errOf("io", `Failed to create ${dir}: ${Sh.causeMsg(mk.failure)}`)
      );
  }
  const anc2 = ancErr(dir);
  if (anc2 !== undefined)
    return R.fail(errOf("unsafe-path", anc2, "unsafe-path"));
  const st = lstat(dir);
  if (st === undefined || st.isSymbolicLink() || !st.isDirectory())
    return R.fail(
      errOf("unsafe-path", `Unsafe cache directory: ${dir}`, "unsafe-path")
    );
  return R.succeed(undefined);
};

const publishAtomicBytes = (input: {
  readonly dir: string;
  readonly target: string;
  readonly stem: string;
  readonly bytes: Uint8Array;
  readonly mode: number;
}): R.Result<"created" | "exists", ArtifactCacheError> => {
  const tmp = path.join(
    input.dir,
    `.${input.stem}.${String(process.pid)}.${randomBytes(8).toString("hex")}.tmp`
  );
  let fd: number | undefined;
  const cleanup = () => {
    if (fd !== undefined) closeFd(fd);
    fd = undefined;
    tryFs(() => fs.rmSync(tmp, { force: true }));
  };
  const written = tryFs(() => {
    fd = fs.openSync(
      tmp,
      fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL,
      input.mode
    );
    let off = 0;
    while (off < input.bytes.byteLength) {
      off += fs.writeSync(fd, input.bytes, off, input.bytes.byteLength - off);
    }
    fs.fsyncSync(fd);
    fs.closeSync(fd);
    fd = undefined;
  });
  if (R.isFailure(written)) {
    cleanup();
    return R.fail(
      errOf(
        "io",
        `Failed to write ${input.target}: ${Sh.causeMsg(written.failure)}`
      )
    );
  }
  const linked = tryFs(() => {
    fs.linkSync(tmp, input.target);
    return "created" as const;
  });
  cleanup();
  if (R.isSuccess(linked)) return R.succeed(linked.success);
  if (errno(linked.failure) === "EEXIST") return R.succeed("exists");
  return R.fail(
    errOf(
      "io",
      `Failed to publish ${input.target}: ${Sh.causeMsg(linked.failure)}`
    )
  );
};

const COW_FALLBACK_ERRNOS = new Set([
  "ENOSYS",
  "EOPNOTSUPP",
  "ENOTSUP",
  "EXDEV",
  "EINVAL",
  "EPERM",
]);

const materializeBlobCow = (input: {
  readonly blobPath: string;
  readonly cwd: string;
  readonly relPath: string;
  readonly expectedSha256: C.Sha256Digest;
  readonly executable: boolean;
}): R.Result<C.MaterializationMode, ArtifactCacheError> => {
  const { blobPath, cwd, executable, expectedSha256, relPath } = input;
  if (!C.isSeamRepoPath(relPath))
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact path escapes repo root: ${relPath}`,
        "unsafe-path"
      )
    );
  const dstPath = path.resolve(cwd, relPath);
  if (Sh.insideCwd({ cwd, file: dstPath }) === undefined)
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact path escapes cwd: ${relPath}`,
        "unsafe-path"
      )
    );
  const dstDir = path.dirname(dstPath);
  const dirOk = ensureCleanDir(dstDir);
  if (R.isFailure(dirOk)) return R.fail(dirOk.failure);
  const dstStat = lstat(dstPath);
  if (dstStat !== undefined && (dstStat.isSymbolicLink() || !dstStat.isFile()))
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact target is a symlink or directory: ${relPath}`,
        "unsafe-path"
      )
    );
  const tmpDst = path.join(
    dstDir,
    `.${path.basename(dstPath)}.${String(process.pid)}.${randomBytes(6).toString("hex")}.tmp`
  );
  const cleanup = () => {
    tryFs(() => fs.rmSync(tmpDst, { force: true }));
  };
  let mode: C.MaterializationMode = "copy";
  const cowTry = tryFs(() => {
    fs.copyFileSync(blobPath, tmpDst, fs.constants.COPYFILE_FICLONE_FORCE);
  });
  if (R.isSuccess(cowTry)) {
    mode = "cow";
  } else {
    const code = errno(cowTry.failure);
    if (code === undefined || !COW_FALLBACK_ERRNOS.has(code)) {
      cleanup();
      return R.fail(
        errOf(
          "io",
          `Failed to CoW copy artifact ${relPath}: ${Sh.causeMsg(cowTry.failure)}`
        )
      );
    }
    const copyTry = tryFs(() => {
      fs.copyFileSync(blobPath, tmpDst, fs.constants.COPYFILE_FICLONE);
    });
    if (R.isFailure(copyTry)) {
      cleanup();
      return R.fail(
        errOf(
          "io",
          `Failed to copy artifact ${relPath}: ${Sh.causeMsg(copyTry.failure)}`
        )
      );
    }
  }
  const verify = readBytesNoFollow(tmpDst);
  if (R.isFailure(verify) || verify.success._tag !== "Ok") {
    cleanup();
    return R.fail(
      errOf(
        "corrupted",
        `Restored artifact unreadable for ${relPath}`,
        "blob-digest-mismatch"
      )
    );
  }
  const actualDigest = C.sha256Digest(verify.success.bytes);
  if (actualDigest !== expectedSha256) {
    cleanup();
    return R.fail(
      errOf(
        "corrupted",
        `Restored artifact digest mismatch for ${relPath}: ${actualDigest} != ${expectedSha256}`,
        "blob-digest-mismatch"
      )
    );
  }
  const perm = tryFs(() => {
    fs.chmodSync(tmpDst, executable ? 0o755 : 0o644);
    fs.renameSync(tmpDst, dstPath);
  });
  if (R.isFailure(perm)) {
    cleanup();
    return R.fail(
      errOf(
        "io",
        `Failed to finalize artifact ${relPath}: ${Sh.causeMsg(perm.failure)}`
      )
    );
  }
  return R.succeed(mode);
};

export const artifactCacheFs = {
  errOf,
  validateCacheDir,
  readBytesNoFollow,
  ensureCleanDir,
  publishAtomicBytes,
  materializeBlobCow,
};
