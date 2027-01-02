import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as R from "effect/Result";

import * as Sh from "./cli-shared.ts";

export interface PreconditionTarget {
  readonly seamId: string | null;
  readonly precondition: C.BuildPrecondition;
}

export interface BuildPreconditionsCheckOutput {
  readonly ok: boolean;
  readonly results: ReadonlyArray<C.PreconditionResult>;
  readonly digestsByPath: ReadonlyMap<string, C.Sha256Digest>;
}

const makeResult = (
  target: PreconditionTarget,
  status: C.PreconditionCheckStatus,
  message: string,
  actualBytes: number | null = null,
  actualSha256: C.Sha256Digest | null = null
): C.PreconditionResult => ({
  id: target.precondition.id,
  seamId: target.seamId,
  path: target.precondition.path,
  kind: target.precondition.kind,
  ok: status === "ok",
  status,
  actualBytes,
  actualSha256,
  message,
  ...(target.precondition.hint === undefined
    ? {}
    : { hint: target.precondition.hint }),
});

const withHint = (msg: string, hint: string | undefined): string =>
  hint === undefined ? msg : `${msg} (hint: ${hint})`;

const checkOnePrecondition = (
  cwd: string,
  target: PreconditionTarget
): C.PreconditionResult => {
  const { precondition: p } = target;
  if (!C.isSeamRepoPath(p.path)) {
    return makeResult(
      target,
      "path-escape",
      withHint(`Precondition path escapes repo root: ${p.path}`, p.hint)
    );
  }
  const abs = path.resolve(cwd, p.path);
  if (Sh.insideCwd({ cwd, file: abs }) === undefined) {
    return makeResult(
      target,
      "path-escape",
      withHint(`Precondition path escapes cwd: ${p.path}`, p.hint)
    );
  }
  const inspected = Sh.inspectUnlinkedPath({
    targetPath: abs,
    kind: "file",
    label: `Precondition ${p.id}`,
  });
  if (R.isFailure(inspected)) {
    const isLink = inspected.failure.includes("symlink");
    return makeResult(
      target,
      isLink ? "symlink" : "not-regular-file",
      withHint(inspected.failure, p.hint)
    );
  }
  if (inspected.success === undefined) {
    return makeResult(
      target,
      "missing",
      withHint(`Missing required ${p.kind} build artifact: ${p.path}`, p.hint)
    );
  }
  let fd: number | undefined;
  const readRes = R.try({
    try: () => {
      fd = fs.openSync(abs, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
      const st = fs.fstatSync(fd);
      if (!st.isFile()) return { kind: "not-file" as const };
      const bytes = new Uint8Array(fs.readFileSync(fd));
      return { kind: "ok" as const, mode: st.mode, bytes };
    },
    catch: (e) => e,
  });
  if (fd !== undefined) {
    const openFd = fd;
    R.try(() => fs.closeSync(openFd));
  }
  if (R.isFailure(readRes)) {
    const code =
      Sh.isRec(readRes.failure) && typeof readRes.failure["code"] === "string"
        ? readRes.failure["code"]
        : undefined;
    if (code === "ENOENT") {
      return makeResult(
        target,
        "missing",
        withHint(`Missing required ${p.kind} build artifact: ${p.path}`, p.hint)
      );
    }
    if (code === "ELOOP") {
      return makeResult(
        target,
        "symlink",
        withHint(
          `Precondition artifact must not be a symlink: ${p.path}`,
          p.hint
        )
      );
    }
    return makeResult(
      target,
      "io-error",
      withHint(
        `Failed to read precondition artifact ${p.path}: ${Sh.causeMsg(readRes.failure)}`,
        p.hint
      )
    );
  }
  if (readRes.success.kind === "not-file") {
    return makeResult(
      target,
      "not-regular-file",
      withHint(`Precondition artifact is not a regular file: ${p.path}`, p.hint)
    );
  }
  const { bytes, mode } = readRes.success;
  const actualSha256 = C.sha256Digest(bytes);
  const actualBytes = bytes.byteLength;
  const requireExec = p.requireExecutable ?? p.kind === "native";
  if (requireExec && (mode & 0o111) === 0) {
    return makeResult(
      target,
      "not-executable",
      withHint(
        `Required executable build artifact is not executable: ${p.path}`,
        p.hint
      ),
      actualBytes,
      actualSha256
    );
  }
  const magic = C.validateArtifactMagicBytes({
    kind: p.kind,
    bytes,
    minBytes: p.minBytes ?? 1,
  });
  if (R.isFailure(magic)) {
    return makeResult(
      target,
      magic.failure.status,
      withHint(`${p.path}: ${magic.failure.message}`, p.hint),
      actualBytes,
      actualSha256
    );
  }
  if (p.sha256 !== undefined && actualSha256 !== p.sha256) {
    return makeResult(
      target,
      "digest-mismatch",
      withHint(
        `Precondition artifact ${p.path} digest ${actualSha256} != expected ${p.sha256}`,
        p.hint
      ),
      actualBytes,
      actualSha256
    );
  }
  return makeResult(
    target,
    "ok",
    `Precondition ${p.id} satisfied (${p.kind}, ${String(actualBytes)} bytes)`,
    actualBytes,
    actualSha256
  );
};

export const checkBuildPreconditions = (input: {
  readonly cwd: string;
  readonly targets: ReadonlyArray<PreconditionTarget>;
}): BuildPreconditionsCheckOutput => {
  const digestsByPath = new Map<string, C.Sha256Digest>();
  const results = A.map(input.targets, (target) => {
    const res = checkOnePrecondition(input.cwd, target);
    if (res.ok && res.actualSha256 !== null)
      digestsByPath.set(res.path, res.actualSha256);
    return res;
  });
  return {
    ok: A.every(results, (r) => r.ok),
    results,
    digestsByPath,
  };
};
