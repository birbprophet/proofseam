import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as Sh from "./cli-shared.ts";

export const SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX =
  "Source file size exceeds cap:";

export const readRegularFile = (filePath: string): R.Result<string, string> => {
  const abs = path.resolve(filePath);
  const stRes = R.try({
    try: () => fs.lstatSync(abs, { throwIfNoEntry: false }),
    catch: () => `Unable to read file: ${filePath}`,
  });
  if (R.isFailure(stRes)) return R.fail(stRes.failure);
  const st = stRes.success;
  if (st === undefined || st.isSymbolicLink() || !st.isFile())
    return R.fail(`File is missing or not a regular file: ${filePath}`);
  return R.flatMap(
    R.try({
      try: () => fs.readFileSync(abs),
      catch: () => `Unable to read file: ${filePath}`,
    }),
    (bytes) => Sh.decodeStrictUtf8({ bytes, label: filePath })
  );
};

export const contractGatesFsOps = {
  verifyCwd: (cwd: string): R.Result<string, string> =>
    Sh.verifyUnlinkedPath({
      targetPath: cwd,
      kind: "directory",
      label: "Working directory",
    }),
  resolveConfined: (
    cwd: string,
    relPath: string
  ): R.Result<
    {
      readonly rootCwd: string;
      readonly abs: string;
      readonly parts: ReadonlyArray<string>;
    },
    string
  > => {
    const verifiedCwd = contractGatesFsOps.verifyCwd(cwd);
    if (R.isFailure(verifiedCwd)) return R.fail(verifiedCwd.failure);
    const rootCwd = verifiedCwd.success;
    const abs = path.resolve(rootCwd, relPath);
    const rel = Sh.insideCwd({ cwd: rootCwd, file: abs });
    if (rel === undefined)
      return R.fail(`Workflow path escapes cwd: ${relPath}`);
    return R.succeed({ rootCwd, abs, parts: Str.split(path.sep)(rel) });
  },
  checkConfinedStat: (
    st: fs.Stats | undefined,
    i: number,
    len: number,
    relPath: string,
    maxBytes?: number
  ): string | undefined => {
    if (st === undefined) return `Workflow file missing: ${relPath}`;
    if (st.isSymbolicLink())
      return `Workflow path traverses symlink: ${relPath}`;
    if (i === len - 1 && !st.isFile())
      return `Workflow path is not a regular file: ${relPath}`;
    if (i < len - 1 && !st.isDirectory())
      return `Workflow parent is not a directory: ${relPath}`;
    if (i === len - 1 && maxBytes !== undefined && st.size > maxBytes)
      return `${SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX} ${relPath} (${String(st.size)} bytes > ${String(maxBytes)})`;
    return undefined;
  },
  resolveGovernance: (
    cwd: string,
    file: string
  ): R.Result<
    {
      readonly rootCwd: string;
      readonly abs: string;
      readonly parts: ReadonlyArray<string>;
    },
    C.GovernanceFileStatus
  > => {
    const pathCheck = S.decodeResult(C.GovernanceFilePath)(file);
    if (R.isFailure(pathCheck))
      return R.fail({
        status: "symlink-escape",
        message: `Invalid governance file path: ${file}`,
      });
    const verifiedCwd = contractGatesFsOps.verifyCwd(cwd);
    if (R.isFailure(verifiedCwd))
      return R.fail({ status: "unreadable", message: verifiedCwd.failure });
    const rootCwd = verifiedCwd.success;
    const abs = path.resolve(rootCwd, file);
    const rel = Sh.insideCwd({ cwd: rootCwd, file: abs });
    if (rel === undefined)
      return R.fail({
        status: "symlink-escape",
        message: `Governance file escapes cwd: ${file}`,
      });
    return R.succeed({ rootCwd, abs, parts: Str.split(path.sep)(rel) });
  },
  checkGovernanceStat: (
    st: fs.Stats,
    i: number,
    len: number,
    file: string
  ): C.GovernanceFileStatus | undefined => {
    if (i < len - 1 && !st.isDirectory())
      return {
        status: "unreadable",
        message: `Governance file parent is not a directory: ${file}`,
      };
    if (i === len - 1 && !st.isFile())
      return {
        status: "unreadable",
        message: `Governance file is not a regular file: ${file}`,
      };
    if (i === len - 1 && st.size > C.MAX_GOVERNANCE_FILE_BYTES)
      return {
        status: "oversized",
        message: `Governance file exceeds size cap: ${file} (${String(st.size)} bytes > ${String(C.MAX_GOVERNANCE_FILE_BYTES)})`,
      };
    return undefined;
  },
  readFinalBuffer: (
    abs: string,
    relPath: string,
    maxBytes?: number
  ): R.Result<Buffer, string> =>
    maxBytes !== undefined
      ? contractGatesFsOps.readBoundedFd(abs, relPath, maxBytes)
      : R.try({
          try: () => fs.readFileSync(abs),
          catch: () => `Unable to read workflow file: ${relPath}`,
        }),
  readBoundedFd: (
    abs: string,
    relPath: string,
    maxBytes: number
  ): R.Result<Buffer, string> => {
    const fdRes = R.try({
      try: () => fs.openSync(abs, "r"),
      catch: () => `Unable to read workflow file: ${relPath}`,
    });
    if (R.isFailure(fdRes)) return R.fail(fdRes.failure);
    const fd = fdRes.success;
    const readRes = R.try({
      try: (): R.Result<Buffer, string> => {
        const fst = fs.fstatSync(fd);
        if (!fst.isFile())
          return R.fail(`Workflow path is not a regular file: ${relPath}`);
        if (fst.size > maxBytes)
          return R.fail(
            `${SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX} ${relPath} (${String(fst.size)} bytes > ${String(maxBytes)})`
          );
        const chunks: Array<Buffer> = [];
        let total = 0;
        const chunkSize = 65_536;
        while (total <= maxBytes) {
          const toRead = Math.min(chunkSize, maxBytes + 1 - total);
          const buf = Buffer.allocUnsafe(toRead);
          const n = fs.readSync(fd, buf, 0, toRead, null);
          if (n === 0) break;
          chunks.push(buf.subarray(0, n));
          total += n;
        }
        if (total > maxBytes)
          return R.fail(
            `${SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX} ${relPath} (>${String(maxBytes)} bytes)`
          );
        return R.succeed(Buffer.concat(chunks, total));
      },
      catch: () => `Unable to read workflow file: ${relPath}`,
    });
    R.try(() => fs.closeSync(fd));
    return R.isFailure(readRes) ? R.fail(readRes.failure) : readRes.success;
  },
  readGovernanceFd: (
    abs: string,
    rootCwd: string,
    file: string
  ): C.GovernanceFileStatus => {
    const realRes = R.try({
      try: () => fs.realpathSync.native(abs),
      catch: () => `Unable to resolve governance file: ${file}`,
    });
    if (R.isFailure(realRes))
      return { status: "unreadable", message: realRes.failure };
    if (
      realRes.success !== abs ||
      Sh.insideCwd({ cwd: rootCwd, file: realRes.success }) === undefined
    )
      return {
        status: "symlink-escape",
        message: `Governance file realpath escapes or traverses symlink: ${file}`,
      };
    const openFlags = fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW;
    const fdRes = R.try({
      try: () => fs.openSync(abs, openFlags),
      catch: () => `Unable to open governance file: ${file}`,
    });
    if (R.isFailure(fdRes))
      return { status: "unreadable", message: fdRes.failure };
    const fd = fdRes.success;
    const readRes = R.try({
      try: (): C.GovernanceFileStatus => {
        const fst = fs.fstatSync(fd);
        if (!fst.isFile())
          return {
            status: "unreadable",
            message: `Governance file is not a regular file: ${file}`,
          };
        if (fst.size > C.MAX_GOVERNANCE_FILE_BYTES)
          return {
            status: "oversized",
            message: `Governance file exceeds size cap: ${file} (${String(fst.size)} bytes > ${String(C.MAX_GOVERNANCE_FILE_BYTES)})`,
          };
        const chunks: Array<Buffer> = [];
        let total = 0;
        const chunkSize = 65_536;
        while (total <= C.MAX_GOVERNANCE_FILE_BYTES) {
          const toRead = Math.min(
            chunkSize,
            C.MAX_GOVERNANCE_FILE_BYTES + 1 - total
          );
          const buf = Buffer.allocUnsafe(toRead);
          const n = fs.readSync(fd, buf, 0, toRead, null);
          if (n === 0) break;
          chunks.push(buf.subarray(0, n));
          total += n;
        }
        if (total > C.MAX_GOVERNANCE_FILE_BYTES)
          return {
            status: "oversized",
            message: `Governance file exceeds size cap: ${file} (>${String(C.MAX_GOVERNANCE_FILE_BYTES)} bytes)`,
          };
        const sha256 = C.computeGovernanceSha256(Buffer.concat(chunks, total));
        return { status: "present", sha256 };
      },
      catch: () => `Unable to read governance file: ${file}`,
    });
    R.try(() => fs.closeSync(fd));
    return R.isFailure(readRes)
      ? { status: "unreadable", message: readRes.failure }
      : readRes.success;
  },
  loadLocalFiles: (input: {
    readonly cwd: string;
    readonly workflows: ReadonlyArray<string>;
    readonly listActionFiles: (
      cwd: string,
      dir: string
    ) => ReadonlyArray<string>;
    readonly readConfinedBuffer: (
      cwd: string,
      relPath: string
    ) => R.Result<Buffer, string>;
    readonly readConfinedBytes: (
      cwd: string,
      file: string
    ) => R.Result<string, string>;
  }): Readonly<Record<string, string>> => {
    const {
      cwd,
      listActionFiles,
      readConfinedBuffer,
      readConfinedBytes,
      workflows,
    } = input;
    const readActionAsset = (c: string, file: string) =>
      R.map(readConfinedBuffer(c, file), (bytes) => {
        const text = Sh.decodeStrictUtf8({ bytes, label: file });
        return R.isSuccess(text) && !Str.startsWith("\0")(text.success)
          ? text.success
          : `\0base64:${bytes.toString("base64")}`;
      });
    const namesOf = (c: string, use: C.LocalUse): ReadonlyArray<string> => {
      if (use.kind === "workflow") return [use.path];
      if (use.path !== ".") return listActionFiles(c, use.path);
      for (const name of ["action.yml", "action.yaml"]) {
        const inspected = Sh.inspectUnlinkedPath({
          targetPath: path.join(c, name),
          kind: "file",
          label: name,
        });
        if (R.isFailure(inspected)) return [];
        if (inspected.success !== undefined) return [name];
      }
      return [];
    };
    const files = new Map<string, string>();
    const tried = new Set<string>();
    const docs = Arr.flatMap(workflows, (yaml) => {
      const parsed = C.parseWorkflowYaml(yaml);
      return R.isSuccess(parsed) ? [parsed.success] : [];
    });
    for (let grew = true; grew;) {
      grew = false;
      for (const doc of docs) {
        const known = Rec.fromEntries(files);
        for (const use of C.walkLocalActions({ doc, files: known }).missing) {
          const { kind, path: at } = use;
          if (tried.has(`${kind}:${at}`)) continue;
          tried.add(`${kind}:${at}`);
          const names = new Set(namesOf(cwd, use));
          const loaded = Arr.map([...names], (name) => {
            const base = path.posix.basename(name);
            const manifest =
              kind === "workflow" ||
              base === "Dockerfile" ||
              base === "action.yml" ||
              (base === "action.yaml" &&
                !names.has(
                  path.posix.join(path.posix.dirname(name), "action.yml")
                ));
            const read = manifest ? readConfinedBytes : readActionAsset;
            return [name, read(cwd, name)] as const;
          });
          if (Arr.some(loaded, ([, r]) => R.isFailure(r))) continue;
          for (const [name, content] of loaded)
            if (R.isSuccess(content)) {
              files.set(name, content.success);
              grew = true;
            }
        }
      }
    }
    return Rec.fromEntries(files);
  },
};
