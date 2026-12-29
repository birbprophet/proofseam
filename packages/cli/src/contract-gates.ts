import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as Sh from "./cli-shared.ts";

const encGate = S.encodeEffect(S.fromJsonString(Sh.GateReport));
const encReceipt = S.encodeSync(S.fromJsonString(C.VerificationReceipt));
const encStatements = S.encodeSync(S.fromJsonString(V.StatementInspectReport));
const encImmutability = S.encodeEffect(
  S.fromJsonString(V.StatementImmutabilityVerdict)
);
const encImmutabilityRefusal = S.encodeEffect(
  S.fromJsonString(Sh.VerifyImmutabilityRefusal)
);

const ObservedList = S.Array(C.ObservedInvariant);

const readRegularFile = (filePath: string): R.Result<string, string> => {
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

export const readUnlinkedFile = (
  filePath: string
): R.Result<string, string> => {
  const abs = path.resolve(filePath);
  const parent = Sh.verifyUnlinkedPath({
    targetPath: path.dirname(abs),
    kind: "directory",
    label: "Parent",
  });
  return R.isSuccess(parent)
    ? readRegularFile(abs)
    : R.fail(`Parent is missing or not a real directory: ${filePath}`);
};

const SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX = "Source file size exceeds cap:";

const readConfinedBuffer = (
  cwd: string,
  relPath: string,
  maxBytes?: number
): R.Result<Buffer, string> => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd)) return R.fail(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const abs = path.resolve(rootCwd, relPath);
  const rel = Sh.insideCwd({ cwd: rootCwd, file: abs });
  if (rel === undefined) return R.fail(`Workflow path escapes cwd: ${relPath}`);
  const parts = Str.split(path.sep)(rel);
  let cur = rootCwd;
  for (let i = 0; i < parts.length; i += 1) {
    cur = path.join(cur, parts[i] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to read workflow file: ${relPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const st = stRes.success;
    if (st === undefined) return R.fail(`Workflow file missing: ${relPath}`);
    if (st.isSymbolicLink())
      return R.fail(`Workflow path traverses symlink: ${relPath}`);
    if (i === parts.length - 1 && !st.isFile())
      return R.fail(`Workflow path is not a regular file: ${relPath}`);
    if (i < parts.length - 1 && !st.isDirectory())
      return R.fail(`Workflow parent is not a directory: ${relPath}`);
    if (i === parts.length - 1 && maxBytes !== undefined && st.size > maxBytes)
      return R.fail(
        `${SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX} ${relPath} (${String(st.size)} bytes > ${String(maxBytes)})`
      );
  }
  if (maxBytes !== undefined) {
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
  }
  return R.try({
    try: () => fs.readFileSync(abs),
    catch: () => `Unable to read workflow file: ${relPath}`,
  });
};

type BoundedConfinedRead =
  | { readonly _tag: "ok"; readonly content: string }
  | { readonly _tag: "oversized"; readonly message: string }
  | { readonly _tag: "unreadable" };

const readBoundedConfinedFile = ({
  cwd,
  file,
  maxBytes,
}: {
  readonly cwd: string;
  readonly file: string;
  readonly maxBytes: number;
}): BoundedConfinedRead => {
  const buf = readConfinedBuffer(cwd, file, maxBytes);
  if (R.isFailure(buf)) {
    return Str.startsWith(SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX)(buf.failure)
      ? { _tag: "oversized", message: buf.failure }
      : { _tag: "unreadable" };
  }
  const text = Sh.decodeStrictUtf8({ bytes: buf.success, label: file });
  return R.isSuccess(text)
    ? { _tag: "ok", content: text.success }
    : { _tag: "unreadable" };
};

const readConfinedBytes = (cwd: string, file: string) =>
  R.flatMap(readConfinedBuffer(cwd, file), (bytes) =>
    Sh.decodeStrictUtf8({ bytes, label: file })
  );

export const readConfinedFile = ({
  cwd,
  file,
}: {
  readonly cwd: string;
  readonly file: string;
}): R.Result<string, string> => readConfinedBytes(cwd, file);

const MAX_ACTION_FILES = 5000;
const listActionFiles = (cwd: string, dir: string): ReadonlyArray<string> => {
  const directory = Sh.verifyUnlinkedPath({
    targetPath: path.resolve(cwd, dir),
    kind: "directory",
    label: "Action",
  });
  if (
    R.isFailure(directory) ||
    Sh.insideCwd({ cwd, file: directory.success }) === undefined
  )
    return [];
  const found: Array<string> = [];
  const queue = [dir];
  for (let next = queue.pop(); next !== undefined; next = queue.pop()) {
    const current = next;
    const entries = R.try(() =>
      fs.readdirSync(path.join(cwd, current), { withFileTypes: true })
    );
    if (R.isFailure(entries)) return [];
    for (const entry of entries.success) {
      const file = `${current}/${entry.name}`;
      if (entry.isDirectory()) queue.push(file);
      else if (entry.isFile() && found.length < MAX_ACTION_FILES)
        found.push(file);
      else return [];
    }
  }
  return found;
};

const readActionAsset = (cwd: string, file: string) =>
  R.map(readConfinedBuffer(cwd, file), (bytes) => {
    const text = Sh.decodeStrictUtf8({ bytes, label: file });
    return R.isSuccess(text) && !Str.startsWith("\0")(text.success)
      ? text.success
      : `\0base64:${bytes.toString("base64")}`;
  });

const namesOf = (cwd: string, use: C.LocalUse): ReadonlyArray<string> => {
  if (use.kind === "workflow") return [use.path];
  if (use.path !== ".") return listActionFiles(cwd, use.path);
  for (const name of ["action.yml", "action.yaml"]) {
    const inspected = Sh.inspectUnlinkedPath({
      targetPath: path.join(cwd, name),
      kind: "file",
      label: name,
    });
    if (R.isFailure(inspected)) return [];
    if (inspected.success !== undefined) return [name];
  }
  return [];
};

export const loadLocalFiles = ({
  cwd,
  workflows,
}: {
  readonly cwd: string;
  readonly workflows: ReadonlyArray<string>;
}): Readonly<Record<string, string>> => {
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
};

export const readGovernanceFileStatus = ({
  cwd,
  file,
}: {
  readonly cwd: string;
  readonly file: string;
}): C.GovernanceFileStatus => {
  const pathCheck = S.decodeResult(C.GovernanceFilePath)(file);
  if (R.isFailure(pathCheck))
    return {
      status: "symlink-escape",
      message: `Invalid governance file path: ${file}`,
    };
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return { status: "unreadable", message: verifiedCwd.failure };
  const rootCwd = verifiedCwd.success;
  const abs = path.resolve(rootCwd, file);
  const rel = Sh.insideCwd({ cwd: rootCwd, file: abs });
  if (rel === undefined)
    return {
      status: "symlink-escape",
      message: `Governance file escapes cwd: ${file}`,
    };
  const parts = Str.split(path.sep)(rel);
  let curPath = rootCwd;
  for (let i = 0; i < parts.length; i += 1) {
    curPath = path.join(curPath, parts[i] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(curPath, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect governance file: ${file}`,
    });
    if (R.isFailure(stRes))
      return { status: "unreadable", message: stRes.failure };
    const st = stRes.success;
    if (st === undefined) return { status: "missing" };
    if (st.isSymbolicLink())
      return {
        status: "symlink-escape",
        message: `Governance file path traverses symlink: ${file}`,
      };
    if (i < parts.length - 1 && !st.isDirectory())
      return {
        status: "unreadable",
        message: `Governance file parent is not a directory: ${file}`,
      };
    if (i === parts.length - 1 && !st.isFile())
      return {
        status: "unreadable",
        message: `Governance file is not a regular file: ${file}`,
      };
    if (i === parts.length - 1 && st.size > C.MAX_GOVERNANCE_FILE_BYTES)
      return {
        status: "oversized",
        message: `Governance file exceeds size cap: ${file} (${String(st.size)} bytes > ${String(C.MAX_GOVERNANCE_FILE_BYTES)})`,
      };
  }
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
};

export const evaluateLockOnDisk = ({
  cwd,
  input,
}: {
  readonly cwd: string;
  readonly input: C.ContractLockGateInput;
}): C.ContractLockVerdict => {
  const checked = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(checked))
    return makeContractFailVerdict(
      "invalid-manifest",
      "<cwd>",
      checked.failure
    );
  const workflows = new Map(Rec.toEntries(input.workflows ?? {}));
  for (const rule of input.manifest.workflows) {
    if (workflows.has(rule.path)) continue;
    const content = readConfinedFile({ cwd, file: rule.path });
    if (R.isSuccess(content)) workflows.set(rule.path, content.success);
  }
  const named = Arr.dedupe(
    Arr.flatMap(
      [...input.manifest.invariants, ...(input.observedInvariants ?? [])],
      ({ sourcePath }) => (sourcePath === undefined ? [] : [sourcePath])
    )
  );
  const govStatuses = new Map<string, C.GovernanceFileStatus>();
  for (const entry of input.manifest.governanceFiles ?? []) {
    govStatuses.set(
      entry.path,
      readGovernanceFileStatus({ cwd, file: entry.path })
    );
  }
  const {
    governanceFileContents: _ignoredContents,
    governanceFileStatuses: _ignoredStatuses,
    ...restInput
  } = input;
  return C.evaluateContractLock({
    ...restInput,
    workflows: Rec.fromEntries(workflows),
    localFiles: loadLocalFiles({ cwd, workflows: [...workflows.values()] }),
    sourcePaths: Arr.filter(named, (file) =>
      R.isSuccess(readConfinedBytes(cwd, file))
    ),
    ...(input.manifest.governanceFiles === undefined
      ? {}
      : { governanceFileStatuses: Rec.fromEntries(govStatuses) }),
  });
};

export const readObserved = (
  file: string
): R.Result<
  ReadonlyArray<C.ObservedInvariant>,
  readonly [C.ContractLockViolationCode, string]
> => {
  const raw = readUnlinkedFile(file);
  if (R.isFailure(raw))
    return R.fail(["locked-invariant-missing", raw.failure]);
  const json = C.parseStrictJson(raw.success);
  if (R.isFailure(json))
    return R.fail(["invalid-manifest", json.failure.message]);
  const decoded = S.decodeUnknownResult(ObservedList)(json.success, Sh.STRICT);
  return R.isFailure(decoded)
    ? R.fail([
        "invalid-manifest",
        `Invalid observed invariants: ${decoded.failure.message}`,
      ])
    : R.succeed(decoded.success);
};

const finishStructuredGate = (
  gate: "immutability" | "contract-lock",
  ok: boolean,
  verdict: unknown
) => {
  const rep: Sh.GateReport = {
    tool: "proofseam",
    command: "gate",
    gate,
    ok,
    verdict,
    error: null,
  };
  return encGate(rep).pipe(
    E.mapBoth({
      onFailure: (e) => Sh.fail({ code: "encode", message: String(e) }),
      onSuccess: (output) => ({
        output,
        exitCode: ok ? 0 : 2,
        gate: rep,
      }),
    })
  );
};

const makeImmutabilityFailVerdict = (
  code: V.StatementImmutabilityViolationCode,
  moduleName: string,
  message: string
): V.StatementImmutabilityVerdict => {
  const violations: ReadonlyArray<V.StatementImmutabilityFinding> = [
    { code, moduleName, message },
  ];
  const verdictDigest = C.digestOf("statement-immutability-verdict/1", [
    V.STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
    false,
    [],
    [],
    [],
    [],
    [[code, moduleName, "", message]],
    [],
    [],
  ]);
  return {
    schemaVersion: V.STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
    accepted: false,
    modulesCompared: [],
    preservedTheorems: [],
    addedTheorems: [],
    strengthenedTheorems: [],
    violations,
    baseReceiptDigests: [],
    headReceiptDigests: [],
    verdictDigest,
  };
};

const makeContractFailVerdict = (
  code: C.ContractLockViolationCode,
  target: string,
  message: string
): C.ContractLockVerdict => {
  const violations: ReadonlyArray<C.ContractLockFinding> = [
    { code, target, message },
  ];
  const verdictDigest = C.digestOf("contract-lock-verdict/1", [
    C.CONTRACT_LOCK_SCHEMA_VERSION,
    false,
    null,
    null,
    [],
    [],
    [[code, target, "", message]],
  ]);
  return {
    schemaVersion: C.CONTRACT_LOCK_SCHEMA_VERSION,
    accepted: false,
    checkedWorkflows: [],
    checkedInvariants: [],
    violations,
    verdictDigest,
  };
};

const decDigest = S.decodeResult(C.Sha256Digest);

const buildPinnedDigests = (input: {
  readonly closureDigest: string | undefined;
  readonly patchDigest: string | undefined;
}): R.Result<
  V.StatementImmutabilityPin | undefined,
  V.StatementImmutabilityVerdict
> => {
  if (input.closureDigest === undefined && input.patchDigest === undefined)
    return R.succeed(undefined);
  let closure: C.Sha256Digest | undefined;
  if (input.closureDigest !== undefined) {
    const rawClosure = input.closureDigest;
    const dec = decDigest(rawClosure);
    if (R.isFailure(dec)) {
      return R.fail(
        makeImmutabilityFailVerdict(
          "unverified-digest-pin",
          "<pin>",
          `Invalid --closure-digest: ${rawClosure}`
        )
      );
    }
    closure = dec.success;
  }
  let patch: C.Sha256Digest | undefined;
  if (input.patchDigest !== undefined) {
    const rawPatch = input.patchDigest;
    const dec = decDigest(rawPatch);
    if (R.isFailure(dec)) {
      return R.fail(
        makeImmutabilityFailVerdict(
          "unverified-digest-pin",
          "<pin>",
          `Invalid --patch-digest: ${rawPatch}`
        )
      );
    }
    patch = dec.success;
  }
  return R.succeed({
    ...(closure === undefined ? {} : { closureDigest: closure }),
    ...(patch === undefined ? {} : { patchDigest: patch }),
  });
};

export type ImmutabilitySource =
  | { readonly _tag: "Envelope"; readonly input: string | undefined }
  | {
      readonly _tag: "Receipts";
      readonly basePath: string | undefined;
      readonly headPath: string | undefined;
      readonly baseStmtPath: string | undefined;
      readonly headStmtPath: string | undefined;
      readonly closureDigest: string | undefined;
      readonly patchDigest: string | undefined;
    };

export const executeImmutabilityGate = (source: ImmutabilitySource) =>
  E.gen(function* () {
    if (source._tag === "Envelope") {
      const raw = yield* Sh.readGateInput(source.input);
      const verdict = R.isFailure(raw)
        ? makeImmutabilityFailVerdict("missing-receipt", "<input>", raw.failure)
        : V.evaluateStatementImmutabilityJson(raw.success);
      return yield* finishStructuredGate(
        "immutability",
        verdict.accepted,
        verdict
      );
    }
    const { basePath, headPath, baseStmtPath, headStmtPath } = source;
    const { closureDigest, patchDigest } = source;

    if (basePath === undefined || headPath === undefined) {
      const verdict = makeImmutabilityFailVerdict(
        "missing-receipt",
        "<receipt>",
        "Both --base-receipt and --head-receipt are required"
      );
      return yield* finishStructuredGate("immutability", false, verdict);
    }

    const pinRes = buildPinnedDigests({ closureDigest, patchDigest });
    if (R.isFailure(pinRes))
      return yield* finishStructuredGate("immutability", false, pinRes.failure);

    const bRaw = readUnlinkedFile(basePath);
    if (R.isFailure(bRaw)) {
      const verdict = makeImmutabilityFailVerdict(
        "missing-receipt",
        "<base-receipt>",
        bRaw.failure
      );
      return yield* finishStructuredGate("immutability", false, verdict);
    }
    const hRaw = readUnlinkedFile(headPath);
    if (R.isFailure(hRaw)) {
      const verdict = makeImmutabilityFailVerdict(
        "missing-receipt",
        "<head-receipt>",
        hRaw.failure
      );
      return yield* finishStructuredGate("immutability", false, verdict);
    }

    let baseStatementsJson: string | undefined;
    if (baseStmtPath !== undefined) {
      const r = readUnlinkedFile(baseStmtPath);
      if (R.isFailure(r)) {
        const verdict = makeImmutabilityFailVerdict(
          "missing-receipt",
          "<base-statements>",
          r.failure
        );
        return yield* finishStructuredGate("immutability", false, verdict);
      }
      baseStatementsJson = r.success;
    }

    let headStatementsJson: string | undefined;
    if (headStmtPath !== undefined) {
      const r = readUnlinkedFile(headStmtPath);
      if (R.isFailure(r)) {
        const verdict = makeImmutabilityFailVerdict(
          "missing-receipt",
          "<head-statements>",
          r.failure
        );
        return yield* finishStructuredGate("immutability", false, verdict);
      }
      headStatementsJson = r.success;
    }

    const verdict = V.compareReceiptJsonPair({
      baseReceiptJson: bRaw.success,
      headReceiptJson: hRaw.success,
      baseStatementsJson,
      headStatementsJson,
      pinned: pinRes.success,
    });
    return yield* finishStructuredGate(
      "immutability",
      verdict.accepted,
      verdict
    );
  });

export const verifyAgainstBaseReceipt = (input: {
  readonly baseReceiptPath: string;
  readonly baseStatementsPath?: string | undefined;
  readonly headReceipt: C.VerificationReceipt;
  readonly headStatements?: V.StatementInspectReport | undefined;
  readonly closureDigest?: string | undefined;
  readonly patchDigest?: string | undefined;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const pinRes = buildPinnedDigests({
      closureDigest: input.closureDigest,
      patchDigest: input.patchDigest,
    });
    let verdict: V.StatementImmutabilityVerdict;
    if (R.isFailure(pinRes)) {
      verdict = pinRes.failure;
    } else {
      const bRaw = readUnlinkedFile(input.baseReceiptPath);
      if (R.isFailure(bRaw)) {
        verdict = makeImmutabilityFailVerdict(
          "missing-receipt",
          "<base-receipt>",
          bRaw.failure
        );
      } else {
        let baseStatementsJson: string | undefined;
        let stmtErr: string | undefined;
        if (input.baseStatementsPath !== undefined) {
          const sRaw = readUnlinkedFile(input.baseStatementsPath);
          if (R.isFailure(sRaw)) stmtErr = sRaw.failure;
          else baseStatementsJson = sRaw.success;
        }
        if (stmtErr !== undefined) {
          verdict = makeImmutabilityFailVerdict(
            "missing-receipt",
            "<base-statements>",
            stmtErr
          );
        } else {
          verdict = V.compareReceiptJsonPair({
            baseReceiptJson: bRaw.success,
            headReceiptJson: encReceipt(input.headReceipt),
            baseStatementsJson,
            headStatementsJson:
              input.headStatements === undefined
                ? undefined
                : encStatements(input.headStatements),
            pinned: pinRes.success,
          });
        }
      }
    }
    const summary = `immutability violation: ${Arr.join(
      Arr.map(verdict.violations, (v) => `[${v.code}] ${v.message}`),
      "; "
    )}`;
    if (input.json) {
      const encoded = verdict.accepted
        ? encImmutability(verdict)
        : encImmutabilityRefusal({
            ...verdict,
            accepted: false,
            ok: false,
            error: { code: "refused", message: summary },
          });
      const output = yield* encoded.pipe(
        E.mapError((e) => Sh.fail({ code: "encode", message: String(e) }))
      );
      return { output, exitCode: verdict.accepted ? 0 : 2 };
    }
    if (verdict.accepted) {
      return {
        output: `verify: ${input.headReceipt.moduleName} immutability preserved (${String(verdict.preservedTheorems.length)} preserved, ${String(verdict.addedTheorems.length)} added, ${String(verdict.strengthenedTheorems.length)} strengthened)`,
        exitCode: 0,
      };
    }
    return {
      output: `verify: ${summary}`,
      exitCode: 2,
    };
  });

export type ContractLockSource =
  | { readonly _tag: "Envelope"; readonly input: string | undefined }
  | {
      readonly _tag: "Manifest";
      readonly manifestPath: string | undefined;
      readonly baseManifestPath: string | undefined;
      readonly observedPath: string | undefined;
    };

export const executeContractLockGate = ({
  source,
  cwd,
}: {
  readonly source: ContractLockSource;
  readonly cwd: string;
}) =>
  E.gen(function* () {
    if (source._tag === "Envelope") {
      const raw = yield* Sh.readGateInput(source.input);
      if (R.isFailure(raw)) {
        const verdict = makeContractFailVerdict(
          "invalid-manifest",
          "<input>",
          raw.failure
        );
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      const parsed = C.parseStrictJson(raw.success);
      if (R.isFailure(parsed)) {
        const verdict = makeContractFailVerdict(
          "invalid-manifest",
          "<input>",
          parsed.failure.message
        );
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      if (Sh.isRec(parsed.success)) {
        const manifestEntry = Arr.findFirst(
          Rec.toEntries(parsed.success),
          ([key]) => key === "manifest"
        );
        const rawManifest =
          manifestEntry._tag === "Some" ? manifestEntry.value[1] : undefined;
        const dupGovernance = C.duplicateGovernanceFindings(rawManifest);
        if (dupGovernance.length > 0) {
          const verdict = C.evaluateContractLockJson(raw.success);
          return yield* finishStructuredGate("contract-lock", false, verdict);
        }
      }
      const decoded = S.decodeUnknownResult(C.ContractLockGateInput)(
        parsed.success,
        Sh.STRICT
      );
      if (R.isFailure(decoded)) {
        const verdict = makeContractFailVerdict(
          "invalid-manifest",
          "<input>",
          `Invalid contract-lock gate input: ${decoded.failure.message}`
        );
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      const verdict = evaluateLockOnDisk({ cwd, input: decoded.success });
      return yield* finishStructuredGate(
        "contract-lock",
        verdict.accepted,
        verdict
      );
    }
    const { manifestPath, baseManifestPath, observedPath } = source;

    if (manifestPath === undefined) {
      const verdict = makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        "--manifest is required when using manifest flags"
      );
      return yield* finishStructuredGate("contract-lock", false, verdict);
    }

    const mRaw = readUnlinkedFile(manifestPath);
    if (R.isFailure(mRaw)) {
      const verdict = makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        mRaw.failure
      );
      return yield* finishStructuredGate("contract-lock", false, verdict);
    }
    const manifestDec = C.decodeContractLockManifestJson(mRaw.success);
    if (R.isFailure(manifestDec)) {
      const verdict = makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        manifestDec.failure
      );
      return yield* finishStructuredGate("contract-lock", false, verdict);
    }

    let baseManifest: C.ContractLockManifest | undefined;
    if (baseManifestPath !== undefined) {
      const bmRaw = readUnlinkedFile(baseManifestPath);
      if (R.isFailure(bmRaw)) {
        const verdict = makeContractFailVerdict(
          "invalid-manifest",
          "<base-manifest>",
          bmRaw.failure
        );
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      const baseDec = C.decodeContractLockManifestJson(bmRaw.success);
      if (R.isFailure(baseDec)) {
        const verdict = makeContractFailVerdict(
          "invalid-manifest",
          "<base-manifest>",
          baseDec.failure
        );
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      baseManifest = baseDec.success;
    }

    let observedInvariants: ReadonlyArray<C.ObservedInvariant> | undefined;
    if (observedPath !== undefined) {
      const observed = readObserved(observedPath);
      if (R.isFailure(observed)) {
        const [code, message] = observed.failure;
        const verdict = makeContractFailVerdict(code, "<observed>", message);
        return yield* finishStructuredGate("contract-lock", false, verdict);
      }
      observedInvariants = observed.success;
    }

    const verdict = evaluateLockOnDisk({
      cwd,
      input: {
        manifest: manifestDec.success,
        ...(baseManifest === undefined ? {} : { baseManifest }),
        ...(observedInvariants === undefined ? {} : { observedInvariants }),
      },
    });
    return yield* finishStructuredGate(
      "contract-lock",
      verdict.accepted,
      verdict
    );
  });

export const evaluateSeamManifestOnDisk = ({
  cwd,
  raw,
  baseManifestPath,
}: {
  readonly cwd: string;
  readonly raw: string;
  readonly baseManifestPath: string | undefined;
}): C.SeamRatchetVerdict => {
  const checked = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(checked)) return C.refuseSeamRatchet(checked.failure);
  const request = C.decodeSeamRatchetRequestJson(raw);
  if (R.isFailure(request)) return C.refuseSeamRatchet(request.failure);
  if (baseManifestPath !== undefined) {
    const base = R.flatMap(
      readUnlinkedFile(baseManifestPath),
      C.decodeSeamManifestJson
    );
    if (R.isFailure(base))
      return C.refuseSeamRatchet(`Base manifest: ${base.failure}`);
    const { anchor } = request.success;
    if (
      anchor._tag !== "baseManifest" ||
      C.computeSeamManifestDigest(anchor.manifest) !==
        C.computeSeamManifestDigest(base.success)
    )
      return C.refuseSeamRatchet(
        "The input anchor is not the manifest given by --base-manifest"
      );
  }
  return C.evaluateSeamRatchet({
    request: request.success,
    sources: Arr.map(
      C.seamSourcePaths(request.success.manifest),
      (file): C.SeamSource => ({
        path: file,
        content: R.getOrElse(readConfinedFile({ cwd, file }), () => null),
      })
    ),
  });
};

export const evaluateRefinementPreconditionOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.RefinementPreconditionVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseRefinementPrecondition(verifiedCwd.failure);
  const decoded = C.decodeRefinementPreconditionInputJson(raw);
  if (R.isFailure(decoded))
    return C.refuseRefinementPrecondition(decoded.failure);
  return C.evaluateRefinementPreconditionSeamWithSources({
    input: decoded.success,
    sources: Arr.map(
      C.refinementPreconditionSourcePaths(decoded.success),
      (file): C.RefinementPreconditionSource => ({
        path: file,
        content: R.getOrElse(
          readConfinedFile({ cwd: verifiedCwd.success, file }),
          () => null
        ),
      })
    ),
  });
};

const MAX_REVERT_COST_SOURCE_BYTES = C.MAX_REVERT_COST_SOURCE_CHARS * 4;

export const evaluateAdversarialRevertCostOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.AdversarialRevertCostVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseAdversarialRevertCost(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeAdversarialRevertCostInputJson(raw);
  if (R.isFailure(decoded))
    return C.refuseAdversarialRevertCost(decoded.failure);
  const sources: Array<C.AdversarialRevertCostSource> = [];
  for (const file of C.adversarialRevertCostSourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_REVERT_COST_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseAdversarialRevertCost(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateAdversarialRevertCostSeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_HOST_PREMISE_SOURCE_BYTES = C.MAX_HOST_PREMISE_SOURCE_CHARS * 4;

export const evaluateHostPremiseWitnessOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.HostPremiseWitnessVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseHostPremiseWitness(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeHostPremiseWitnessInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseHostPremiseWitness(decoded.failure);
  const sources: Array<C.HostPremiseWitnessSource> = [];
  for (const file of C.hostPremiseWitnessSourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_HOST_PREMISE_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseHostPremiseWitness(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateHostPremiseWitnessSeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_ENV_BINDING_SOURCE_BYTES = C.MAX_ENV_BINDING_SOURCE_CHARS * 4;

export const evaluateEnvBindingOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.EnvBindingVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseEnvBindingSeam(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeEnvBindingInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseEnvBindingSeam(decoded.failure);
  const sources: Array<C.EnvBindingSource> = [];
  for (const file of C.envBindingSourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_ENV_BINDING_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseEnvBindingSeam(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateEnvBindingSeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_TEST_RECEIPT_SOURCE_BYTES = C.MAX_TEST_RECEIPT_SOURCE_CHARS * 4;

export const evaluateTestReceiptIntegrityOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.TestReceiptIntegrityVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseTestReceiptIntegrity(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeTestReceiptIntegrityInputJson(raw);
  if (R.isFailure(decoded))
    return C.refuseTestReceiptIntegrity(decoded.failure);
  const sources: Array<C.TestReceiptIntegritySource> = [];
  for (const file of C.testReceiptIntegritySourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_TEST_RECEIPT_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseTestReceiptIntegrity(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateTestReceiptIntegritySeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_CACHE_SCOPE_SOURCE_BYTES = C.MAX_CACHE_SCOPE_SOURCE_CHARS * 4;

export const evaluateCacheScopeKeyOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.CacheScopeKeyVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseCacheScopeKey(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeCacheScopeKeyInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseCacheScopeKey(decoded.failure);
  const sources: Array<C.CacheScopeKeySource> = [];
  for (const file of C.cacheScopeKeySourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_CACHE_SCOPE_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseCacheScopeKey(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateCacheScopeKeySeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_CONFIG_PARITY_SOURCE_BYTES = C.MAX_CONFIG_PARITY_SOURCE_CHARS * 4;

export const evaluateConfigParityOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.ConfigParityVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseConfigParitySeam(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeConfigParityInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseConfigParitySeam(decoded.failure);
  const sourcePaths = C.configParitySourcePaths(decoded.success);
  if (sourcePaths.length > C.MAX_CONFIG_PARITY_SOURCES)
    return C.refuseConfigParitySeam(
      `Sources count ${String(sourcePaths.length)} exceeds limit ${String(C.MAX_CONFIG_PARITY_SOURCES)}`
    );
  const sources: Array<C.ConfigParitySource> = [];
  for (const file of sourcePaths) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_CONFIG_PARITY_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseConfigParitySeam(outcome.message);
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateConfigParitySeamWithSources({
    input: decoded.success,
    sources,
  });
};

const MAX_TARGETED_MUTATION_SOURCE_BYTES =
  C.MAX_TARGETED_MUTATION_SOURCE_CHARS * 4;

export const evaluateTargetedMutationOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.TargetedMutationVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseTargetedMutation(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.decodeTargetedMutationInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseTargetedMutation(decoded.failure);
  const sources: Array<C.TargetedMutationSource> = [];
  for (const file of C.targetedMutationSourcePaths(decoded.success)) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: MAX_TARGETED_MUTATION_SOURCE_BYTES,
    });
    if (outcome._tag === "oversized")
      return C.refuseTargetedMutationWithCode({
        message: outcome.message,
        code: "oversized-input",
      });
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateTargetedMutationWithSources({
    input: decoded.success,
    sources,
  });
};
