import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import * as Sh from "./cli-shared.ts";
import {
  contractGatesFsOps,
  readRegularFile,
  SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX,
} from "./contract-gates-fs.ts";
import {
  contractGatesOps,
  type ContractLockSource,
  encGate,
  encImmutability,
  encImmutabilityRefusal,
  type ImmutabilitySource,
} from "./contract-gates-helpers.ts";

export type {
  ContractLockSource,
  ImmutabilitySource,
} from "./contract-gates-helpers.ts";

const makeContractFailVerdict = (
  code: C.ContractLockViolationCode,
  target: string,
  message: string
): C.ContractLockVerdict =>
  contractGatesOps.makeContractFailVerdict(code, target, message);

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

const verifyCwd = (cwd: string) => contractGatesFsOps.verifyCwd(cwd);

const readConfinedBuffer = (
  cwd: string,
  relPath: string,
  maxBytes?: number
): R.Result<Buffer, string> => {
  const resolved = contractGatesFsOps.resolveConfined(cwd, relPath);
  if (R.isFailure(resolved)) return R.fail(resolved.failure);
  const { abs, parts, rootCwd } = resolved.success;
  let cur = rootCwd;
  for (let i = 0; i < parts.length; i += 1) {
    cur = path.join(cur, parts[i] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to read workflow file: ${relPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const err = contractGatesFsOps.checkConfinedStat(
      stRes.success,
      i,
      parts.length,
      relPath,
      maxBytes
    );
    if (err !== undefined) return R.fail(err);
  }
  return contractGatesFsOps.readFinalBuffer(abs, relPath, maxBytes);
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

export const loadLocalFiles = ({
  cwd,
  workflows,
}: {
  readonly cwd: string;
  readonly workflows: ReadonlyArray<string>;
}): Readonly<Record<string, string>> =>
  contractGatesFsOps.loadLocalFiles({
    cwd,
    workflows,
    listActionFiles,
    readConfinedBuffer,
    readConfinedBytes,
  });

export const readGovernanceFileStatus = ({
  cwd,
  file,
}: {
  readonly cwd: string;
  readonly file: string;
}): C.GovernanceFileStatus => {
  const resolved = contractGatesFsOps.resolveGovernance(cwd, file);
  if (R.isFailure(resolved)) return resolved.failure;
  const { abs, parts, rootCwd } = resolved.success;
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
    const err = contractGatesFsOps.checkGovernanceStat(
      st,
      i,
      parts.length,
      file
    );
    if (err !== undefined) return err;
  }
  return contractGatesFsOps.readGovernanceFd(abs, rootCwd, file);
};

export const evaluateLockOnDisk = ({
  cwd,
  input,
}: {
  readonly cwd: string;
  readonly input: C.ContractLockGateInput;
}): C.ContractLockVerdict => {
  const checked = verifyCwd(cwd);
  if (R.isFailure(checked))
    return makeContractFailVerdict(
      "invalid-manifest",
      "<cwd>",
      checked.failure
    );
  const { govStatuses, named, restInput, workflows } =
    contractGatesOps.prepareLockOnDisk({
      cwd,
      lockInput: input,
      readConfinedFile,
      readGovernanceFileStatus,
    });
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

export const readObserved = (file: string) =>
  contractGatesOps.readObserved(file, readUnlinkedFile);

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

export const executeImmutabilityGate = (source: ImmutabilitySource) =>
  E.gen(function* () {
    if (source._tag === "Envelope")
      return yield* contractGatesOps.runImmutabilityEnvelope(
        source.input,
        finishStructuredGate
      );
    const { basePath, headPath, baseStmtPath, headStmtPath } = source;
    const { closureDigest, patchDigest } = source;
    if (basePath === undefined || headPath === undefined) {
      const verdict = contractGatesOps.makeImmutabilityFailVerdict(
        "missing-receipt",
        "<receipt>",
        "Both --base-receipt and --head-receipt are required"
      );
      return yield* finishStructuredGate("immutability", false, verdict);
    }
    const verdict = contractGatesOps.evaluateImmutabilityReceipts({
      basePath,
      headPath,
      baseStmtPath,
      headStmtPath,
      closureDigest,
      patchDigest,
      readUnlinkedFile,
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
    const verdict = contractGatesOps.computeBaseReceiptVerdict({
      ...input,
      readUnlinkedFile,
    });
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
    return contractGatesOps.formatBaseReceiptText(
      input.headReceipt.moduleName,
      verdict,
      summary
    );
  });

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
      const env = contractGatesOps.parseContractEnvelope(raw);
      if (R.isFailure(env))
        return yield* finishStructuredGate("contract-lock", false, env.failure);
      if (R.isSuccess(raw) && Sh.isRec(env.success.parsed)) {
        const dupGovernance = contractGatesOps.findDuplicateGovernance(
          env.success.parsed
        );
        if (dupGovernance.length > 0) {
          const verdict = C.evaluateContractLockJson(raw.success);
          return yield* finishStructuredGate("contract-lock", false, verdict);
        }
      }
      const verdict = contractGatesOps.decodeAndEvalLockEnvelope(
        cwd,
        env.success.parsed,
        evaluateLockOnDisk
      );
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
    const verdict = contractGatesOps.evaluateContractLockManifest({
      cwd,
      manifestPath,
      baseManifestPath,
      observedPath,
      readUnlinkedFile,
      readObserved,
      evaluateLockOnDisk,
    });
    return yield* finishStructuredGate(
      "contract-lock",
      verdict.accepted,
      verdict
    );
  });

interface OnDiskInput {
  readonly cwd: string;
  readonly raw: string;
}

export const evaluateRefinementPreconditionOnDisk = ({
  cwd,
  raw,
}: OnDiskInput): C.RefinementPreconditionVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
}: OnDiskInput): C.AdversarialRevertCostVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
}: OnDiskInput): C.HostPremiseWitnessVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
}: OnDiskInput): C.EnvBindingVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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

export const evaluateTestReceiptIntegrityOnDisk = ({
  cwd,
  raw,
}: OnDiskInput): C.TestReceiptIntegrityVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
      maxBytes: C.MAX_TEST_RECEIPT_SOURCE_CHARS * 4,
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

export const evaluateCacheScopeKeyOnDisk = ({
  cwd,
  raw,
}: OnDiskInput): C.CacheScopeKeyVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
      maxBytes: C.MAX_CACHE_SCOPE_SOURCE_CHARS * 4,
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

export const evaluateConfigParityOnDisk = ({
  cwd,
  raw,
}: OnDiskInput): C.ConfigParityVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
      maxBytes: C.MAX_CONFIG_PARITY_SOURCE_CHARS * 4,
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

export const evaluateTargetedMutationOnDisk = ({
  cwd,
  raw,
}: OnDiskInput): C.TargetedMutationVerdict => {
  const verifiedCwd = verifyCwd(cwd);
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
      maxBytes: C.MAX_TARGETED_MUTATION_SOURCE_CHARS * 4,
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

export const evaluateMutationUniquenessOnDisk = ({
  cwd,
  raw,
  inputPath,
}: OnDiskInput & {
  readonly inputPath?: string | undefined;
}): C.MutationUniquenessVerdict => {
  const verifiedCwd = verifyCwd(cwd);
  if (R.isFailure(verifiedCwd))
    return C.refuseMutationUniqueness(verifiedCwd.failure);
  const rootCwd = verifiedCwd.success;
  const decoded = C.isTomlPath(inputPath)
    ? C.decodeMutationUniquenessToml(raw)
    : C.decodeMutationUniquenessInputJson(raw);
  if (R.isFailure(decoded)) return C.refuseMutationUniqueness(decoded.failure);
  const sourcePaths = C.mutationUniquenessSourcePaths(decoded.success);
  if (sourcePaths.length > C.MAX_MUTATION_UNIQUENESS_SOURCES)
    return C.refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `Sources count ${String(sourcePaths.length)} exceeds limit ${String(C.MAX_MUTATION_UNIQUENESS_SOURCES)}`,
    });
  const sources: Array<C.MutationUniquenessSource> = [];
  for (const file of sourcePaths) {
    const outcome = readBoundedConfinedFile({
      cwd: rootCwd,
      file,
      maxBytes: C.MAX_MUTATION_UNIQUENESS_SOURCE_CHARS * 4,
    });
    if (outcome._tag === "oversized")
      return C.refuseMutationUniquenessWithCode({
        code: "oversized-input",
        target: file,
        message: outcome.message,
      });
    sources.push({
      path: file,
      content: outcome._tag === "ok" ? outcome.content : null,
    });
  }
  return C.evaluateMutationUniquenessWithSources({
    input: decoded.success,
    sources,
  });
};
