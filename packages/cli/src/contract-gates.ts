import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";

import * as Sh from "./cli-shared.ts";
import { contractGatesFsOps, readRegularFile } from "./contract-gates-fs.ts";
import {
  contractGatesOps,
  type ContractLockSource,
  encGate,
  encImmutability,
  encImmutabilityRefusal,
  type ImmutabilitySource,
} from "./contract-gates-helpers.ts";
import {
  contractGatesConfinedOps,
  readConfinedFile,
} from "./contract-gates-seams.ts";

export type {
  ContractLockSource,
  ImmutabilitySource,
} from "./contract-gates-helpers.ts";
export {
  evaluateAdversarialRevertCostOnDisk,
  evaluateCacheScopeKeyOnDisk,
  evaluateConfigParityOnDisk,
  evaluateEnvBindingOnDisk,
  evaluateHostPremiseWitnessOnDisk,
  evaluateMutationUniquenessOnDisk,
  evaluateRefinementPreconditionOnDisk,
  evaluateTargetedMutationOnDisk,
  evaluateTestReceiptIntegrityOnDisk,
  readConfinedFile,
} from "./contract-gates-seams.ts";

const { readConfinedBuffer, readConfinedBytes } = contractGatesConfinedOps;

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
