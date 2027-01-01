import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import * as Sh from "./cli-shared.ts";

export const encGate = S.encodeEffect(S.fromJsonString(Sh.GateReport));
const encReceipt = S.encodeSync(S.fromJsonString(C.VerificationReceipt));
const encStatements = S.encodeSync(S.fromJsonString(V.StatementInspectReport));
export const encImmutability = S.encodeEffect(
  S.fromJsonString(V.StatementImmutabilityVerdict)
);
export const encImmutabilityRefusal = S.encodeEffect(
  S.fromJsonString(Sh.VerifyImmutabilityRefusal)
);

const ObservedList = S.Array(C.ObservedInvariant);
const decDigest = S.decodeResult(C.Sha256Digest);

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

export type ContractLockSource =
  | { readonly _tag: "Envelope"; readonly input: string | undefined }
  | {
      readonly _tag: "Manifest";
      readonly manifestPath: string | undefined;
      readonly baseManifestPath: string | undefined;
      readonly observedPath: string | undefined;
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

export const contractGatesOps = {
  runImmutabilityEnvelope: (
    input: string | undefined,
    finish: (
      gate: "immutability" | "contract-lock",
      ok: boolean,
      verdict: unknown
    ) => E.Effect<
      {
        readonly output: string;
        readonly exitCode: number;
        readonly gate: Sh.GateReport;
      },
      Sh.ProofseamCliError
    >
  ) =>
    E.gen(function* () {
      const raw = yield* Sh.readGateInput(input);
      const verdict = R.isFailure(raw)
        ? makeImmutabilityFailVerdict("missing-receipt", "<input>", raw.failure)
        : V.evaluateStatementImmutabilityJson(raw.success);
      return yield* finish("immutability", verdict.accepted, verdict);
    }),
  parseContractEnvelope: (
    raw: R.Result<string, string>
  ): R.Result<
    { readonly raw: string; readonly parsed: S.Json },
    C.ContractLockVerdict
  > => {
    if (R.isFailure(raw))
      return R.fail(
        makeContractFailVerdict("invalid-manifest", "<input>", raw.failure)
      );
    const parsed = C.parseStrictJson(raw.success);
    if (R.isFailure(parsed))
      return R.fail(
        makeContractFailVerdict(
          "invalid-manifest",
          "<input>",
          parsed.failure.message
        )
      );
    return R.succeed({ raw: raw.success, parsed: parsed.success });
  },
  prepareLockOnDisk: (input: {
    readonly cwd: string;
    readonly lockInput: C.ContractLockGateInput;
    readonly readConfinedFile: (arg: {
      readonly cwd: string;
      readonly file: string;
    }) => R.Result<string, string>;
    readonly readGovernanceFileStatus: (arg: {
      readonly cwd: string;
      readonly file: string;
    }) => C.GovernanceFileStatus;
  }) => {
    const { cwd, lockInput, readConfinedFile, readGovernanceFileStatus } =
      input;
    const workflows = new Map(Rec.toEntries(lockInput.workflows ?? {}));
    for (const rule of lockInput.manifest.workflows) {
      if (workflows.has(rule.path)) continue;
      const content = readConfinedFile({ cwd, file: rule.path });
      if (R.isSuccess(content)) workflows.set(rule.path, content.success);
    }
    const named = Arr.dedupe(
      Arr.flatMap(
        [
          ...lockInput.manifest.invariants,
          ...(lockInput.observedInvariants ?? []),
        ],
        ({ sourcePath }) => (sourcePath === undefined ? [] : [sourcePath])
      )
    );
    const govStatuses = new Map<string, C.GovernanceFileStatus>();
    for (const entry of lockInput.manifest.governanceFiles ?? []) {
      govStatuses.set(
        entry.path,
        readGovernanceFileStatus({ cwd, file: entry.path })
      );
    }
    const {
      governanceFileContents: _ignoredContents,
      governanceFileStatuses: _ignoredStatuses,
      ...restInput
    } = lockInput;
    return { workflows, named, govStatuses, restInput };
  },
  findDuplicateGovernance: (parsed: S.Json) => {
    if (!Sh.isRec(parsed)) return [];
    const manifestEntry = Arr.findFirst(
      Rec.toEntries(parsed),
      ([key]) => key === "manifest"
    );
    const rawManifest =
      manifestEntry._tag === "Some" ? manifestEntry.value[1] : undefined;
    return C.duplicateGovernanceFindings(rawManifest);
  },
  decodeAndEvalLockEnvelope: (
    cwd: string,
    parsed: S.Json,
    evaluateLockOnDisk: (arg: {
      readonly cwd: string;
      readonly input: C.ContractLockGateInput;
    }) => C.ContractLockVerdict
  ): C.ContractLockVerdict => {
    const decoded = S.decodeUnknownResult(C.ContractLockGateInput)(
      parsed,
      Sh.STRICT
    );
    if (R.isFailure(decoded))
      return makeContractFailVerdict(
        "invalid-manifest",
        "<input>",
        `Invalid contract-lock gate input: ${decoded.failure.message}`
      );
    return evaluateLockOnDisk({ cwd, input: decoded.success });
  },
  formatBaseReceiptText: (
    moduleName: string,
    verdict: V.StatementImmutabilityVerdict,
    summary: string
  ) =>
    verdict.accepted
      ? {
          output: `verify: ${moduleName} immutability preserved (${String(verdict.preservedTheorems.length)} preserved, ${String(verdict.addedTheorems.length)} added, ${String(verdict.strengthenedTheorems.length)} strengthened)`,
          exitCode: 0,
        }
      : { output: `verify: ${summary}`, exitCode: 2 },
  makeImmutabilityFailVerdict,
  makeContractFailVerdict,
  readObserved: (
    file: string,
    readUnlinkedFile: (filePath: string) => R.Result<string, string>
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
    const decoded = S.decodeUnknownResult(ObservedList)(
      json.success,
      Sh.STRICT
    );
    return R.isFailure(decoded)
      ? R.fail([
          "invalid-manifest",
          `Invalid observed invariants: ${decoded.failure.message}`,
        ])
      : R.succeed(decoded.success);
  },
  evaluateImmutabilityReceipts: (input: {
    readonly basePath: string;
    readonly headPath: string;
    readonly baseStmtPath: string | undefined;
    readonly headStmtPath: string | undefined;
    readonly closureDigest: string | undefined;
    readonly patchDigest: string | undefined;
    readonly readUnlinkedFile: (filePath: string) => R.Result<string, string>;
  }): V.StatementImmutabilityVerdict => {
    const {
      basePath,
      baseStmtPath,
      closureDigest,
      headPath,
      headStmtPath,
      patchDigest,
      readUnlinkedFile,
    } = input;
    const pinRes = buildPinnedDigests({ closureDigest, patchDigest });
    if (R.isFailure(pinRes)) return pinRes.failure;
    const bRaw = readUnlinkedFile(basePath);
    if (R.isFailure(bRaw))
      return makeImmutabilityFailVerdict(
        "missing-receipt",
        "<base-receipt>",
        bRaw.failure
      );
    const hRaw = readUnlinkedFile(headPath);
    if (R.isFailure(hRaw))
      return makeImmutabilityFailVerdict(
        "missing-receipt",
        "<head-receipt>",
        hRaw.failure
      );
    let baseStatementsJson: string | undefined;
    if (baseStmtPath !== undefined) {
      const r = readUnlinkedFile(baseStmtPath);
      if (R.isFailure(r))
        return makeImmutabilityFailVerdict(
          "missing-receipt",
          "<base-statements>",
          r.failure
        );
      baseStatementsJson = r.success;
    }
    let headStatementsJson: string | undefined;
    if (headStmtPath !== undefined) {
      const r = readUnlinkedFile(headStmtPath);
      if (R.isFailure(r))
        return makeImmutabilityFailVerdict(
          "missing-receipt",
          "<head-statements>",
          r.failure
        );
      headStatementsJson = r.success;
    }
    return V.compareReceiptJsonPair({
      baseReceiptJson: bRaw.success,
      headReceiptJson: hRaw.success,
      baseStatementsJson,
      headStatementsJson,
      pinned: pinRes.success,
    });
  },
  computeBaseReceiptVerdict: (input: {
    readonly baseReceiptPath: string;
    readonly baseStatementsPath?: string | undefined;
    readonly headReceipt: C.VerificationReceipt;
    readonly headStatements?: V.StatementInspectReport | undefined;
    readonly closureDigest?: string | undefined;
    readonly patchDigest?: string | undefined;
    readonly readUnlinkedFile: (filePath: string) => R.Result<string, string>;
  }): V.StatementImmutabilityVerdict => {
    const pinRes = buildPinnedDigests({
      closureDigest: input.closureDigest,
      patchDigest: input.patchDigest,
    });
    if (R.isFailure(pinRes)) return pinRes.failure;
    const bRaw = input.readUnlinkedFile(input.baseReceiptPath);
    if (R.isFailure(bRaw))
      return makeImmutabilityFailVerdict(
        "missing-receipt",
        "<base-receipt>",
        bRaw.failure
      );
    let baseStatementsJson: string | undefined;
    if (input.baseStatementsPath !== undefined) {
      const sRaw = input.readUnlinkedFile(input.baseStatementsPath);
      if (R.isFailure(sRaw))
        return makeImmutabilityFailVerdict(
          "missing-receipt",
          "<base-statements>",
          sRaw.failure
        );
      baseStatementsJson = sRaw.success;
    }
    return V.compareReceiptJsonPair({
      baseReceiptJson: bRaw.success,
      headReceiptJson: encReceipt(input.headReceipt),
      baseStatementsJson,
      headStatementsJson:
        input.headStatements === undefined
          ? undefined
          : encStatements(input.headStatements),
      pinned: pinRes.success,
    });
  },
  evaluateContractLockManifest: (input: {
    readonly cwd: string;
    readonly manifestPath: string;
    readonly baseManifestPath: string | undefined;
    readonly observedPath: string | undefined;
    readonly readUnlinkedFile: (filePath: string) => R.Result<string, string>;
    readonly readObserved: (
      file: string
    ) => R.Result<
      ReadonlyArray<C.ObservedInvariant>,
      readonly [C.ContractLockViolationCode, string]
    >;
    readonly evaluateLockOnDisk: (arg: {
      readonly cwd: string;
      readonly input: C.ContractLockGateInput;
    }) => C.ContractLockVerdict;
  }): C.ContractLockVerdict => {
    const {
      baseManifestPath,
      cwd,
      evaluateLockOnDisk,
      manifestPath,
      observedPath,
      readObserved,
      readUnlinkedFile,
    } = input;
    const mRaw = readUnlinkedFile(manifestPath);
    if (R.isFailure(mRaw))
      return makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        mRaw.failure
      );
    const manifestDec = C.decodeContractLockManifestJson(mRaw.success);
    if (R.isFailure(manifestDec))
      return makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        manifestDec.failure
      );
    let baseManifest: C.ContractLockManifest | undefined;
    if (baseManifestPath !== undefined) {
      const bmRaw = readUnlinkedFile(baseManifestPath);
      if (R.isFailure(bmRaw))
        return makeContractFailVerdict(
          "invalid-manifest",
          "<base-manifest>",
          bmRaw.failure
        );
      const baseDec = C.decodeContractLockManifestJson(bmRaw.success);
      if (R.isFailure(baseDec))
        return makeContractFailVerdict(
          "invalid-manifest",
          "<base-manifest>",
          baseDec.failure
        );
      baseManifest = baseDec.success;
    }
    let observedInvariants: ReadonlyArray<C.ObservedInvariant> | undefined;
    if (observedPath !== undefined) {
      const observed = readObserved(observedPath);
      if (R.isFailure(observed)) {
        const [code, message] = observed.failure;
        return makeContractFailVerdict(code, "<observed>", message);
      }
      observedInvariants = observed.success;
    }
    return evaluateLockOnDisk({
      cwd,
      input: {
        manifest: manifestDec.success,
        ...(baseManifest === undefined ? {} : { baseManifest }),
        ...(observedInvariants === undefined ? {} : { observedInvariants }),
      },
    });
  },
};
