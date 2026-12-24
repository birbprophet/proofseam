import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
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
  return R.try({
    try: () => fs.readFileSync(abs, "utf8"),
    catch: () => `Unable to read file: ${filePath}`,
  });
};

const readConfinedBytes = (
  cwd: string,
  relPath: string
): R.Result<Buffer, string> => {
  const abs = path.resolve(cwd, relPath);
  const rel = Sh.insideCwd({ cwd, file: abs });
  if (rel === undefined) return R.fail(`Workflow path escapes cwd: ${relPath}`);
  const parts = Str.split(path.sep)(rel);
  let cur = cwd;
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
  }
  return R.try({
    try: () => fs.readFileSync(abs),
    catch: () => `Unable to read workflow file: ${relPath}`,
  });
};

export const readConfinedFile = ({
  cwd,
  file,
}: {
  readonly cwd: string;
  readonly file: string;
}): R.Result<string, string> =>
  R.map(readConfinedBytes(cwd, file), (bytes) => bytes.toString("utf8"));

const MAX_ACTION_FILES = 5000;
const listActionFiles = (cwd: string, dir: string): ReadonlyArray<string> => {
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

const faithfulText = (bytes: Buffer): string => {
  const text = bytes.toString("utf8");
  return !Str.startsWith("\0")(text) && Buffer.from(text, "utf8").equals(bytes)
    ? text
    : `\0base64:${bytes.toString("base64")}`;
};

const namesOf = (cwd: string, use: C.LocalUse): ReadonlyArray<string> => {
  if (use.kind === "workflow") return [use.path];
  return use.path === "."
    ? ["action.yml", "action.yaml"]
    : listActionFiles(cwd, use.path);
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
        const names = namesOf(cwd, use);
        const loaded = Arr.map(
          names,
          (name) => [name, readConfinedBytes(cwd, name)] as const
        );
        if (at !== "." && Arr.some(loaded, ([, r]) => R.isFailure(r))) continue;
        for (const [name, bytes] of loaded)
          if (R.isSuccess(bytes)) {
            files.set(name, faithfulText(bytes.success));
            grew = true;
          }
      }
    }
  }
  return Rec.fromEntries(files);
};

export const evaluateLockOnDisk = ({
  cwd,
  input,
}: {
  readonly cwd: string;
  readonly input: C.ContractLockGateInput;
}): C.ContractLockVerdict => {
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
  return C.evaluateContractLock({
    ...input,
    workflows: Rec.fromEntries(workflows),
    localFiles: loadLocalFiles({ cwd, workflows: [...workflows.values()] }),
    sourcePaths: Arr.filter(named, (file) =>
      R.isSuccess(readConfinedBytes(cwd, file))
    ),
  });
};

export const readObserved = (
  file: string
): R.Result<
  ReadonlyArray<C.ObservedInvariant>,
  readonly [C.ContractLockViolationCode, string]
> => {
  const raw = readRegularFile(file);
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

export interface ImmutabilityGateCliInput {
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly baseReceipt: O.Option<string>;
  readonly headReceipt: O.Option<string>;
  readonly baseStatements: O.Option<string>;
  readonly headStatements: O.Option<string>;
  readonly closureDigest: O.Option<string>;
  readonly patchDigest: O.Option<string>;
}

export const executeImmutabilityGate = (cfg: ImmutabilityGateCliInput) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const [inArg, inFlag] = [g(cfg.inputArg), g(cfg.inputFlag)];
    const [basePath, headPath] = [g(cfg.baseReceipt), g(cfg.headReceipt)];
    const [baseStmtPath, headStmtPath] = [
      g(cfg.baseStatements),
      g(cfg.headStatements),
    ];
    const [closureDigest, patchDigest] = [
      g(cfg.closureDigest),
      g(cfg.patchDigest),
    ];

    if (inArg !== undefined && inFlag !== undefined)
      return yield* Sh.fail({
        code: "usage",
        message: "Use either INPUT or --input, not both",
      });
    const hasFileFlags =
      basePath !== undefined ||
      headPath !== undefined ||
      baseStmtPath !== undefined ||
      headStmtPath !== undefined ||
      closureDigest !== undefined ||
      patchDigest !== undefined;
    if ((inArg !== undefined || inFlag !== undefined) && hasFileFlags)
      return yield* Sh.fail({
        code: "usage",
        message:
          "Cannot combine INPUT/--input with --base-receipt/--head-receipt flags",
      });

    if (!hasFileFlags) {
      const raw = yield* Sh.readGateInput(inFlag ?? inArg);
      const verdict = R.isFailure(raw)
        ? makeImmutabilityFailVerdict("missing-receipt", "<input>", raw.failure)
        : V.evaluateStatementImmutabilityJson(raw.success);
      return yield* finishStructuredGate(
        "immutability",
        verdict.accepted,
        verdict
      );
    }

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

    const bRaw = readRegularFile(basePath);
    if (R.isFailure(bRaw)) {
      const verdict = makeImmutabilityFailVerdict(
        "missing-receipt",
        "<base-receipt>",
        bRaw.failure
      );
      return yield* finishStructuredGate("immutability", false, verdict);
    }
    const hRaw = readRegularFile(headPath);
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
      const r = readRegularFile(baseStmtPath);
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
      const r = readRegularFile(headStmtPath);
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
      const bRaw = readRegularFile(input.baseReceiptPath);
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
          const sRaw = readRegularFile(input.baseStatementsPath);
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

export interface ContractLockGateCliInput {
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly manifest: O.Option<string>;
  readonly baseManifest: O.Option<string>;
  readonly observed: O.Option<string>;
  readonly cwd: O.Option<string>;
}

export const executeContractLockGate = (cfg: ContractLockGateCliInput) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const [inArg, inFlag] = [g(cfg.inputArg), g(cfg.inputFlag)];
    const [manifestPath, baseManifestPath, observedPath, cwdRaw] = [
      g(cfg.manifest),
      g(cfg.baseManifest),
      g(cfg.observed),
      g(cfg.cwd),
    ];

    if (inArg !== undefined && inFlag !== undefined)
      return yield* Sh.fail({
        code: "usage",
        message: "Use either INPUT or --input, not both",
      });
    const hasManifestFlags =
      manifestPath !== undefined ||
      baseManifestPath !== undefined ||
      observedPath !== undefined;
    if ((inArg !== undefined || inFlag !== undefined) && hasManifestFlags)
      return yield* Sh.fail({
        code: "usage",
        message:
          "Cannot combine INPUT/--input with --manifest/--base-manifest/--observed flags",
      });

    if (!hasManifestFlags) {
      const raw = yield* Sh.readGateInput(inFlag ?? inArg);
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
      const verdict = evaluateLockOnDisk({
        cwd: path.resolve(cwdRaw ?? "."),
        input: decoded.success,
      });
      return yield* finishStructuredGate(
        "contract-lock",
        verdict.accepted,
        verdict
      );
    }

    if (manifestPath === undefined) {
      const verdict = makeContractFailVerdict(
        "invalid-manifest",
        "<manifest>",
        "--manifest is required when using manifest flags"
      );
      return yield* finishStructuredGate("contract-lock", false, verdict);
    }

    const mRaw = readRegularFile(manifestPath);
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
      const bmRaw = readRegularFile(baseManifestPath);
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
      cwd: path.resolve(cwdRaw ?? "."),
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
