import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as B from "./boundary-gate.ts";
import {
  CACHE_USAGE,
  CacheAction,
  CacheReport,
  type CliResult,
  decJson,
  errorMessage,
  fail as failObj,
  GATE_USAGE,
  type GateError,
  GateName,
  GateReport,
  isRec,
  ProofseamCliError,
  UNPINNED,
  VERIFY_USAGE,
  verifyModules,
} from "./cli-shared.ts";

const fail = (code: ProofseamCliError["code"], message: string) =>
  failObj({ code, message });
import {
  computeKey,
  decodeMerkleCacheKey,
  decodeMerkleCacheKeyInput,
  decodeVerificationReceipt,
  DEFAULT_MERKLE_CACHE_DIR,
  formatMerkleDagError,
  getCachedReceipt,
  type LookupCachedReceiptInput,
  type MerkleCacheStoreError,
  putCachedReceipt,
  verifyCachedReceipt,
} from "./merkle-cache.ts";
import { statefulDrift } from "./stateful-drift.ts";

type GateVerdict =
  | C.AntiTheaterVerdict
  | C.TranscriptVerdict
  | C.QuorumVerdict
  | B.BoundaryGateVerdict;

const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encStatementInspect = S.encodeEffect(
  S.fromJsonString(V.StatementInspectReport)
);
const encGate = S.encodeEffect(S.fromJsonString(GateReport));
const encCache = S.encodeEffect(S.fromJsonString(CacheReport));

const decodeSandbox = S.decodeUnknownResult(V.SandboxMode);
const decodeGateName = S.decodeUnknownResult(GateName);

const readGateInput = E.fnUntraced(function* (input: string | undefined) {
  const label = input === undefined || input === "-" ? "stdin" : input;
  const unreadable = `Input unreadable: ${label}`;
  if (input === undefined || input === "-")
    return yield* E.result(
      E.try({
        try: () => fs.readFileSync(0, "utf8"),
        catch: () => unreadable,
      })
    );
  const file = path.resolve(input);
  const st = yield* E.result(
    E.try({
      try: () => fs.lstatSync(file, { throwIfNoEntry: false }),
      catch: () => unreadable,
    })
  );
  if (Result.isFailure(st)) return Result.fail(st.failure);
  if (st.success?.isFile() !== true)
    return Result.fail(`Input is not a regular file: ${input}`);
  return yield* E.result(
    E.try({
      try: () => fs.readFileSync(file, "utf8"),
      catch: () => unreadable,
    })
  );
});

const evaluateGate = (
  gate: GateName,
  input: unknown
): Result.Result<GateVerdict, string> => {
  if (gate === "anti-theater") {
    const decoded = C.decodeAntiTheaterReceipt(input);
    return Result.isFailure(decoded)
      ? Result.fail(decoded.failure.message)
      : Result.succeed(C.acceptAntiTheaterReceipt(decoded.success));
  }
  if (gate === "transcript") {
    const decoded = C.decodeWitnessTranscript(input);
    return Result.isFailure(decoded)
      ? Result.fail(decoded.failure.message)
      : Result.succeed(C.verifyWitnessTranscript(decoded.success));
  }
  if (gate === "boundary") {
    const decoded = S.decodeUnknownResult(B.BoundaryGateInput)(input, {
      onExcessProperty: "error",
    });
    return Result.isFailure(decoded)
      ? Result.fail(decoded.failure.message)
      : B.evaluateBoundaryGate(decoded.success);
  }
  const decoded = C.decodeKernelQuorumInput(input);
  return Result.isFailure(decoded)
    ? Result.fail(decoded.failure.message)
    : Result.succeed(C.evaluateKernelQuorum(decoded.success));
};

const gateFailure = (
  gate: GateName,
  code: GateError["code"],
  message: string
): GateReport => ({
  tool: "proofseam",
  command: "gate",
  gate,
  ok: false,
  verdict: null,
  error: { code, message },
});

const gateExitCode = (report: GateReport) => {
  if (report.gate === "stateful-drift" && S.is(C.GateVerdict)(report.verdict))
    return C.gateExitCode(report.verdict);
  if (report.ok) return 0;
  return report.error === null ? 2 : 1;
};

const finishGate = (report: GateReport) =>
  encGate(report).pipe(
    E.mapBoth({
      onFailure: (e) => fail("encode", String(e)),
      onSuccess: (output) => ({
        output,
        exitCode: gateExitCode(report),
        gate: report,
      }),
    })
  );

const renderCache = (r: CacheReport): string => {
  if (r.action === "key")
    return `cache key: ${r.key?.cacheKey ?? ""} (closure ${r.key?.closureHash ?? ""})`;
  if (r.action === "put")
    return `cache put: ${r.key?.cacheKey ?? ""} -> ${r.entryPath ?? ""}`;
  if (r.status === "hit")
    return `cache ${r.action}: HIT ${r.key?.cacheKey ?? ""} (${r.entry?.receipt.moduleName ?? ""})`;
  if (r.status === "miss")
    return `cache ${r.action}: MISS (${r.reason ?? "cache miss"})`;
  return `cache ${r.action}: TAMPERED (${r.reason ?? "invalid cache entry"})`;
};

const finishCache = (
  report: CacheReport,
  json: boolean,
  exitCode: number
): E.Effect<CliResult, ProofseamCliError> =>
  json
    ? encCache(report).pipe(
        E.mapBoth({
          onFailure: (e) => fail("encode", String(e)),
          onSuccess: (output) => ({ output, exitCode, cache: report }),
        })
      )
    : E.succeed({ output: renderCache(report), exitCode, cache: report });

const mapStoreError = (
  err: MerkleCacheStoreError,
  unsafeAsUsage: boolean
): ProofseamCliError => {
  if (err.code === "unsafe-path")
    return fail(unsafeAsUsage ? "usage" : "io", err.message);
  return fail(err.code, err.message);
};

const readJsonInput = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  if (!allowStdin && (input === undefined || input === "-"))
    return yield* fail("usage", "Input file path is required");
  const raw = yield* readGateInput(input);
  if (Result.isFailure(raw)) return yield* fail("io", raw.failure);
  const parsed = decJson(raw.success);
  if (Result.isFailure(parsed))
    return yield* fail("schema", `Invalid JSON: ${parsed.failure.message}`);
  return parsed.success;
});

const readKeyFromDagFile = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  const json = yield* readJsonInput(input, allowStdin);
  const decoded = decodeMerkleCacheKeyInput(json);
  if (Result.isFailure(decoded))
    return yield* fail("schema", decoded.failure.message);
  const computed = computeKey(decoded.success);
  if (Result.isFailure(computed))
    return yield* fail("dag", formatMerkleDagError(computed.failure));
  return computed.success;
});

const readKeyFromKeyFile = E.fnUntraced(function* (filePath: string) {
  const json = yield* readJsonInput(filePath, false);
  if (
    isRec(json) &&
    json["tool"] === "proofseam" &&
    json["command"] === "cache" &&
    json["action"] === "key"
  ) {
    const report = S.decodeUnknownResult(CacheReport)(json, {
      onExcessProperty: "error",
    });
    if (Result.isFailure(report) || report.success.key === null)
      return yield* fail(
        "schema",
        `Invalid cache key report: ${Result.isFailure(report) ? report.failure.message : "missing key"}`
      );
    return report.success.key;
  }
  const decoded = decodeMerkleCacheKey(json);
  if (Result.isFailure(decoded))
    return yield* fail("schema", decoded.failure.message);
  return decoded.success;
});

const resolveCacheLookup = E.fnUntraced(function* (
  cacheDir: string,
  keyFlag: Option.Option<string>,
  dagFlag: Option.Option<string>,
  cacheKeyFlag: Option.Option<string>
) {
  const keyFile = Option.getOrUndefined(keyFlag);
  const dagFile = Option.getOrUndefined(dagFlag);
  const cacheKey = Option.getOrUndefined(cacheKeyFlag);
  const count =
    (keyFile === undefined ? 0 : 1) +
    (dagFile === undefined ? 0 : 1) +
    (cacheKey === undefined ? 0 : 1);
  if (count !== 1)
    return yield* fail(
      "usage",
      `Specify exactly one of --key, --dag, or --cache-key\n${CACHE_USAGE}`
    );
  if (keyFile !== undefined) {
    const key = yield* readKeyFromKeyFile(keyFile);
    const lookup: LookupCachedReceiptInput = { cacheDir, key };
    return { lookup, key };
  }
  if (dagFile !== undefined) {
    const key = yield* readKeyFromDagFile(dagFile, false);
    const lookup: LookupCachedReceiptInput = { cacheDir, key };
    return { lookup, key };
  }
  const lookup: LookupCachedReceiptInput = {
    cacheDir,
    cacheKey: cacheKey ?? "",
  };
  return { lookup, key: null };
});

export const executeVerify = (cfg: {
  readonly moduleName: Option.Option<string>;
  readonly project: Option.Option<string>;
  readonly source: Option.Option<string>;
  readonly cwd: Option.Option<string>;
  readonly sandbox: Option.Option<string>;
  readonly specHash: Option.Option<string>;
  readonly show: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const moduleName = Option.getOrUndefined(cfg.moduleName);
    if (moduleName === undefined)
      return yield* fail(
        "usage",
        `verify needs exactly one MODULE\n${VERIFY_USAGE}`
      );
    const sandboxRaw = Option.getOrUndefined(cfg.sandbox);
    const sandbox =
      sandboxRaw === undefined ? undefined : decodeSandbox(sandboxRaw);
    if (sandbox !== undefined && Result.isFailure(sandbox))
      return yield* fail("usage", `Invalid --sandbox: ${sandboxRaw ?? ""}`);
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* fail("usage", "--theorem requires --show");
    const cwd = path.resolve(Option.getOrUndefined(cfg.cwd) ?? ".");
    const project = Option.getOrUndefined(cfg.project) ?? "lean";
    const sourcePath =
      Option.getOrUndefined(cfg.source) ??
      path.join(project, `${Str.replaceAll(".", "/")(moduleName)}.lean`);
    const pinned = Option.getOrUndefined(cfg.specHash);
    if (cfg.show) {
      const theoremsRes = E.try({
        try: () => {
          const out: Array<string> = [];
          for (const raw of cfg.theorem) {
            for (const part of Str.split(",")(raw)) {
              const name = Str.trim(part);
              if (name === "")
                throw fail("usage", "Empty theorem name in --theorem");
              out.push(name);
            }
          }
          return out;
        },
        catch: (e) =>
          S.is(ProofseamCliError)(e) ? e : fail("usage", "Invalid --theorem"),
      });
      const theorems = yield* theoremsRes;
      const exit = yield* E.exit(
        V.inspectStatements({
          config: {
            projectDir: path.resolve(cwd, project),
            workspaceDir: cwd,
            zeroCache: true,
            ...(sandbox === undefined ? {} : { sandboxMode: sandbox.success }),
          },
          request: {
            moduleName,
            sourcePath,
            ...(theorems.length === 0 ? {} : { theorems }),
            ...(pinned === undefined ? {} : { specHash: pinned }),
          },
        })
      );
      if (Exit.isFailure(exit)) {
        return {
          output: `verify: ${errorMessage(exit.cause)}`,
          exitCode: 2,
        } satisfies CliResult;
      }
      const report = exit.value;
      const output = cfg.json
        ? yield* encStatementInspect(report).pipe(
            E.mapError((e) => fail("encode", String(e)))
          )
        : V.formatStatementInspectReport(report);
      return { output, exitCode: 0 } satisfies CliResult;
    }
    const specPin =
      pinned === undefined
        ? Result.succeed(UNPINNED)
        : S.decodeResult(C.Sha256Digest)(pinned);
    if (Result.isFailure(specPin)) {
      return {
        output: `verify: ${moduleName} invalid spec hash pin: ${pinned ?? ""}`,
        exitCode: 2,
      } satisfies CliResult;
    }
    const exit = yield* E.exit(
      verifyModules({
        config: {
          projectDir: path.resolve(cwd, project),
          workspaceDir: cwd,
          ...(sandbox === undefined ? {} : { sandboxMode: sandbox.success }),
        },
        requests: [{ moduleName, specHash: specPin.success, sourcePath }],
      })
    );
    if (Exit.isFailure(exit)) {
      return {
        output: `verify: ${errorMessage(exit.cause)}`,
        exitCode: 2,
      } satisfies CliResult;
    }
    const receipt = exit.value[0];
    if (receipt === undefined)
      return yield* fail("encode", "verifier returned no receipt");
    if (pinned !== undefined && pinned !== receipt.specHash) {
      return {
        output: `verify: ${moduleName} spec hash ${receipt.specHash} != pinned ${pinned}`,
        exitCode: 2,
      } satisfies CliResult;
    }
    const output = cfg.json
      ? yield* encReceipts(exit.value).pipe(
          E.mapError((e) => fail("encode", String(e)))
        )
      : `verify: ${moduleName} kernel-checked ${String(receipt.theoremCount)} theorems | spec ${receipt.specHash} | ${receipt.toolchain}`;
    return { output, exitCode: 0 } satisfies CliResult;
  });

export const executeGate = (cfg: {
  readonly name: Option.Option<string>;
  readonly inputArg: Option.Option<string>;
  readonly inputFlag: Option.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const decodedName = decodeGateName(Option.getOrUndefined(cfg.name));
    if (Result.isFailure(decodedName))
      return yield* fail(
        "usage",
        `gate needs a gate name and input\n${GATE_USAGE}`
      );
    const name = decodedName.success;
    const inputFlag = Option.getOrUndefined(cfg.inputFlag);
    const inputPos = Option.getOrUndefined(cfg.inputArg);
    if (inputFlag !== undefined && inputPos !== undefined)
      return yield* fail("usage", "Use either INPUT or --input, not both");
    const input = inputFlag ?? inputPos;
    const raw = yield* readGateInput(input);
    if (Result.isFailure(raw))
      return yield* finishGate(gateFailure(name, "io", raw.failure));
    const json = decJson(raw.success);
    if (Result.isFailure(json))
      return yield* finishGate(
        gateFailure(name, "schema", `Invalid JSON: ${json.failure.message}`)
      );
    if (name === "stateful-drift") {
      const verdict = yield* statefulDrift(json.success);
      return yield* finishGate({
        tool: "proofseam",
        command: "gate",
        gate: name,
        ok: verdict.verdict === "PASS_SEALED",
        verdict,
        error: null,
      });
    }
    const evaluated = evaluateGate(name, json.success);
    if (Result.isFailure(evaluated))
      return yield* finishGate(gateFailure(name, "schema", evaluated.failure));
    const verdict = evaluated.success;
    return yield* finishGate({
      tool: "proofseam",
      command: "gate",
      gate: name,
      ok: verdict.accepted,
      verdict,
      error: null,
    });
  });

export const executeCache = (cfg: {
  readonly action: Option.Option<string>;
  readonly inputArg: Option.Option<string>;
  readonly inputFlag: Option.Option<string>;
  readonly key: Option.Option<string>;
  readonly dag: Option.Option<string>;
  readonly cacheKey: Option.Option<string>;
  readonly receipt: Option.Option<string>;
  readonly cacheDir: Option.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const decodedAction = S.decodeUnknownResult(CacheAction)(
      Option.getOrUndefined(cfg.action)
    );
    if (Result.isFailure(decodedAction))
      return yield* fail(
        "usage",
        `cache needs a subcommand (key|put|get|verify)\n${CACHE_USAGE}`
      );
    const action = decodedAction.success;
    const inputFlag = Option.getOrUndefined(cfg.inputFlag);
    const inputPos = Option.getOrUndefined(cfg.inputArg);
    const keyFile = Option.getOrUndefined(cfg.key);
    const dagFile = Option.getOrUndefined(cfg.dag);
    const cacheKey = Option.getOrUndefined(cfg.cacheKey);
    const receiptFile = Option.getOrUndefined(cfg.receipt);
    const cacheDirFlag = Option.getOrUndefined(cfg.cacheDir);

    if (action === "key") {
      if (
        keyFile !== undefined ||
        dagFile !== undefined ||
        cacheKey !== undefined ||
        receiptFile !== undefined ||
        cacheDirFlag !== undefined
      )
        return yield* fail(
          "usage",
          `Unexpected flag for cache key\n${CACHE_USAGE}`
        );
      if (inputFlag !== undefined && inputPos !== undefined)
        return yield* fail("usage", "Use either INPUT or --input, not both");
      const key = yield* readKeyFromDagFile(inputFlag ?? inputPos, true);
      return yield* finishCache(
        {
          tool: "proofseam",
          command: "cache",
          action: "key",
          ok: true,
          hit: null,
          status: "ok",
          cacheDir: null,
          entryPath: null,
          key,
          entry: null,
          reason: null,
        },
        cfg.json,
        0
      );
    }

    if (inputPos !== undefined || inputFlag !== undefined)
      return yield* fail(
        "usage",
        `Unexpected input argument for cache ${action}\n${CACHE_USAGE}`
      );

    const cacheDir = cacheDirFlag ?? DEFAULT_MERKLE_CACHE_DIR;

    if (action === "put") {
      if (cacheKey !== undefined)
        return yield* fail(
          "usage",
          `cache put does not accept --cache-key\n${CACHE_USAGE}`
        );
      if ((keyFile === undefined) === (dagFile === undefined))
        return yield* fail(
          "usage",
          `cache put needs exactly one of --key or --dag\n${CACHE_USAGE}`
        );
      if (receiptFile === undefined)
        return yield* fail(
          "usage",
          `cache put needs --receipt PATH\n${CACHE_USAGE}`
        );
      const key =
        keyFile !== undefined
          ? yield* readKeyFromKeyFile(keyFile)
          : yield* readKeyFromDagFile(dagFile, false);
      const receiptJson = yield* readJsonInput(receiptFile, false);
      const receiptDec = decodeVerificationReceipt(receiptJson);
      if (Result.isFailure(receiptDec))
        return yield* fail("schema", receiptDec.failure.message);
      const stored = putCachedReceipt({
        cacheDir,
        key,
        receipt: receiptDec.success,
      });
      if (Result.isFailure(stored))
        return yield* mapStoreError(stored.failure, false);
      return yield* finishCache(
        {
          tool: "proofseam",
          command: "cache",
          action: "put",
          ok: true,
          hit: null,
          status: "ok",
          cacheDir,
          entryPath: stored.success.entryPath,
          key: stored.success.entry.key,
          entry: stored.success.entry,
          reason: null,
        },
        cfg.json,
        0
      );
    }

    if (receiptFile !== undefined)
      return yield* fail(
        "usage",
        `cache ${action} does not accept --receipt\n${CACHE_USAGE}`
      );

    const { lookup, key } = yield* resolveCacheLookup(
      cacheDir,
      cfg.key,
      cfg.dag,
      cfg.cacheKey
    );

    if (action === "get") {
      const res = getCachedReceipt(lookup);
      if (Result.isFailure(res)) return yield* mapStoreError(res.failure, true);
      const found = res.success;
      if (found._tag === "Hit") {
        return yield* finishCache(
          {
            tool: "proofseam",
            command: "cache",
            action: "get",
            ok: true,
            hit: true,
            status: "hit",
            cacheDir,
            entryPath: found.entryPath,
            key: found.entry.key,
            entry: found.entry,
            reason: null,
          },
          cfg.json,
          0
        );
      }
      if (found._tag === "Miss") {
        return yield* finishCache(
          {
            tool: "proofseam",
            command: "cache",
            action: "get",
            ok: false,
            hit: false,
            status: "miss",
            cacheDir,
            entryPath: found.entryPath,
            key,
            entry: null,
            reason: "cache miss",
          },
          cfg.json,
          2
        );
      }
      return yield* finishCache(
        {
          tool: "proofseam",
          command: "cache",
          action: "get",
          ok: false,
          hit: false,
          status: "tampered",
          cacheDir,
          entryPath: found.entryPath,
          key,
          entry: null,
          reason: `${found.reason}: ${found.message}`,
        },
        cfg.json,
        2
      );
    }

    const res = verifyCachedReceipt(lookup);
    if (Result.isFailure(res)) return yield* mapStoreError(res.failure, true);
    const verified = res.success;
    return yield* finishCache(
      {
        tool: "proofseam",
        command: "cache",
        action: "verify",
        ok: verified.ok,
        hit: verified.status === "hit",
        status: verified.status,
        cacheDir,
        entryPath: verified.entryPath,
        key: verified.entry?.key ?? key,
        entry: verified.entry,
        reason: verified.reason,
      },
      cfg.json,
      verified.ok ? 0 : 2
    );
  });
