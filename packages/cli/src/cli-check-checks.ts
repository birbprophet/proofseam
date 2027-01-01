import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as B from "./boundary-gate.ts";
import * as Sh from "./cli-shared.ts";
import * as Lk from "./lock-command.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

const checkOut = (
  kind: Sh.DeclaredCheckKind,
  id: string,
  ok: boolean,
  exitCode: number,
  summary: string,
  report?: unknown
): Sh.DeclaredCheckOutcome => ({
  kind,
  id,
  ok,
  exitCode,
  summary,
  ...(report === undefined ? {} : { report }),
});

const isolateDeclaredCheck = <Err, Env>(
  kind: Sh.DeclaredCheckKind,
  id: string,
  eff: E.Effect<Sh.DeclaredCheckOutcome, Err, Env>
): E.Effect<Sh.DeclaredCheckOutcome, never, Env> =>
  E.map(E.exit(eff), (ex) =>
    Exit.isFailure(ex)
      ? checkOut(kind, id, false, 1, Sh.errorMessage(ex.cause))
      : ex.value
  );

const requireConfinedFile = E.fnUntraced(function* (
  cwd: string,
  rel: string,
  label: string
) {
  const abs = path.resolve(cwd, rel);
  if (Sh.insideCwd({ cwd, file: abs }) === undefined)
    return yield* cf("config", `${label} escapes repo root: ${rel}`);
  const ok = yield* Sh.regularFile({ cwd, rel });
  if (!ok) return yield* cf("config", `${label} not found: ${rel}`);
  return abs;
});

const rejectLeadingDash = (value: string, label: string) =>
  T.startsWith("-")(value)
    ? E.fail(cf("config", `${label} must not start with '-': ${value}`))
    : E.void;

const runContractLockCheck = (cwd: string, lock: C.ContractLockCheckConfig) =>
  isolateDeclaredCheck(
    "contract-lock",
    lock.manifest,
    E.gen(function* () {
      const manifestFile = yield* requireConfinedFile(
        cwd,
        lock.manifest,
        "Contract lock manifest"
      );
      const baseManifestFile =
        lock.baseManifest === undefined
          ? undefined
          : yield* requireConfinedFile(
              cwd,
              lock.baseManifest,
              "Contract lock base manifest"
            );
      const observedFile =
        lock.observed === undefined
          ? undefined
          : yield* requireConfinedFile(
              cwd,
              lock.observed,
              "Contract lock observed invariants"
            );
      const result = yield* Lk.executeLock({
        workflows: [],
        check: true,
        update: false,
        manifest: O.some(manifestFile),
        baseManifest: O.fromNullishOr(baseManifestFile),
        observed: O.fromNullishOr(observedFile),
        cwd: O.some(cwd),
        script: [],
        governance: [],
        replace: [],
        allowContinueOnError: false,
        json: true,
      });
      const parsed = Sh.decJson(result.output);
      const report = R.isSuccess(parsed) ? parsed.success : undefined;
      return checkOut(
        "contract-lock",
        lock.manifest,
        result.exitCode === 0,
        result.exitCode,
        result.output,
        report
      );
    })
  );

const receiptFileId = (targetPath: string): string | undefined => {
  try {
    const st = fs.lstatSync(targetPath, {
      bigint: true,
      throwIfNoEntry: false,
    });
    return st === undefined ? undefined : `${String(st.dev)}:${String(st.ino)}`;
  } catch {
    return undefined;
  }
};

export const cliCheckChecksOps = {
  checkOut,
  isolateDeclaredCheck,
  decodeBoundaryGateFile: E.fnUntraced(function* (cwd: string, rel: string) {
    const file = yield* requireConfinedFile(cwd, rel, "Boundary gate input");
    const raw = yield* E.try({
      try: () => Sh.readUtf8Strict(file),
      catch: () => cf("io", `Boundary gate input unreadable: ${rel}`),
    });
    const parsed = C.parseStrictJson(raw);
    if (R.isFailure(parsed)) return R.fail(parsed.failure.message);
    const decoded = S.decodeUnknownResult(B.BoundaryGateInput)(
      parsed.success,
      Sh.STRICT
    );
    return R.isFailure(decoded)
      ? R.fail(decoded.failure.message)
      : R.succeed(decoded.success);
  }),
  finishBoundaryGate: (
    rel: string,
    targetCwd: string,
    input: typeof B.BoundaryGateInput.Type
  ): Sh.DeclaredCheckOutcome => {
    const verifiedCwd = Sh.verifyUnlinkedPath({
      targetPath: targetCwd,
      kind: "directory",
      label: "Boundary gate cwd",
    });
    if (R.isFailure(verifiedCwd))
      return checkOut("gate:boundary", rel, false, 1, verifiedCwd.failure);
    const verdict = B.evaluateBoundaryGate({
      ...input,
      cwd: verifiedCwd.success,
    });
    if (R.isFailure(verdict))
      return checkOut("gate:boundary", rel, false, 1, verdict.failure);
    const summary = verdict.success.accepted
      ? `boundary ok (${String(verdict.success.reachable.length)} reachable)`
      : A.join(
          A.map(verdict.success.refusals, (r) => `[${r.check}] ${r.reason}`),
          "; "
        );
    return checkOut(
      "gate:boundary",
      rel,
      verdict.success.accepted,
      verdict.success.accepted ? 0 : 2,
      summary,
      verdict.success
    );
  },
  validateTraceDiffInputs: E.fnUntraced(function* (
    cwd: string,
    diff: C.TraceDiffCheckConfig,
    verifyOutputPath: (
      cwd: string,
      rel: string
    ) => E.Effect<string, Sh.ProofseamCliError>
  ) {
    yield* rejectLeadingDash(diff.seam, "Trace diff seam");
    const inputPaths: ReadonlyArray<readonly [string | undefined, string]> = [
      [diff.refTrace, "Reference trace"],
      [diff.portTrace, "Port trace"],
      [diff.refEntry, "Reference entrypoint"],
      [diff.portEntry, "Port entrypoint"],
      [diff.negativeControlTrace, "Negative control trace"],
      [diff.negativeControlEntry, "Negative control entrypoint"],
    ];
    for (const [rel, label] of inputPaths) {
      if (rel !== undefined) {
        yield* rejectLeadingDash(rel, label);
        yield* requireConfinedFile(cwd, rel, label);
      }
    }
    if (diff.outReceipt !== undefined) {
      yield* rejectLeadingDash(diff.outReceipt, "Output receipt");
      yield* verifyOutputPath(cwd, diff.outReceipt);
    }
    if (diff.outVector !== undefined) {
      yield* rejectLeadingDash(diff.outVector, "Output vector");
      yield* verifyOutputPath(cwd, diff.outVector);
    }
    if (diff.refCmd !== undefined)
      yield* rejectLeadingDash(diff.refCmd, "Reference command");
    if (diff.portCmd !== undefined)
      yield* rejectLeadingDash(diff.portCmd, "Port command");
    if (diff.negativeControlCmd !== undefined)
      yield* rejectLeadingDash(
        diff.negativeControlCmd,
        "Negative control command"
      );
  }),
  formatTraceDiffArgs: (
    cwd: string,
    diff: C.TraceDiffCheckConfig,
    timeoutMs: number | undefined
  ): ReadonlyArray<string> => {
    const fieldTol =
      diff.fieldTolerance === undefined
        ? undefined
        : A.join(
            A.map(Rec.toEntries(diff.fieldTolerance), ([k, v]) => `${k}=${v}`),
            ","
          );
    return [
      "trace-diff",
      `--cwd=${cwd}`,
      `--seam=${diff.seam}`,
      ...(diff.refTrace === undefined ? [] : [`--ref-trace=${diff.refTrace}`]),
      ...(diff.refCmd === undefined ? [] : [`--ref-cmd=${diff.refCmd}`]),
      ...(diff.portTrace === undefined
        ? []
        : [`--port-trace=${diff.portTrace}`]),
      ...(diff.portCmd === undefined ? [] : [`--port-cmd=${diff.portCmd}`]),
      ...(diff.refEntry === undefined ? [] : [`--ref-entry=${diff.refEntry}`]),
      ...(diff.portEntry === undefined
        ? []
        : [`--port-entry=${diff.portEntry}`]),
      ...(diff.negativeControlTrace === undefined
        ? []
        : [`--negative-control-trace=${diff.negativeControlTrace}`]),
      ...(diff.negativeControlCmd === undefined
        ? []
        : [`--negative-control-cmd=${diff.negativeControlCmd}`]),
      ...(diff.negativeControlEntry === undefined
        ? []
        : [`--negative-control-entry=${diff.negativeControlEntry}`]),
      ...(diff.tolerance === undefined
        ? []
        : [`--tolerance=${diff.tolerance}`]),
      ...(diff.float32 === true ? ["--float32"] : []),
      ...(fieldTol === undefined ? [] : [`--field-tolerance=${fieldTol}`]),
      ...(diff.minTicks === undefined
        ? []
        : [`--min-ticks=${String(diff.minTicks)}`]),
      ...(diff.maxTicks === undefined
        ? []
        : [`--max-ticks=${String(diff.maxTicks)}`]),
      ...(diff.seed === undefined ? [] : [`--seed=${String(diff.seed)}`]),
      ...(diff.timeoutMs === undefined
        ? []
        : [`--timeout-ms=${String(diff.timeoutMs)}`]),
      ...(timeoutMs === undefined
        ? []
        : [`--audit-timeout-ms=${String(timeoutMs)}`]),
      ...(diff.requireStateRevisit === true ? ["--require-state-revisit"] : []),
      ...(diff.outReceipt === undefined
        ? []
        : [`--out-receipt=${diff.outReceipt}`]),
      ...(diff.outVector === undefined
        ? []
        : [`--out-vector=${diff.outVector}`]),
    ];
  },
  runDeclaredChecks: (input: {
    readonly cwd: string;
    readonly cfg: C.ProofseamConfig;
    readonly auditTimeoutMs: number | undefined;
    readonly runBoundaryGateCheck: (
      cwd: string,
      rel: string
    ) => E.Effect<Sh.DeclaredCheckOutcome>;
    readonly traceDiffArgs: (
      cwd: string,
      diff: C.TraceDiffCheckConfig,
      auditTimeoutMs: number | undefined
    ) => E.Effect<ReadonlyArray<string>, Sh.ProofseamCliError>;
    readonly checkTraceAuditEntrypoints: (
      cwd: string,
      raw: string
    ) => E.Effect<void, Sh.ProofseamCliError>;
  }): E.Effect<ReadonlyArray<Sh.DeclaredCheckOutcome>> =>
    E.gen(function* () {
      const {
        auditTimeoutMs,
        cfg,
        checkTraceAuditEntrypoints,
        cwd,
        runBoundaryGateCheck,
        traceDiffArgs,
      } = input;
      const runTraceDiff = (diff: C.TraceDiffCheckConfig) =>
        isolateDeclaredCheck(
          "trace-diff",
          diff.seam,
          E.gen(function* () {
            const args = yield* traceDiffArgs(cwd, diff, auditTimeoutMs);
            const Rl = yield* E.promise(
              () => import("@proofseam/core/realize/cli")
            );
            const res = yield* Rl.runCli(args);
            if (res.exitCode !== 0)
              return checkOut(
                "trace-diff",
                diff.seam,
                false,
                res.exitCode,
                res.output,
                res.traceDiff
              );
            if (res.traceDiff === undefined)
              return checkOut(
                "trace-diff",
                diff.seam,
                false,
                1,
                "trace-diff produced no verdict"
              );
            if (res.traceDiff.verdict !== "equivalent")
              return checkOut(
                "trace-diff",
                diff.seam,
                false,
                1,
                res.output === ""
                  ? `trace-diff verdict was ${res.traceDiff.verdict}`
                  : res.output,
                res.traceDiff
              );
            return checkOut(
              "trace-diff",
              diff.seam,
              true,
              0,
              res.output,
              res.traceDiff
            );
          })
        );
      const runTraceAudit = (audit: C.TraceAuditCheckConfig) =>
        isolateDeclaredCheck(
          "trace-audit",
          audit.manifest,
          E.gen(function* () {
            yield* rejectLeadingDash(audit.manifest, "Trace audit manifest");
            const manifestFile = yield* requireConfinedFile(
              cwd,
              audit.manifest,
              "Trace audit manifest"
            );
            const raw = yield* E.try({
              try: () => Sh.readUtf8Strict(manifestFile),
              catch: () =>
                cf("io", `Trace audit manifest unreadable: ${audit.manifest}`),
            });
            yield* checkTraceAuditEntrypoints(cwd, raw);
            const receipts = audit.receipts ?? [];
            for (const receipt of receipts) {
              yield* rejectLeadingDash(receipt, "Trace audit receipt");
              const abs = path.resolve(cwd, receipt);
              if (Sh.insideCwd({ cwd, file: abs }) === undefined)
                return yield* cf(
                  "config",
                  `Trace audit receipt escapes repo root: ${receipt}`
                );
              const inspected = Sh.inspectUnlinkedPath({
                targetPath: abs,
                kind: "file",
                label: `Trace audit receipt ${receipt}`,
              });
              if (R.isFailure(inspected))
                return yield* cf("config", inspected.failure);
            }
            const timeoutMs = auditTimeoutMs ?? audit.auditTimeoutMs;
            const Rl = yield* E.promise(
              () => import("@proofseam/core/realize/cli")
            );
            const res = yield* Rl.runCli([
              "trace-audit",
              `--cwd=${cwd}`,
              `--manifest=${audit.manifest}`,
              ...(timeoutMs === undefined
                ? []
                : [`--audit-timeout-ms=${String(timeoutMs)}`]),
              ...(receipts.length === 0 ? [] : ["--", ...receipts]),
            ]);
            if (res.exitCode !== 0)
              return checkOut(
                "trace-audit",
                audit.manifest,
                false,
                res.exitCode,
                res.output,
                res.traceAudit
              );
            if (res.traceAudit === undefined)
              return checkOut(
                "trace-audit",
                audit.manifest,
                false,
                1,
                "trace-audit produced no verdict"
              );
            if (!res.traceAudit.ok)
              return checkOut(
                "trace-audit",
                audit.manifest,
                false,
                1,
                res.output === "" ? "trace-audit did not pass" : res.output,
                res.traceAudit
              );
            return checkOut(
              "trace-audit",
              audit.manifest,
              true,
              0,
              res.output,
              res.traceAudit
            );
          })
        );
      const gates = yield* E.forEach(
        cfg.gates ?? [],
        (gate) => runBoundaryGateCheck(cwd, gate.input),
        { concurrency: 1 }
      );
      const locks = yield* E.forEach(
        cfg.contractLocks ?? [],
        (lock) => runContractLockCheck(cwd, lock),
        { concurrency: 1 }
      );
      const failedProducedReceipts = new Set<string>();
      const failedProducedFileIds = new Set<string>();
      const diffs: Array<Sh.DeclaredCheckOutcome> = [];
      for (const diff of cfg.traceChecks?.diffs ?? []) {
        const outcome = yield* runTraceDiff(diff);
        diffs.push(outcome);
        if (!outcome.ok && diff.outReceipt !== undefined) {
          const resolved = path.resolve(cwd, diff.outReceipt);
          failedProducedReceipts.add(resolved);
          const fileId = receiptFileId(resolved);
          if (fileId !== undefined) failedProducedFileIds.add(fileId);
        }
      }
      const audits: Array<Sh.DeclaredCheckOutcome> = [];
      for (const audit of cfg.traceChecks?.audits ?? []) {
        const staleReceipts = A.filter(audit.receipts ?? [], (r) => {
          const resolved = path.resolve(cwd, r);
          if (failedProducedReceipts.has(resolved)) return true;
          const fileId = receiptFileId(resolved);
          return fileId !== undefined && failedProducedFileIds.has(fileId);
        });
        if (staleReceipts.length > 0) {
          audits.push(
            checkOut(
              "trace-audit",
              audit.manifest,
              false,
              1,
              `stale receipt: producer trace-diff failed for ${A.join(staleReceipts, ", ")}`
            )
          );
          continue;
        }
        const auditResult = yield* runTraceAudit(audit);
        audits.push(auditResult);
      }
      return [...gates, ...locks, ...diffs, ...audits];
    }),
};
