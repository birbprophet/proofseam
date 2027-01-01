import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as O from "effect/Option";
import * as Res from "effect/Result";
import * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  parseAuditTimeoutMs,
  truncateDiagnosticTail,
} from "./audit-diagnostics.ts";
import { runIsolatedControl, runIsolatedControls } from "./audit-runner.ts";
import { cliFormatOps, type RealizeCliError } from "./cli-format.ts";
import {
  auditRustCrate,
  type CrateAllowlist,
  type CrateAuditReport,
} from "./crate-audit.ts";
import type { TraceSeamAuditRefusal } from "./trace-audit.ts";
import {
  hashEntrypointFile,
  parseTraceJsonl,
  runTraceCommand,
  type TraceSideSteps,
} from "./trace-diff.ts";

const fileSide = E.fnUntraced(function* (
  cwd: string,
  file: string,
  entry: string | undefined,
  label: string
) {
  const text = yield* cliFormatOps.readText(
    path.resolve(cwd, file),
    `${label} trace`
  );
  const steps = yield* E.fromResult(parseTraceJsonl(text)).pipe(
    E.mapError((e) =>
      cliFormatOps.fail("trace", `${label} trace ${file}: ${e.message}`)
    )
  );
  if (entry === undefined)
    return {
      entry: { entrypoint: file, digest: C.sha256Digest(text) },
      steps,
    } satisfies TraceSideSteps;
  const d = hashEntrypointFile(cwd, entry);
  if (O.isNone(d))
    return yield* cliFormatOps.fail(
      "io",
      `${label} entrypoint must be a regular file inside the working directory without symbolic links: ${entry}`
    );
  return {
    entry: { entrypoint: entry, digest: d.value },
    steps,
  } satisfies TraceSideSteps;
});

const rejectedCrateReport = (i: {
  readonly dir: string;
  readonly trimWorkspace: boolean;
  readonly excludeCfgTest: boolean;
  readonly maxFileBytes: number | undefined;
  readonly allowlist: CrateAllowlist;
  readonly errorTail: string;
}): CrateAuditReport => ({
  crate: i.dir,
  crateName: null,
  edition: null,
  verdict: "rejected",
  options: {
    trimWorkspace: i.trimWorkspace,
    excludeCfgTest: i.excludeCfgTest,
    maxFileBytes: i.maxFileBytes ?? 262_144,
    maxFiles: 0,
    maxTotalBytes: 0,
    maxDepth: 0,
    allowlist: i.allowlist,
  },
  workspaceRoot: null,
  workspaceTrimmed: false,
  memberPaths: [],
  fileCount: 0,
  crateSourceHash: null,
  allowlistDigest: "",
  functions: [],
  targetFunctions: [],
  excludedFunctions: [],
  issues: [i.errorTail],
  diagnostics: [],
});

interface TraceDiffLegacyFlags {
  readonly refTrace: O.Option<string>;
  readonly portTrace: O.Option<string>;
  readonly refCmd: O.Option<string>;
  readonly portCmd: O.Option<string>;
  readonly seam: O.Option<string>;
  readonly refEntry: O.Option<string>;
  readonly portEntry: O.Option<string>;
  readonly negativeControl: O.Option<string>;
  readonly negativeControlTrace: O.Option<string>;
  readonly negativeControlCmd: O.Option<string>;
  readonly negativeControlEntry: O.Option<string>;
  readonly tolerance: O.Option<string>;
  readonly fieldTolerance: O.Option<string>;
  readonly minTicks: O.Option<string>;
  readonly maxTicks: O.Option<string>;
  readonly seed: O.Option<string>;
  readonly timeoutMs: O.Option<string>;
  readonly auditTimeoutMs: O.Option<string>;
  readonly outReceipt: O.Option<string>;
  readonly outVector: O.Option<string>;
  readonly float32: boolean;
  readonly requireStateRevisit: boolean;
}

const hasLegacyTraceDiffFlags = (cfg: TraceDiffLegacyFlags): boolean =>
  cliFormatOps.ov(cfg.refTrace) !== undefined ||
  cliFormatOps.ov(cfg.portTrace) !== undefined ||
  cliFormatOps.ov(cfg.refCmd) !== undefined ||
  cliFormatOps.ov(cfg.portCmd) !== undefined ||
  cliFormatOps.ov(cfg.seam) !== undefined ||
  cliFormatOps.ov(cfg.refEntry) !== undefined ||
  cliFormatOps.ov(cfg.portEntry) !== undefined ||
  cliFormatOps.ov(cfg.negativeControl) !== undefined ||
  cliFormatOps.ov(cfg.negativeControlTrace) !== undefined ||
  cliFormatOps.ov(cfg.negativeControlCmd) !== undefined ||
  cliFormatOps.ov(cfg.negativeControlEntry) !== undefined ||
  cliFormatOps.ov(cfg.tolerance) !== undefined ||
  cliFormatOps.ov(cfg.fieldTolerance) !== undefined ||
  cliFormatOps.ov(cfg.minTicks) !== undefined ||
  cliFormatOps.ov(cfg.maxTicks) !== undefined ||
  cliFormatOps.ov(cfg.seed) !== undefined ||
  cliFormatOps.ov(cfg.timeoutMs) !== undefined ||
  cliFormatOps.ov(cfg.auditTimeoutMs) !== undefined ||
  cliFormatOps.ov(cfg.outReceipt) !== undefined ||
  cliFormatOps.ov(cfg.outVector) !== undefined ||
  cfg.float32 ||
  cfg.requireStateRevisit;

const resolveTraceDiffSides = E.fnUntraced(function* (i: {
  readonly cfg: TraceDiffLegacyFlags;
  readonly cwd: string;
  readonly seed: string | undefined;
  readonly maxTicks: number | undefined;
  readonly timeoutMs: number | undefined;
  readonly auditTimeoutMs: number | undefined;
}) {
  const { cfg, cwd, seed, maxTicks, timeoutMs, auditTimeoutMs } = i;
  const runSide = (
    tr: string | undefined,
    cmd: string | undefined,
    entry: string | undefined,
    label: string
  ) =>
    tr !== undefined
      ? fileSide(cwd, tr, entry, label)
      : runTraceCommand({
          cwd,
          command: cmd ?? "",
          entry,
          label,
          seed,
          maxTicks,
          timeoutMs,
          auditTimeoutMs,
        }).pipe(E.mapError((e) => cliFormatOps.fail("trace", e.message)));
  const reqSide = (k: "ref" | "port", label: string) => {
    const [tr, cmd, ent] =
      k === "ref"
        ? [
            cliFormatOps.ov(cfg.refTrace),
            cliFormatOps.ov(cfg.refCmd),
            cliFormatOps.ov(cfg.refEntry),
          ]
        : [
            cliFormatOps.ov(cfg.portTrace),
            cliFormatOps.ov(cfg.portCmd),
            cliFormatOps.ov(cfg.portEntry),
          ];
    if ((tr === undefined) === (cmd === undefined))
      return cliFormatOps.fail(
        "usage",
        `Use exactly one of --${k}-trace and --${k}-cmd`
      );
    return runSide(tr, cmd, ent, label);
  };
  const [nT, nC, nE] = [
    cliFormatOps.ov(cfg.negativeControl) ??
      cliFormatOps.ov(cfg.negativeControlTrace),
    cliFormatOps.ov(cfg.negativeControlCmd),
    cliFormatOps.ov(cfg.negativeControlEntry),
  ];
  if (nT !== undefined && nC !== undefined)
    return yield* cliFormatOps.fail("usage", "Use one negative control source");
  const [refRes, portRes] = yield* E.all(
    [E.result(reqSide("ref", "reference")), E.result(reqSide("port", "port"))],
    { concurrency: 2 }
  );
  if (Res.isFailure(refRes) || Res.isFailure(portRes)) {
    const msgs = A.filter(
      [
        Res.isFailure(refRes) ? refRes.failure.message : "",
        Res.isFailure(portRes) ? portRes.failure.message : "",
      ],
      Str.isNonEmpty
    );
    let firstCode: RealizeCliError["code"] = "trace";
    if (Res.isFailure(refRes)) firstCode = refRes.failure.code;
    else if (Res.isFailure(portRes)) firstCode = portRes.failure.code;
    return yield* cliFormatOps.fail(firstCode, A.join(msgs, "\n"));
  }
  const [ref, port] = [refRes.success, portRes.success];
  const neg =
    nT !== undefined || nC !== undefined
      ? yield* runSide(nT, nC, nE, "negative control")
      : undefined;
  return { ref, port, neg };
});

const collectTraceAuditReceipts = E.fnUntraced(function* (i: {
  readonly cwd: string;
  readonly receipts: ReadonlyArray<string>;
  readonly timeoutCfg: {
    readonly timeoutMs?: number;
    readonly maxTimeoutRetries: 0;
  };
}) {
  const { cwd, receipts, timeoutCfg } = i;
  const receiptEntries: Array<{
    readonly path: string;
    readonly value: unknown;
  }> = [];
  const receiptRefusals: Array<TraceSeamAuditRefusal> = [];
  if (receipts.length > 0) {
    const parsedMap = new Map<string, { readonly value: unknown }>();
    const receiptBatch = yield* runIsolatedControls(
      A.map(receipts, (p, idx) => ({
        id: `receipt:${String(idx)}:${p}`,
        run: () =>
          cliFormatOps.readText(path.resolve(cwd, p), "Receipt").pipe(
            E.map((t) => {
              const parsed = Res.map(C.parseStrictJson(t), C.reviveTraceJson);
              if (Res.isFailure(parsed)) {
                return {
                  status: "FAIL" as const,
                  exitCode: 1,
                  stderr: `Receipt parse error (${p}): ${parsed.failure.message}`,
                };
              }
              parsedMap.set(`receipt:${String(idx)}:${p}`, {
                value: parsed.success,
              });
              return {
                status: "PASS" as const,
                exitCode: 0,
              };
            }),
            E.catch((e) =>
              E.succeed({
                status: "INFRA_ERROR" as const,
                exitCode: null,
                stderr: e.message,
              })
            )
          ),
      })),
      timeoutCfg
    );
    for (const ctrl of receiptBatch.controls) {
      const parsed = parsedMap.get(ctrl.id);
      if (ctrl.status === "PASS" && parsed !== undefined) {
        receiptEntries.push({
          path: ctrl.id,
          value: parsed.value,
        });
      } else {
        receiptRefusals.push({
          seamId: "*",
          reason: "malformed-receipt",
          message:
            ctrl.errorTail !== ""
              ? `${ctrl.id}: ${ctrl.errorTail}`
              : `${ctrl.id}: ${ctrl.status}`,
        });
      }
    }
  }
  return { receiptEntries, receiptRefusals };
});

const hashManifestEntrypoints = (
  cwd: string,
  seams: ReadonlyArray<{
    readonly referenceEntrypoint: string;
    readonly portEntrypoint: string;
  }>
): Map<string, string> => {
  const live = new Map<string, string>();
  for (const s of seams)
    for (const ent of [s.referenceEntrypoint, s.portEntrypoint]) {
      const d = hashEntrypointFile(cwd, ent);
      if (O.isSome(d)) live.set(ent, d.value);
    }
  return live;
};

const CLI_CTX = E.runSync(
  E.cached(
    E.uninterruptible(
      E.suspend(() =>
        Layer.buildWithScope(NodeServices.layer, Scope.makeUnsafe())
      )
    )
  )
);

const runSingleCrateControl = E.fnUntraced(function* (i: {
  readonly cwd: string;
  readonly dir: string;
  readonly trimWorkspace: boolean;
  readonly excludeCfgTest: boolean;
  readonly maxFileBytes: number | undefined;
  readonly allowExternal: boolean;
  readonly allowlist: CrateAllowlist;
  readonly auditTimeoutMs: number | undefined;
}) {
  let candidateReport: CrateAuditReport | undefined;
  const ctrl = yield* runIsolatedControl(
    {
      id: i.dir,
      run: () =>
        auditRustCrate({
          cwd: i.cwd,
          crateDir: i.dir,
          trimWorkspace: i.trimWorkspace,
          excludeCfgTest: i.excludeCfgTest,
          maxFileBytes: i.maxFileBytes,
          allowExternal: i.allowExternal,
          allowlist: i.allowlist,
        }).pipe(
          E.map((r) => {
            candidateReport = r;
            return {
              status:
                r.verdict === "pass" ? ("PASS" as const) : ("FAIL" as const),
              exitCode: r.verdict === "pass" ? 0 : 1,
              stderr: A.join(r.issues, "\n"),
            };
          }),
          E.catch((e) =>
            E.succeed({
              status: "INFRA_ERROR" as const,
              exitCode: null,
              stderr: truncateDiagnosticTail(e.message, {}).text,
            })
          )
        ),
    },
    {
      ...(i.auditTimeoutMs === undefined
        ? {}
        : { timeoutMs: i.auditTimeoutMs }),
      maxTimeoutRetries: 0,
    }
  );
  return { ctrl, candidateReport };
});

const resolveAuditTargets = (i: {
  readonly cwd: string;
  readonly dArg: string | undefined;
  readonly allowExternal: boolean;
  readonly es: NonNullable<C.ProofseamConfig["realize"]>["crates"];
}) =>
  i.dArg === undefined
    ? A.map(i.es, (e) => ({ dir: e.path, entry: e, ext: false }))
    : [
        {
          dir: i.dArg,
          entry: cliFormatOps.ov(
            A.findFirst(
              i.es,
              (e) =>
                cliFormatOps.norm(e.path) ===
                cliFormatOps.norm(
                  path.relative(i.cwd, path.resolve(i.cwd, i.dArg ?? ""))
                )
            )
          ),
          ext: i.allowExternal,
        },
      ];

const parseTraceDiffNumericOpts = E.fnUntraced(function* (
  cfg: TraceDiffLegacyFlags
) {
  const minTicks = yield* cliFormatOps.useRes(
    cliFormatOps.intOpt(cliFormatOps.ov(cfg.minTicks), "--min-ticks", 1)
  );
  const maxTicks = yield* cliFormatOps.useRes(
    cliFormatOps.intOpt(cliFormatOps.ov(cfg.maxTicks), "--max-ticks", 1)
  );
  const timeoutMs = yield* cliFormatOps.useRes(
    cliFormatOps.intOpt(cliFormatOps.ov(cfg.timeoutMs), "--timeout-ms", 1)
  );
  const auditTimeoutMs = yield* cliFormatOps.useRes(
    parseAuditTimeoutMs(cliFormatOps.ov(cfg.auditTimeoutMs))
  );
  const tol = yield* cliFormatOps.useRes(
    cliFormatOps.parseTol(
      cliFormatOps.ov(cfg.tolerance) ?? "exact",
      cfg.float32,
      cliFormatOps.ov(cfg.fieldTolerance)
    )
  );
  return { minTicks, maxTicks, timeoutMs, auditTimeoutMs, tol };
});

const writeTraceDiffOutputs = E.fnUntraced(function* (i: {
  readonly cwd: string;
  readonly outReceipt: string | undefined;
  readonly outVector: string | undefined;
  readonly receipt: unknown;
  readonly vector: unknown;
}) {
  if (i.outReceipt !== undefined)
    yield* cliFormatOps.writeOut(
      path.resolve(i.cwd, i.outReceipt),
      `${C.encodeTraceJson(i.receipt)}\n`
    );
  if (i.outVector !== undefined && i.vector !== undefined)
    yield* cliFormatOps.writeOut(
      path.resolve(i.cwd, i.outVector),
      `${C.encodeTraceJson(i.vector)}\n`
    );
});

export const cliHelperOps = {
  rejectedCrateReport,
  runSingleCrateControl,
  resolveAuditTargets,
  parseTraceDiffNumericOpts,
  writeTraceDiffOutputs,
  hasLegacyTraceDiffFlags,
  resolveTraceDiffSides,
  collectTraceAuditReceipts,
  hashManifestEntrypoints,
  CLI_CTX,
};
