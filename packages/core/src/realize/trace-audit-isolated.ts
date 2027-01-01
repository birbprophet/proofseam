import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import type * as SchemaGetter from "effect/SchemaGetter";
import * as S from "effect/String";

import {
  computeTraceDiffReceiptDigest as digestOf,
  encodeTraceJson as encJ,
  TRACE_SEAMS_SCHEMA_VERSION as VER,
  traceDiffReceiptProblems as probsOf,
  type TraceFieldTolerance as FTol,
  TraceSeamRefusalReason,
  TraceTolerance,
  type TraceTolerance as Tol,
  WellFormedString,
} from "../contract/index.ts";
import {
  type AuditTimeoutConfig,
  type ControlBatchReport,
  mergeControlBatchReports,
  runIsolatedControls,
} from "./audit-runner.ts";
import {
  baseOf,
  toleranceAt,
  TraceCoveragePolicy,
  type TraceDiffReceiptWithCoverage,
} from "./trace-diff.ts";

const Pos = T.Int.check(T.isGreaterThanOrEqualTo(1));

export const TraceSeamAuditRefusalReason = T.Union([
  TraceSeamRefusalReason,
  T.Literal("missing-state-revisit"),
]);
export type TraceSeamAuditRefusalReason =
  typeof TraceSeamAuditRefusalReason.Type;

export interface TraceSeamAuditRefusal {
  readonly seamId: string;
  readonly reason: TraceSeamAuditRefusalReason;
  readonly message: string;
}

export interface TraceSeamAuditResult {
  readonly schemaVersion: typeof VER;
  readonly ok: boolean;
  readonly seamsChecked: number;
  readonly passedSeams: ReadonlyArray<string>;
  readonly refusals: ReadonlyArray<TraceSeamAuditRefusal>;
}

export const TraceSeamCoverageRequirement = T.Struct({
  seamId: WellFormedString,
  referenceEntrypoint: WellFormedString,
  portEntrypoint: WellFormedString,
  minTicks: Pos,
  tolerance: TraceTolerance,
  coverage: T.optionalKey(TraceCoveragePolicy),
});
export type TraceSeamCoverageRequirement =
  typeof TraceSeamCoverageRequirement.Type;

export interface TraceSeamAuditIsolatedResult {
  readonly audit: TraceSeamAuditResult;
  readonly controls: ControlBatchReport;
}

function pipeSelf<X>(this: X): X;
function pipeSelf<X, B>(this: X, ab: (a: X) => B): B;
function pipeSelf<X, B, C>(this: X, ab: (a: X) => B, bc: (b: B) => C): C;
function pipeSelf<X, B, C, D>(
  this: X,
  ab: (a: X) => B,
  bc: (b: B) => C,
  cd: (c: C) => D
): D;
function pipeSelf<X, B, C, D, E>(
  this: X,
  ab: (a: X) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E
): E;
function pipeSelf<X, B, C, D, E, F>(
  this: X,
  ab: (a: X) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F
): F;
function pipeSelf(
  this: unknown,
  ...fns: ReadonlyArray<(x: unknown) => unknown>
): unknown {
  return A.reduce(fns, this, (acc, fn) => fn(acc));
}

const makeTransformGetter = <Out, In>(
  transform: (input: In) => Out
): SchemaGetter.Getter<Out, In> => ({
  _tag: "Transform",
  transform,
  pipe: pipeSelf,
});

const fStrict = (c: FTol, r: FTol): boolean => {
  if (c.mode === "exact") return true;
  if (r.mode === "exact") return false;
  if (c.mode === "ulp" && r.mode === "ulp")
    return (
      (c.precision ?? "f64") === (r.precision ?? "f64") &&
      c.maxUlps <= r.maxUlps
    );
  return c.mode === "abs" && r.mode === "abs" && c.epsilon <= r.epsilon;
};

const strictImpl = (c: Tol, r: Tol): boolean => {
  const ps = A.dedupe([
    ...R.keys(c.fieldTolerances ?? {}),
    ...R.keys(r.fieldTolerances ?? {}),
  ]);
  return (
    fStrict(baseOf(c), baseOf(r)) &&
    A.every(ps, (p) =>
      fStrict(
        toleranceAt({ tolerance: c, fieldPath: p }),
        toleranceAt({ tolerance: r, fieldPath: p })
      )
    )
  );
};

const rf = (
  seamId: string,
  reason: TraceSeamAuditRefusalReason,
  message: string
): TraceSeamAuditRefusal => ({
  seamId,
  reason,
  message,
});

export const byRefusalOrder: Order.Order<TraceSeamAuditRefusal> =
  Order.mapInput(
    Order.String,
    (x: TraceSeamAuditRefusal) => `${x.seamId}\0${x.reason}\0${x.message}`
  );

const code = (raw: string) =>
  `\`${S.replaceAll("|", "\\|")(S.replaceAll("`", "'")(S.replaceAll(/\r?\n/gu, " ")(raw)))}\``;

const descTol = (t: Tol) => {
  let b = "exact";
  if (t.mode === "abs") b = `abs:${String(t.epsilon)}`;
  else if (t.mode === "ulp")
    b = `ulp:${String(t.maxUlps)}${t.precision === "f32" ? " (f32)" : ""}`;
  const n = R.keys(t.fieldTolerances ?? {}).length;
  return n === 0 ? b : `${b} + ${String(n)} field overrides`;
};

export const formatTraceDiffText = (
  r: TraceDiffReceiptWithCoverage
): string => {
  const d = r.firstDivergence;
  return A.join(
    [
      `trace-diff: ${r.seamId} ${r.verdict} after ${String(r.ticksChecked)} ticks (min ${String(r.expectedMinTicks)}, tolerance ${descTol(r.tolerance)})`,
      ...(r.coverage === undefined
        ? []
        : [
            `  coverage: requireStateRevisit=${String(r.coverage.requireStateRevisit)} stateRevisited=${String(r.coverage.stateRevisited)} revisits=${String(r.coverage.revisitCount)} unique=${String(r.coverage.uniqueStates)}`,
          ]),
      ...(d
        ? [
            `  first divergence: tick ${String(d.tick)} ${d.phase} ${d.fieldPath}`,
            `  reference: ${d.refValue !== undefined ? encJ(d.refValue) : "(missing)"}`,
            `  port: ${d.portValue !== undefined ? encJ(d.portValue) : "(missing)"}`,
            `  ${d.message}`,
          ]
        : []),
      `receipt: ${r.receiptDigest}`,
    ],
    "\n"
  );
};

export const formatTraceAuditMarkdown = (a: TraceSeamAuditResult): string => {
  const head = `### Proofseam Trace Seams: \`${a.ok ? "PASS" : "REFUSED"}\`\nSeams: \`${String(a.seamsChecked)}\` | Passed: \`${String(a.passedSeams.length)}\``;
  if (a.refusals.length === 0) return head;
  const rows = A.map(
    a.refusals,
    (r) => `| ${code(r.seamId)} | \`${r.reason}\` | ${code(r.message)} |`
  );
  return `${head}\n\n| Seam | Refusal | Detail |\n| --- | --- | --- |\n${A.join(rows, "\n")}`;
};

export const formatTraceAuditText = (a: TraceSeamAuditResult): string =>
  A.join(
    [
      `trace-audit: ${a.ok ? "pass" : "refused"} (${String(a.passedSeams.length)}/${String(a.seamsChecked)} seams)`,
      ...A.map(a.refusals, (r) => `  ${r.seamId}: ${r.reason}: ${r.message}`),
    ],
    "\n"
  );

interface IsolatedDeps {
  readonly decodeReceipt: (
    raw: unknown
  ) => Res.Result<TraceDiffReceiptWithCoverage, string>;
  readonly coverageProblems: (
    r: TraceDiffReceiptWithCoverage
  ) => ReadonlyArray<string>;
  readonly auditImpl: (
    reqs: ReadonlyArray<TraceSeamCoverageRequirement>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ) => TraceSeamAuditResult;
}

const auditIsolated = (
  input: {
    readonly requirements: ReadonlyArray<TraceSeamCoverageRequirement>;
    readonly receipts: ReadonlyArray<unknown>;
    readonly live: ReadonlyMap<string, string>;
    readonly timeoutConfig?: AuditTimeoutConfig | undefined;
  },
  deps: IsolatedDeps
): E.Effect<TraceSeamAuditIsolatedResult> =>
  E.gen(function* () {
    const baseCfg: AuditTimeoutConfig = {
      ...input.timeoutConfig,
      maxTimeoutRetries: 0,
    };
    const perSeamPassed = new Set<string>();
    const allRefusals: Array<TraceSeamAuditRefusal> = [];
    const seenRefusals = new Set<string>();
    const addRefusal = (r: TraceSeamAuditRefusal) => {
      const k = `${r.seamId}\0${r.reason}\0${r.message}`;
      if (seenRefusals.has(k)) return;
      seenRefusals.add(k);
      allRefusals.push(r);
    };

    const allocControlId = (base: string, used: Set<string>): string => {
      let id = base;
      let suffix = 1;
      while (used.has(id)) {
        id = `${base}#${String(suffix)}`;
        suffix += 1;
      }
      used.add(id);
      return id;
    };

    const usedControlIds = new Set<string>();
    const seamCounts = new Map<string, number>();
    const seamEntries: Array<
      | {
          readonly kind: "valid";
          readonly controlId: string;
          readonly seamId: string;
          readonly req: TraceSeamCoverageRequirement;
        }
      | {
          readonly kind: "throwing";
          readonly controlId: string;
          readonly req: TraceSeamCoverageRequirement;
        }
    > = [];
    const seenValidSeamIds = new Set<string>();
    for (let i = 0; i < input.requirements.length; i += 1) {
      const req = input.requirements[i];
      if (req === undefined) continue;
      const idRes = Res.try(() => req.seamId);
      if (Res.isFailure(idRes) || typeof idRes.success !== "string") {
        const controlId = allocControlId(
          `req-invalid:${String(i)}`,
          usedControlIds
        );
        seamEntries.push({ kind: "throwing", controlId, req });
        continue;
      }
      const seamId = idRes.success;
      seamCounts.set(seamId, (seamCounts.get(seamId) ?? 0) + 1);
      if (seenValidSeamIds.has(seamId)) continue;
      seenValidSeamIds.add(seamId);
      const controlId = allocControlId(seamId, usedControlIds);
      seamEntries.push({ kind: "valid", controlId, seamId, req });
    }

    const intactBySeam = new Map<string, Array<TraceDiffReceiptWithCoverage>>();
    const receiptBatch =
      input.receipts.length === 0
        ? undefined
        : yield* runIsolatedControls(
            A.map(input.receipts, (raw, idx) => ({
              id: allocControlId(`receipt:${String(idx)}`, usedControlIds),
              run: () =>
                E.sync(() => {
                  const d = deps.decodeReceipt(raw);
                  if (Res.isFailure(d)) {
                    const r = rf(
                      "*",
                      "malformed-receipt",
                      `receipt: ${d.failure}`
                    );
                    addRefusal(r);
                    return {
                      status: "FAIL" as const,
                      exitCode: 1,
                      stderr: `${r.reason}: ${r.message}`,
                    };
                  }
                  const rec = d.success;
                  if (digestOf(rec) !== rec.receiptDigest) {
                    const r = rf(
                      rec.seamId,
                      "tampered-digest",
                      "receipt digest does not match its content"
                    );
                    addRefusal(r);
                    return {
                      status: "FAIL" as const,
                      exitCode: 1,
                      stderr: `${r.reason}: ${r.message}`,
                    };
                  }
                  const ps = [...probsOf(rec), ...deps.coverageProblems(rec)];
                  if (ps.length > 0) {
                    const r = rf(
                      rec.seamId,
                      "inconsistent-receipt",
                      A.join(ps, "; ")
                    );
                    addRefusal(r);
                    return {
                      status: "FAIL" as const,
                      exitCode: 1,
                      stderr: `${r.reason}: ${r.message}`,
                    };
                  }
                  const bucket = intactBySeam.get(rec.seamId) ?? [];
                  bucket.push(rec);
                  intactBySeam.set(rec.seamId, bucket);
                  return {
                    status: "PASS" as const,
                    exitCode: 0,
                  };
                }),
            })),
            baseCfg
          );

    if (receiptBatch !== undefined) {
      for (const c of receiptBatch.controls) {
        if (c.status === "TIMEOUT" || c.status === "INFRA_ERROR") {
          addRefusal(
            rf(
              c.id,
              "malformed-receipt",
              c.errorTail !== "" ? c.errorTail : `control ${c.status}`
            )
          );
        }
      }
    }

    const seamBatch = yield* seamEntries.length === 0
      ? runIsolatedControls(
          [
            {
              id: allocControlId("*", usedControlIds),
              run: () =>
                E.sync(() => {
                  const r = rf(
                    "*",
                    "empty-manifest",
                    "manifest declares no trace seams"
                  );
                  addRefusal(r);
                  return {
                    status: "FAIL" as const,
                    exitCode: 1,
                    stderr: `${r.reason}: ${r.message}`,
                  };
                }),
            },
          ],
          baseCfg
        )
      : runIsolatedControls(
          A.map(seamEntries, (entry) => ({
            id: entry.controlId,
            run: () =>
              E.sync(() => {
                if (entry.kind === "throwing") {
                  const id = entry.req.seamId;
                  throw new Error(`Invalid requirement seamId: ${String(id)}`);
                }
                const { req, seamId } = entry;
                const isDup = (seamCounts.get(seamId) ?? 0) > 1;
                const seamReceipts = intactBySeam.get(seamId) ?? [];
                const single = deps.auditImpl([req], seamReceipts, input.live);
                const seamRefusals: Array<TraceSeamAuditRefusal> = isDup
                  ? [
                      rf(
                        seamId,
                        "duplicate-seam",
                        "seam declared more than once"
                      ),
                      ...single.refusals,
                    ]
                  : [...single.refusals];
                for (const r of seamRefusals) addRefusal(r);
                const passed =
                  !isDup &&
                  A.contains(single.passedSeams, seamId) &&
                  seamRefusals.length === 0;
                if (passed) perSeamPassed.add(seamId);
                return {
                  status: passed ? ("PASS" as const) : ("FAIL" as const),
                  exitCode: passed ? 0 : 1,
                  stderr: A.join(
                    A.map(seamRefusals, (r) => `${r.reason}: ${r.message}`),
                    "\n"
                  ),
                };
              }),
          })),
          baseCfg
        );

    for (const c of seamBatch.controls) {
      if (c.status === "TIMEOUT" || c.status === "INFRA_ERROR") {
        perSeamPassed.delete(c.id);
        addRefusal(
          rf(
            c.id,
            "malformed-receipt",
            c.errorTail !== "" ? c.errorTail : `control ${c.status}`
          )
        );
      }
    }

    const controls =
      receiptBatch === undefined
        ? seamBatch
        : mergeControlBatchReports([receiptBatch, seamBatch]);
    const passedSeams: Array<string> = [];
    for (const e of seamEntries)
      if (e.kind === "valid" && perSeamPassed.has(e.seamId))
        passedSeams.push(e.seamId);
    const sortedRefusals = A.sort(allRefusals, byRefusalOrder);
    const audit: TraceSeamAuditResult = {
      schemaVersion: VER,
      ok: controls.ok && sortedRefusals.length === 0,
      seamsChecked: input.requirements.length,
      passedSeams,
      refusals: sortedRefusals,
    };
    return { audit, controls };
  });

export const traceAuditOps = {
  auditIsolated,
  code,
  descTol,
  makeTransformGetter,
  rf,
  strictImpl,
};
