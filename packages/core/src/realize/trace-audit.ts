import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Fn from "effect/Function";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import type * as SchemaGetter from "effect/SchemaGetter";
import * as S from "effect/String";

import {
  computeTraceDiffReceiptDigest as digestOf,
  encodeTraceJson as encJ,
  Sha256Digest,
  TRACE_DIFF_SCHEMA_VERSION,
  TRACE_SEAMS_SCHEMA_VERSION as VER,
  TraceDiffVerdict,
  TraceDivergence,
  traceDiffReceiptProblems as probsOf,
  type TraceFieldTolerance as FTol,
  TraceSeamRefusalReason,
  TraceStep,
  TraceTolerance,
  type TraceTolerance as Tol,
  WellFormedString,
} from "../contract/index.ts";
import { truncateDiagnosticTail } from "./audit-diagnostics.ts";
import {
  type AuditTimeoutConfig,
  type ControlBatchReport,
  mergeControlBatchReports,
  runIsolatedControls,
} from "./audit-runner.ts";
import {
  baseOf,
  decodeTraceCoveragePolicy,
  hasForbiddenTraceProtoKey,
  toleranceAt,
  TraceCoverageEvidence,
  TraceCoveragePolicy,
  type TraceDiffReceiptWithCoverage,
} from "./trace-diff.ts";

const Nat = T.Int.check(T.isGreaterThanOrEqualTo(0));
const Pos = T.Int.check(T.isGreaterThanOrEqualTo(1));
const STRICT = { onExcessProperty: "error" } as const;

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

const TraceSeamCoverageManifestShape = T.Struct({
  schemaVersion: T.Literal(VER),
  coverage: T.optionalKey(TraceCoveragePolicy),
  seams: T.Array(TraceSeamCoverageRequirement),
}).check(
  T.makeFilter((m) => {
    if (m.coverage?.requireStateRevisit === true) {
      for (const s of m.seams) {
        if (s.coverage?.requireStateRevisit === false)
          return `seam ${s.seamId} cannot weaken manifest coverage.requireStateRevisit=true`;
      }
    }
    return true;
  })
);

const materializeManifestCoverage = (
  manifest: typeof TraceSeamCoverageManifestShape.Type
) => {
  if (manifest.coverage?.requireStateRevisit !== true) return manifest;
  return {
    ...manifest,
    seams: A.map(manifest.seams, (seam) => ({
      ...seam,
      coverage: { requireStateRevisit: true },
    })),
  };
};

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

export const TraceSeamCoverageManifest = TraceSeamCoverageManifestShape.pipe(
  T.decodeTo(TraceSeamCoverageManifestShape, {
    decode: makeTransformGetter(materializeManifestCoverage),
    encode: makeTransformGetter((manifest) => manifest),
  })
);
export type TraceSeamCoverageManifest = typeof TraceSeamCoverageManifest.Type;

const TraceDiffReceiptWithCoverageSchema = T.Struct({
  schemaVersion: T.Literal(TRACE_DIFF_SCHEMA_VERSION),
  seamId: WellFormedString,
  referenceEntrypoint: WellFormedString,
  referenceDigest: Sha256Digest,
  portEntrypoint: WellFormedString,
  portDigest: Sha256Digest,
  seed: T.optionalKey(T.Union([T.Finite, T.String])),
  ticksChecked: Nat,
  expectedMinTicks: Pos,
  tolerance: TraceTolerance,
  verdict: TraceDiffVerdict,
  firstDivergence: T.NullOr(TraceDivergence),
  minimalPrefix: T.Array(TraceStep),
  coverage: T.optionalKey(TraceCoverageEvidence),
  receiptDigest: Sha256Digest,
});

const decRecRaw = T.decodeUnknownResult(TraceDiffReceiptWithCoverageSchema);
const decManRaw = T.decodeUnknownResult(TraceSeamCoverageManifest);

export const decodeTraceDiffReceiptWithCoverage = (
  raw: unknown
): Res.Result<TraceDiffReceiptWithCoverage, string> => {
  if (hasForbiddenTraceProtoKey(raw))
    return Res.fail("prototype-polluting key in receipt");
  return Res.mapError(decRecRaw(raw, STRICT), (e) => e.message);
};

export const decodeTraceSeamCoverageManifest = (
  raw: unknown
): Res.Result<TraceSeamCoverageManifest, string> => {
  if (hasForbiddenTraceProtoKey(raw))
    return Res.fail("prototype-polluting key in trace seam manifest");
  return Res.mapError(decManRaw(raw, STRICT), (e) => e.message);
};

const coverageProblems = (
  r: TraceDiffReceiptWithCoverage
): ReadonlyArray<string> => {
  const c = r.coverage;
  if (c === undefined) return [];
  const out: Array<string> = [];
  const add = (bad: boolean, msg: string) => {
    if (bad) out.push(msg);
  };
  add(
    c.uniqueStates + c.revisitCount !== r.ticksChecked,
    "coverage state counts do not sum to ticksChecked"
  );
  add(
    r.ticksChecked > 0 && c.uniqueStates === 0,
    "non-empty trace cannot have zero unique states"
  );
  add(
    c.stateRevisited !== c.revisitCount > 0,
    "coverage stateRevisited disagrees with revisitCount"
  );
  const hasWitness =
    c.firstSeenTick !== undefined &&
    c.firstRevisitTick !== undefined &&
    c.revisitedStateDigest !== undefined;
  const anyWitness =
    c.firstSeenTick !== undefined ||
    c.firstRevisitTick !== undefined ||
    c.revisitedStateDigest !== undefined;
  add(
    c.stateRevisited && !hasWitness,
    "revisited coverage missing revisit witness fields"
  );
  add(
    !c.stateRevisited && anyWitness,
    "non-revisited coverage carries revisit witness fields"
  );
  add(
    c.firstSeenTick !== undefined &&
      c.firstRevisitTick !== undefined &&
      c.firstSeenTick >= c.firstRevisitTick,
    "coverage firstSeenTick must precede firstRevisitTick"
  );
  add(
    c.requireStateRevisit && r.verdict === "equivalent" && !c.stateRevisited,
    "equivalent receipt with requireStateRevisit lacks a state revisit"
  );
  return out;
};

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

const byRefusalOrder: Order.Order<TraceSeamAuditRefusal> = Order.mapInput(
  Order.String,
  (x: TraceSeamAuditRefusal) => `${x.seamId}\0${x.reason}\0${x.message}`
);

const recRefusals = (
  req: TraceSeamCoverageRequirement,
  r: TraceDiffReceiptWithCoverage,
  live: ReadonlyMap<string, string>
) => {
  const [id, out] = [req.seamId, [] as Array<TraceSeamAuditRefusal>];
  if (
    r.referenceEntrypoint !== req.referenceEntrypoint ||
    r.portEntrypoint !== req.portEntrypoint
  )
    out.push(
      rf(
        id,
        "entrypoint-mismatch",
        `receipt binds ${r.referenceEntrypoint} -> ${r.portEntrypoint}, manifest requires ${req.referenceEntrypoint} -> ${req.portEntrypoint}`
      )
    );
  for (const [ent, dig, rsn] of [
    [req.referenceEntrypoint, r.referenceDigest, "stale-reference-digest"],
    [req.portEntrypoint, r.portDigest, "stale-port-digest"],
  ] as const) {
    const now = live.get(ent);
    if (now === undefined)
      out.push(
        rf(id, "unbound-entrypoint", `no live digest for entrypoint ${ent}`)
      );
    else if (now !== dig)
      out.push(rf(id, rsn, `${ent} changed: receipt ${dig}, live ${now}`));
  }
  if (r.verdict !== "equivalent")
    out.push(
      rf(id, "verdict-not-equivalent", `receipt verdict is ${r.verdict}`)
    );
  if (r.ticksChecked < req.minTicks)
    out.push(
      rf(
        id,
        "insufficient-ticks",
        `receipt checked ${String(r.ticksChecked)} ticks, manifest requires ${String(req.minTicks)}`
      )
    );
  if (!strictImpl(r.tolerance, req.tolerance))
    out.push(
      rf(
        id,
        "tolerance-weakened",
        `receipt tolerance ${encJ(r.tolerance)} is weaker than ${encJ(req.tolerance)}`
      )
    );
  if (req.coverage?.requireStateRevisit === true) {
    const cov = r.coverage;
    if (cov === undefined)
      out.push(
        rf(
          id,
          "missing-state-revisit",
          "receipt lacks state-revisit coverage evidence required by manifest"
        )
      );
    else if (
      !cov.requireStateRevisit ||
      !cov.stateRevisited ||
      cov.revisitCount < 1
    )
      out.push(
        rf(
          id,
          "missing-state-revisit",
          "receipt did not revisit an earlier canonical state (coverage.requireStateRevisit=true)"
        )
      );
  }
  return out;
};

const auditImpl = (
  reqs: ReadonlyArray<TraceSeamCoverageRequirement>,
  receipts: ReadonlyArray<unknown>,
  live: ReadonlyMap<string, string>
): TraceSeamAuditResult => {
  const refusals: Array<TraceSeamAuditRefusal> = [];
  if (reqs.length === 0)
    refusals.push(
      rf("*", "empty-manifest", "manifest declares no trace seams")
    );
  const seen = new Set<string>();
  const badCoverageSeams = new Set<string>();
  for (const req of reqs) {
    if (seen.has(req.seamId))
      refusals.push(
        rf(req.seamId, "duplicate-seam", "seam declared more than once")
      );
    seen.add(req.seamId);
    if (req.coverage !== undefined) {
      const decCov = decodeTraceCoveragePolicy(req.coverage);
      if (Res.isFailure(decCov)) {
        badCoverageSeams.add(req.seamId);
        refusals.push(
          rf(
            req.seamId,
            "inconsistent-receipt",
            `invalid seam coverage policy: ${decCov.failure}`
          )
        );
      }
    }
  }
  const intact: Array<TraceDiffReceiptWithCoverage> = [];
  for (const raw of receipts) {
    const d = decodeTraceDiffReceiptWithCoverage(raw);
    if (Res.isFailure(d)) {
      refusals.push(rf("*", "malformed-receipt", `receipt: ${d.failure}`));
      continue;
    }
    const r = d.success;
    if (digestOf(r) !== r.receiptDigest) {
      refusals.push(
        rf(
          r.seamId,
          "tampered-digest",
          "receipt digest does not match its content"
        )
      );
      continue;
    }
    const ps = [...probsOf(r), ...coverageProblems(r)];
    if (ps.length > 0)
      refusals.push(rf(r.seamId, "inconsistent-receipt", A.join(ps, "; ")));
    else intact.push(r);
  }
  const passed: Array<string> = [];
  for (const req of A.dedupeWith(reqs, (a, b) => a.seamId === b.seamId)) {
    if (badCoverageSeams.has(req.seamId)) continue;
    const cs = A.filter(intact, (r) => r.seamId === req.seamId);
    if (cs.length === 0) {
      refusals.push(
        rf(req.seamId, "missing-receipt", "no intact receipt binds this seam")
      );
      continue;
    }
    const per = A.map(cs, (r) => recRefusals(req, r, live));
    if (A.some(per, (rs) => rs.length === 0)) passed.push(req.seamId);
    else
      refusals.push(
        ...A.dedupeWith(
          A.flatten(per),
          (a, b) => a.reason === b.reason && a.message === b.message
        )
      );
  }
  const sortedRefusals = A.sort(refusals, byRefusalOrder);
  return {
    schemaVersion: VER,
    ok: sortedRefusals.length === 0,
    seamsChecked: reqs.length,
    passedSeams: passed,
    refusals: sortedRefusals,
  };
};

const code = (raw: string) =>
  `\`${S.replaceAll("|", "\\|")(S.replaceAll("`", "'")(S.replaceAll(/\r?\n/gu, " ")(raw)))}\``;
const sv = (v: unknown) => {
  if (v === undefined) return "(missing)";
  const s = encJ(v);
  return code(
    truncateDiagnosticTail(s, { headBytes: 64, tailBytes: 160 }).text
  );
};
const descTol = (t: Tol) => {
  let b = "exact";
  if (t.mode === "abs") b = `abs:${String(t.epsilon)}`;
  else if (t.mode === "ulp")
    b = `ulp:${String(t.maxUlps)}${t.precision === "f32" ? " (f32)" : ""}`;
  const n = R.keys(t.fieldTolerances ?? {}).length;
  return n === 0 ? b : `${b} + ${String(n)} field overrides`;
};

export const formatTraceDiffMarkdown = (
  r: TraceDiffReceiptWithCoverage
): string => {
  const head = `### Proofseam Trace Diff: \`${S.toUpperCase(r.verdict)}\``;
  const covPart =
    r.coverage === undefined
      ? ""
      : ` | State revisit: \`${r.coverage.stateRevisited ? "yes" : "no"}\` (\`${String(r.coverage.revisitCount)}\` revisits, \`${String(r.coverage.uniqueStates)}\` unique)`;
  const meta = `Seam: ${code(r.seamId)} | Ticks checked: \`${String(r.ticksChecked)}\` (min \`${String(r.expectedMinTicks)}\`) | Tolerance: \`${descTol(r.tolerance)}\`${covPart}`;
  const sides = `Reference: ${code(r.referenceEntrypoint)} (\`${r.referenceDigest}\`)\nPort: ${code(r.portEntrypoint)} (\`${r.portDigest}\`)`;
  const [d, foot] = [r.firstDivergence, `Receipt: \`${r.receiptDigest}\``];
  if (!d) {
    let why = `Only ${String(r.ticksChecked)} ticks were checked; ${String(r.expectedMinTicks)} are required.`;
    if (r.verdict === "equivalent") why = "No divergence.";
    else if (r.verdict === "VACUOUS_CHECK")
      why = "Negative control unexpectedly passed; the check is vacuous.";
    return A.join([head, meta, sides, why, foot], "\n\n");
  }
  const deltas = A.join(
    [
      ...(d.ulpDelta === undefined
        ? []
        : [`ULP delta: \`${String(d.ulpDelta)}\``]),
      ...(d.absDelta === undefined
        ? []
        : [`Abs delta: \`${String(d.absDelta)}\``]),
    ],
    " | "
  );
  return A.join(
    [
      head,
      meta,
      sides,
      `**First divergence** at tick \`${String(d.tick)}\`, phase \`${d.phase}\`, field ${code(d.fieldPath)}\n${code(d.message)}`,
      `| Side | Value |\n| --- | --- |\n| Reference | ${sv(d.refValue)} |\n| Port | ${sv(d.portValue)} |`,
      ...(deltas === "" ? [] : [deltas]),
      `Minimal failing prefix: \`${String(d.minimalPrefixLength)}\` steps`,
      foot,
    ],
    "\n\n"
  );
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

export const toleranceAtLeastAsStrict: {
  (required: Tol): (candidate: Tol) => boolean;
  (candidate: Tol, required: Tol): boolean;
} = Fn.dual(2, strictImpl);

export interface TraceSeamAuditIsolatedResult {
  readonly audit: TraceSeamAuditResult;
  readonly controls: ControlBatchReport;
}

export const auditTraceSeamCoverageIsolatedWithConfig = (input: {
  readonly requirements: ReadonlyArray<TraceSeamCoverageRequirement>;
  readonly receipts: ReadonlyArray<unknown>;
  readonly live: ReadonlyMap<string, string>;
  readonly timeoutConfig?: AuditTimeoutConfig | undefined;
}): E.Effect<TraceSeamAuditIsolatedResult> =>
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
                  const d = decodeTraceDiffReceiptWithCoverage(raw);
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
                  const ps = [...probsOf(rec), ...coverageProblems(rec)];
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
                const single = auditImpl([req], seamReceipts, input.live);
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

export const auditTraceSeamCoverageIsolated: {
  (
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): (
    requirements: ReadonlyArray<TraceSeamCoverageRequirement>
  ) => E.Effect<TraceSeamAuditIsolatedResult>;
  (
    requirements: ReadonlyArray<TraceSeamCoverageRequirement>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): E.Effect<TraceSeamAuditIsolatedResult>;
} = Fn.dual(
  3,
  (
    requirements: ReadonlyArray<TraceSeamCoverageRequirement>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): E.Effect<TraceSeamAuditIsolatedResult> =>
    auditTraceSeamCoverageIsolatedWithConfig({
      requirements,
      receipts,
      live,
    })
);

export const auditTraceSeamCoverage: {
  (
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): (
    requirements: ReadonlyArray<TraceSeamCoverageRequirement>
  ) => TraceSeamAuditResult;
  (
    requirements: ReadonlyArray<TraceSeamCoverageRequirement>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): TraceSeamAuditResult;
} = Fn.dual(3, auditImpl);
